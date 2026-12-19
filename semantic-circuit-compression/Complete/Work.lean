module
public import Decoder
@[expose] public section
namespace BinaryBound
namespace Work
open Finset

/- A word operation is a comparison, arithmetic (+,-,*,/,%,isqrt), a
Boolean operation, or a list-cell operation. Products, sums, lookup,
search, table construction and recursion are charged separately. The
word bound below is independent of the code, including unused ranks. -/
def radix (N : ℕ) := 2^(1000*(N+1))
def bits (N : ℕ) := 1000*(N+1)*(N+10)
def bound (N : ℕ) := 2^bits N

variable {N n c d k i j z : ℕ}

theorem tiny (N) : 1000*(N+1) ≤ radix N := Nat.lt_two_pow_self.le

theorem rb (N) : bound N = radix N ^ (N+10) := by rw [bound,bits,radix,pow_mul]

theorem rad (N) : 2 ≤ radix N := by have := tiny N; omega

theorem subrad (N) : radix N ≤ bound N := by rw [rb]; exact Nat.le_self_pow (by omega) _

theorem smallPower (a b : ℕ) (ha : a≤64) (hb : b≤22*N+1) : a^b ≤ radix N := by
  apply le_trans (Nat.pow_le_pow_left (show a ≤ 2^6 by omega) b)
  rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scales (hk : k≤N) (hu : i≤N) : num k i ≤ radix N^2 ∧ den k i ≤ radix N^2 := by
  rw [sq]; constructor <;> apply Nat.mul_le_mul <;> apply smallPower <;> omega

theorem cap_word (hd : d+k ≤ 2*N) (hk : k≤N) (c : ℕ) : capacity c d k ≤ bound N := by
  have t := tiny N
  have v : volume c d (k+1) ≤ radix N^(k+1) := by
    have h : volume c d (k+1) ≤ ∏ _ ∈ range (k+1), radix N := by
      apply prod_le_prod; intro i u; have := mem_range.mp u; unfold alphabet; omega
    simpa using h
  have h : 2*cat k ≤ radix N^2 := by
    have w := smallPower (N:=N) 4 k (by decide) (by omega)
    rw [sq]; have q := cat_upper k
    nlinarith
  have e : overhead c d k ≤ radix N := by unfold overhead; split <;> omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul h v) e).trans ?_
  rw [rb,← pow_add,← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem off_word (hd : d+(k+1) ≤ 2*N) (hk : k+1≤N) (c) (e : i≤k+1) :
    offset c d k i ≤ bound N :=
  (offset_mono c d k e).trans ((capacity_split ..).trans (cap_word hd hk c))

theorem half_word (hk : i≤N) (c d) : half c d i ≤ bound N := by
  have t := tiny N; have g := subrad N
  unfold half; split; omega
  have m := smallPower (N:=N) 44 i (by decide) (by omega)
  apply le_trans (Nat.mul_le_mul (show 22≤radix N by omega) m)
  rw [rb,← sq]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Upper charges for the loops in a single size-split decision. The
Catalan table computes one convolution per row, using list lookup. -/
def tableTicks : ℕ → ℕ
  | 0 => 1
  | k+1 => tableTicks k + (k+1)*(4*(k+1)+10) + 2*(k+1)+5

def capTicks (k : ℕ) := tableTicks k + 30*(k+1)+20
def branchTicks (k : ℕ) := 8*capTicks k + 100
def offsetTicks (k : ℕ) := (k+1)*branchTicks k+5
def splitTicks (k : ℕ) := (k+2)*(offsetTicks k+10) + 2*capTicks k + 100*(k+1)

theorem table_time (k) : tableTicks k ≤ 30*(k+1)^3 := by
  induction k with
  | zero => decide
  | succ k ih => rw [tableTicks]; nlinarith

theorem split_time (hk : k≤N) : splitTicks k ≤ 10000*(N+1)^5 := by
  unfold splitTicks offsetTicks branchTicks capTicks
  apply le_trans (b:=10000*(k+1)^5) _ (by gcongr)
  have a := table_time k
  have b := Nat.mul_le_mul_left k a
  have c := Nat.mul_le_mul_left k b
  linarith only [a,b,c,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4),Nat.zero_le (k^5)]

/-- Inversion of a triangular row never increases the rank argument. -/
def invRow (u x : ℕ) := (2*x+u*u).sqrt-u

theorem row_le (u x : ℕ) : Span.row u (invRow u x) ≤ x := by
  have h : u ≤ (2*x+u*u).sqrt := Nat.le_sqrt.mpr (by omega)
  have t := Nat.sqrt_le (2*x+u*u)
  have p : invRow u x+u=(2*x+u*u).sqrt := Nat.sub_add_cancel h
  rw [← p] at t
  have q : invRow u x*invRow u x + 2*u*invRow u x ≤ 2*x := by nlinarith
  unfold Span.row; omega

theorem inv_le (u x : ℕ) (h : 0<u) : invRow u x ≤ x := by
  have q := row_le u x; unfold Span.row at q
  have r := Nat.mul_le_mul_right (invRow u x) h
  have e : invRow u x*invRow u x + 2*u*invRow u x ≤ 2*x := by omega
  nlinarith

/-- Operational costs and resource limits for the two recursive calls at
each node. The premises force the exact ranks passed to the children.
No well-formedness requirement is made on the external bit vector. -/
inductive Visit (N c : ℕ) : ℕ → ℕ → ℕ → Span Shape → ℕ → Prop where
  | leaf {d z : ℕ} (hd : d≤2*N) (hz : z≤bound N) : Visit N c d 0 z (leafD c z) 20
  | rect {d k z i j : ℕ} {a b : Span Shape} {t s : ℕ}
      (hd : d+(k+1)≤2*N) (hk : k+1≤N) (hz : z≤bound N)
      (hi : i=chooseSplit c d k z) (hj : j=k-i) (p : ¬paired c d i j)
      (l : Visit N c d i ((z-offset c d k i)/capacity c (d+i) j) a t)
      (r : Visit N c (d+i) j (((z-offset c d k i)-a.start*capacity c (d+i) j)/a.width) b s) :
      Visit N c d (k+1) z ((Span.rect (capacity c (d+i) j) (.node false) a b).shift (offset c d k i))
        (splitTicks (k+1)+t+s)
  | tri {d k z i : ℕ} {a b : Span Shape} {t s : ℕ}
      (hd : d+(k+1)≤2*N) (hk : k+1≤N) (hz : z≤bound N)
      (hi : i=chooseSplit c d k z) (p : paired c d i (k-i))
      (l : Visit N c d i (invRow (half c d i) (z-offset c d k i)) a t)
      (r : Visit N c d i (((z-offset c d k i)-Span.row (half c d i) a.start)/a.width) b s) :
      Visit N c d (k+1) z ((Span.tri (half c d i) (.node true) a b).shift (offset c d k i))
        (splitTicks (k+1)+t+s)

theorem visit (c : ℕ) (hd : d+k≤2*N) (hk : k≤N) (hz : z≤bound N) :
    let a := unrank c d k z
    ∃ t,Visit N c d k z a t ∧ t ≤ (2*k+1)*(10000*(N+1)^5) ∧
      a.obj.gates=k ∧ a.start≤z ∧ a.width≤44^(k+1) := by
  induction k using Nat.strong_induction_on generalizing d z with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [unrank]; refine ⟨_,Visit.leaf hd hz,?_,rfl,?_,?_⟩
      · nlinarith [show 1≤(N+1)^5 by exact one_le_pow₀ (by omega)]
      · simp only [leafD,leafSpan,alphabet]; split <;> omega
      · simp only [leafD,leafSpan]; split_ifs <;> omega
    | succ k =>
      let i := chooseSplit c d k z
      let j := k-i
      have hi : i≤k := Nat.findGreatest_le _
      have hj : i+j=k := by unfold j; omega
      have he : offset c d k i ≤ z := Nat.findGreatest_spec (P:=fun u => offset c d k u ≤ z)
        (Nat.zero_le k) (by simp [offset])
      let x := z-offset c d k i
      have ex : x+offset c d k i=z := Nat.sub_add_cancel he
      have hx : x≤bound N := by omega
      have lim := split_time hk
      have tk (t s) (a : t ≤ (2*i+1)*(10000*(N+1)^5)) (b : s ≤ (2*j+1)*(10000*(N+1)^5)) :
          splitTicks (k+1)+t+s ≤ (2*(k+1)+1)*(10000*(N+1)^5) := by
        have g := Nat.add_le_add (Nat.add_le_add lim a) b
        apply g.trans
        rw [← hj]; exact le_of_eq (by ring)
      have wid (a b) (l : a ≤ 44^(i+1)) (r : b ≤ 44^(j+1)) : a*b ≤ 44^(k+1+1) := by
        have e := Nat.mul_le_mul l r; rw [← pow_add,show i+1+(j+1)=k+1+1 by omega] at e; exact e
      rw [unrank]
      by_cases p : paired c d i j
      · have e : j=i := p.1.symm
        have u : 0 < half c d i := by unfold half; split <;> positivity
        obtain ⟨t,lt,ct,gt,at',wt⟩ := ih i (by omega) (d:=d) (by omega) (by omega) ((inv_le _ x u).trans hx)
        let a := unrank c d i (invRow (half c d i) x)
        let y := (x-Span.row (half c d i) a.start)/a.width
        have hy : y ≤ bound N := (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hx)
        obtain ⟨s,ls,cs,gs,as',ws⟩ := ih i (by omega) (d:=d) (by omega) (by omega) hy
        have w := (Span.row_mono _ at').trans (row_le _ _)
        have num := (Nat.mul_le_mul_left a.width as').trans (Nat.mul_div_le ..)
        simp only [ite_eq_left (show paired c d (chooseSplit c d k z) (k-chooseSplit c d k z) from p),Span.triD]
        refine ⟨_,Visit.tri hd hk hz rfl p lt ls,tk _ _ ct (by rw [e]; exact cs),?_,?_,wid _ _ wt (by rwa [e])⟩
        · change (a.obj.gates+(unrank c d i y).obj.gates+1)=k+1; change a.obj.gates=i at gt; omega
        · change offset c d k i+(Span.row (half c d i) a.start+a.width*(unrank c d i y).start)≤z
          change Span.row (half c d i) a.start≤x at w; omega
      · let B := capacity c (d+i) j
        obtain ⟨t,lt,ct,gt,at',wt⟩ := ih i (by omega) (d:=d) (by omega) (by omega) ((Nat.div_le_self x B).trans hx)
        let a := unrank c d i (x/B)
        let y := (x-a.start*B)/a.width
        have hy : y ≤ bound N := (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hx)
        obtain ⟨s,ls,cs,gs,as',ws⟩ := ih j (by omega) (d:=d+i) (by omega) (by omega) hy
        have w : a.start*B≤x := (Nat.mul_le_mul_right B at').trans (Nat.div_mul_le_self ..)
        have num := (Nat.mul_le_mul_left a.width as').trans (Nat.mul_div_le ..)
        simp only [ite_eq_right (show ¬paired c d (chooseSplit c d k z) (k-chooseSplit c d k z) from p),Span.rectD]
        refine ⟨_,Visit.rect hd hk hz rfl rfl p lt ls,tk _ _ ct cs,?_,?_,wid _ _ wt ws⟩
        · change (a.obj.gates+(unrank c (d+i) j y).obj.gates+1)=k+1; change a.obj.gates=i at gt; omega
        · change offset c d k i+(a.start*B+a.width*(unrank c (d+i) j y).start)≤z
          omega

#print axioms visit
end Work
end BinaryBound

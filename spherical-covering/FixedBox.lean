module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace SphericalCovering

/-- Closed intervals in trillionths. Invalid operations propagate through
all combinators: a rejected expression cannot certify either endpoint. -/
structure FixedBox where
  lo : ℤ
  hi : ℤ
  ok : Bool := true

namespace FixedBox

def S : ℤ := 1000000000000

def Contains (A : FixedBox) (x : ℝ) : Prop :=
  A.ok = true → (A.lo:ℝ)/S ≤ x ∧ x ≤ (A.hi:ℝ)/S

def point (i : ℤ) : FixedBox := ⟨i,i,true⟩
def nat (i : ℕ) := point (i*S)
def ratio (i j : ℤ) : FixedBox := ⟨i*S/j,-(- (i*S)/j),decide (0 < j)⟩

def add (A B : FixedBox) : FixedBox := ⟨A.lo+B.lo,A.hi+B.hi,A.ok && B.ok⟩
def sub (A B : FixedBox) : FixedBox := ⟨A.lo-B.hi,A.hi-B.lo,A.ok && B.ok⟩
def min (A B : FixedBox) : FixedBox := ⟨Min.min A.lo B.lo,Min.min A.hi B.hi,A.ok && B.ok⟩
def max (A B : FixedBox) : FixedBox := ⟨Max.max A.lo B.lo,Max.max A.hi B.hi,A.ok && B.ok⟩

def mul (A B : FixedBox) : FixedBox :=
  let p := A.lo*B.lo
  let q := A.lo*B.hi
  let r := A.hi*B.lo
  let s := A.hi*B.hi
  let v := Min.min (Min.min p q) (Min.min r s)
  let w := Max.max (Max.max p q) (Max.max r s)
  ⟨v/S,-(-w/S),A.ok && B.ok⟩

def inv (A : FixedBox) : FixedBox :=
  ⟨S*S/A.hi,-(-(S*S)/A.lo),A.ok && decide (0 < A.lo)⟩

def div (A B : FixedBox) := A.mul B.inv

def sq (A : FixedBox) : FixedBox :=
  let low := Max.max 0 (Max.max A.lo (-A.hi))
  let high := Max.max (-A.lo) A.hi
  ⟨low*low/S,-(-(high*high)/S),A.ok⟩

def sqrt (A : FixedBox) : FixedBox :=
  ⟨(A.lo*S).toNat.sqrt,↑(A.hi*S).toNat.sqrt+1,A.ok⟩

variable {A B : FixedBox} {x y : ℝ}

private theorem scale_pos : (0:ℝ) < S := by norm_num [S]

private lemma down (a : ℤ) {b : ℤ} (hb : 0 < b) : (↑(a/b) : ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private lemma up (a : ℤ) {b : ℤ} (hb : 0 < b) : (a:ℝ)/b ≤ (↑(-(-a/b)):ℝ) := by
  simpa only [Int.cast_neg,neg_div,neg_neg] using neg_le_neg (down (-a) hb)

private lemma pair (h : (A.ok && B.ok) = true) : A.ok = true ∧ B.ok = true :=
  (Bool.and_eq_true _ _).mp h

lemma point_at (i : ℤ) : (point i).Contains ((i:ℝ)/S) := fun _ => ⟨le_rfl,le_rfl⟩

lemma nat_at (i : ℕ) : (nat i).Contains (i:ℝ) := by
  simpa only [nat, Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ scale_pos.ne'] using point_at ((i:ℤ)*S)

lemma ratio_at (i j : ℤ) : (ratio i j).Contains ((i:ℝ)/j) := by
  intro ok
  have hj : 0 < j := of_decide_eq_true ok
  change (↑(i*S/j):ℝ)/S ≤ _ ∧ _ ≤ (↑(-(-(i*S)/j)):ℝ)/S
  rw [div_le_iff₀ scale_pos,le_div_iff₀ scale_pos,div_mul_eq_mul_div,← Int.cast_mul]
  exact ⟨down _ hj,up _ hj⟩

theorem Contains.add (ha : A.Contains x) (hb : B.Contains y) : (A.add B).Contains (x+y) := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  simpa only [FixedBox.add,Int.cast_add,add_div] using
    And.intro (add_le_add (ha u).1 (hb v).1) (add_le_add (ha u).2 (hb v).2)

theorem Contains.sub (ha : A.Contains x) (hb : B.Contains y) : (A.sub B).Contains (x-y) := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  simpa only [FixedBox.sub,Int.cast_sub,sub_div] using
    And.intro (sub_le_sub (ha u).1 (hb v).2) (sub_le_sub (ha u).2 (hb v).1)

theorem Contains.min (ha : A.Contains x) (hb : B.Contains y) :
    (A.min B).Contains (Min.min x y) := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  simp only [FixedBox.min,Int.cast_min]
  have hm (a b : ℝ) : Min.min a b / (S:ℝ) = Min.min (a/S) (b/S) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h scale_pos.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h scale_pos.le)]
  rw [hm,hm]
  exact ⟨min_le_min (ha u).1 (hb v).1,min_le_min (ha u).2 (hb v).2⟩

theorem Contains.max (ha : A.Contains x) (hb : B.Contains y) :
    (A.max B).Contains (Max.max x y) := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  simp only [FixedBox.max,Int.cast_max]
  have hm (a b : ℝ) : Max.max a b / (S:ℝ) = Max.max (a/S) (b/S) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h scale_pos.le)]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h scale_pos.le)]
  rw [hm,hm]
  exact ⟨max_le_max (ha u).1 (hb v).1,max_le_max (ha u).2 (hb v).2⟩

private lemma product (a b c d : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    Min.min (Min.min (a*c) (a*d)) (Min.min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ Max.max (Max.max (a*c) (a*d)) (Max.max (b*c) (b*d)) := by
  have step (z : ℝ) : Min.min (z*c) (z*d) ≤ z*y ∧ z*y ≤ Max.max (z*c) (z*d) := by
    rcases le_total 0 z with hz|hz
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hz),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hz)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hz),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hz)⟩
  rcases le_total 0 y with hy'|hy'
  · exact ⟨min_le_of_left_le ((step a).1.trans (mul_le_mul_of_nonneg_right hx.1 hy')),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hx.2 hy').trans (step b).2)⟩
  · exact ⟨min_le_of_right_le ((step b).1.trans (mul_le_mul_of_nonpos_right hx.2 hy')),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hx.1 hy').trans (step a).2)⟩

private lemma round {i j : ℤ} (h : (i:ℝ) ≤ x*S*S ∧ x*S*S ≤ (j:ℝ)) :
    (↑(i/S):ℝ)/S ≤ x ∧ x ≤ (↑(-(-j/S)):ℝ)/S := by
  rw [div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  exact ⟨(down _ (by decide : 0 < S)).trans ((div_le_iff₀ scale_pos).mpr h.1),
    ((le_div_iff₀ scale_pos).mpr h.2).trans (up _ (by decide : 0 < S))⟩

theorem Contains.mul (ha : A.Contains x) (hb : B.Contains y) : (A.mul B).Contains (x*y) := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  obtain ⟨hl,hu⟩ := ha u
  obtain ⟨hl',hu'⟩ := hb v
  rw [div_le_iff₀ scale_pos] at hl hl'
  rw [le_div_iff₀ scale_pos] at hu hu'
  simp only [FixedBox.mul]
  apply round
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul,show x*y*(S:ℝ)*S = x*S*(y*S) by ring]
  exact product _ _ _ _ ⟨hl,hu⟩ ⟨hl',hu'⟩

theorem Contains.inv (ha : A.Contains x) : A.inv.Contains x⁻¹ := by
  intro h
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp (show (A.ok && decide (0 < A.lo)) = true from h)
  have hl : 0 < A.lo := of_decide_eq_true v
  have hp : (0:ℝ) < A.lo := by exact_mod_cast hl
  have hx := (div_pos hp scale_pos).trans_le (ha u).1
  have hh : 0 < A.hi := by
    have hh' := (lt_div_iff₀ scale_pos).mp (hx.trans_le (ha u).2)
    rw [zero_mul] at hh'
    exact_mod_cast hh'
  simp only [FixedBox.inv,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  have h₁ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx (ha u).2) scale_pos.le
  have h₂ := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (div_pos hp scale_pos) (ha u).1) scale_pos.le
  constructor
  · refine (down _ hh).trans ?_
    simpa only [one_div,inv_div,div_mul_eq_mul_div,Int.cast_mul] using h₁
  · refine le_trans ?_ (up _ hl)
    simpa only [one_div,inv_div,div_mul_eq_mul_div,Int.cast_mul] using h₂

theorem Contains.div (ha : A.Contains x) (hb : B.Contains y) : (A.div B).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.inv

theorem Contains.sq (ha : A.Contains x) : A.sq.Contains (x^2) := by
  intro h
  obtain ⟨hl,hu⟩ := ha h
  rw [div_le_iff₀ scale_pos] at hl
  rw [le_div_iff₀ scale_pos] at hu
  simp only [FixedBox.sq]
  apply round
  simp only [Int.cast_pow,Int.cast_max,Int.cast_zero,Int.cast_neg,← pow_two,
    show x^2*(S:ℝ)*S = |x*S|^2 by rw [sq_abs]; ring]
  apply And.intro
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _)
      (max_le (hl.trans (le_abs_self _)) ((neg_le_neg hu).trans (neg_le_abs _)))) 2
  · exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨(neg_le.mpr (le_max_left _ _)).trans hl,hu.trans (le_max_right _ _)⟩) 2

theorem Contains.sqrt (ha : A.Contains x) : A.sqrt.Contains (Real.sqrt x) := by
  intro h
  obtain ⟨hl,hu⟩ := ha h
  rw [div_le_iff₀ scale_pos] at hl
  rw [le_div_iff₀ scale_pos] at hu
  simp only [FixedBox.sqrt,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor
  · by_cases hneg : A.lo*S < 0
    · simpa only [Int.toNat_of_nonpos hneg.le,Nat.sqrt_zero,Nat.cast_zero,zero_div] using Real.sqrt_nonneg x
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,div_le_iff₀ (pow_pos scale_pos 2),pow_two,pow_two,← mul_assoc]
    have hd : (↑(A.lo*S).toNat.sqrt:ℝ)*↑(A.lo*S).toNat.sqrt ≤ (A.lo:ℝ)*S := by
      rw [← Int.cast_mul,← Int.toNat_of_nonneg (le_of_not_gt hneg)]
      exact_mod_cast Nat.sqrt_le (A.lo*S).toNat
    exact hd.trans (mul_le_mul_of_nonneg_right hl scale_pos.le)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (by positivity) scale_pos.le,?_⟩
    rw [div_pow,le_div_iff₀ (pow_pos scale_pos 2),pow_two,pow_two,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hu scale_pos.le).trans ?_
    have ht : (A.hi:ℝ)*S ≤ (↑(A.hi*S).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat (A.hi*S)
    apply ht.trans
    exact_mod_cast (Nat.lt_succ_sqrt (A.hi*S).toNat).le

def join (A B : FixedBox) : FixedBox :=
  ⟨Min.min A.lo B.lo,Max.max A.hi B.hi,A.ok && B.ok⟩

theorem Contains.join (ha : A.Contains x) (hb : B.Contains y) {z : ℝ} (hz : z ∈ Set.uIcc x y) :
    (A.join B).Contains z := by
  intro h
  obtain ⟨u,v⟩ := pair (A:=A) (B:=B) h
  simp only [FixedBox.join, Int.cast_min,Int.cast_max]
  exact ⟨le_trans (le_min ((div_le_div_of_nonneg_right (min_le_left _ _) scale_pos.le).trans (ha u).1)
    ((div_le_div_of_nonneg_right (min_le_right _ _) scale_pos.le).trans (hb v).1)) hz.1,
    hz.2.trans (max_le ((ha u).2.trans (div_le_div_of_nonneg_right (le_max_left _ _) scale_pos.le))
      ((hb v).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) scale_pos.le)))⟩

/-! Evaluate the seventh Taylor polynomial at x/256 using one integer
division, widen by one unit for the remainder, then square eight times. -/
def Q : ℤ := 256*S
def poly (a : ℤ) : ℤ :=
  5040*Q^7+5040*a*Q^6+2520*a^2*Q^5+840*a^3*Q^4+
  210*a^4*Q^3+42*a^5*Q^2+7*a^6*Q+a^7

def seed (a : ℤ) : FixedBox :=
  let b := ratio (poly a) (5040*Q^7)
  ⟨b.lo-1,b.hi+1,decide (-13*S ≤ a ∧ a ≤ 13*S)⟩

def endpoint (a : ℤ) : FixedBox := (seed a).sq.sq.sq.sq.sq.sq.sq.sq

def exp (A : FixedBox) : FixedBox :=
  let b := endpoint A.lo
  let c := endpoint A.hi
  ⟨b.lo,c.hi,A.ok && b.ok && c.ok⟩

private lemma seed_at (a : ℤ) : (seed a).Contains (Real.exp ((a:ℝ)/Q)) := by
  intro ok
  obtain ⟨hl,hu⟩ := of_decide_eq_true (show decide (-13*S ≤ a ∧ a ≤ 13*S) = true from ok)
  have hx : |(a:ℝ)/Q| ≤ 1/16 := by
    have hl' : -13*(S:ℝ) ≤ (a:ℝ) := by exact_mod_cast hl
    have hu' : (a:ℝ) ≤ 13*(S:ℝ) := by exact_mod_cast hu
    rw [abs_le,le_div_iff₀ (by norm_num [Q,S] : (0:ℝ) < Q),
      div_le_iff₀ (by norm_num [Q,S] : (0:ℝ) < Q)]
    norm_num [Q,S] at hl' hu' ⊢
    constructor <;> linarith
  have ht := Real.exp_bound (hx.trans (by norm_num)) (show 0 < 8 by decide)
  have he := ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 8)
    (by positivity))
  have hr : |Real.exp ((a:ℝ)/Q) - (poly a:ℝ)/↑(5040*Q^7:ℤ)| ≤ 1/(S:ℝ) := by
    have hp : (∑ m ∈ Finset.range 8, ((a:ℝ)/Q)^m / ↑m.factorial) =
        (poly a:ℝ)/↑(5040*Q^7:ℤ) := by
      norm_num [Finset.sum_range_succ,Nat.factorial,poly,Q,S]
      ring
    rw [← hp]
    exact he.trans (by norm_num [Nat.factorial,S])
  obtain ⟨hl',hu'⟩ := ratio_at (poly a) (5040*Q^7) (by change decide (0 < 5040*Q^7) = true; decide)
  simp only [seed,Int.cast_sub,Int.cast_add,Int.cast_one,sub_div,add_div]
  constructor <;> linarith only [hl',hu',(abs_le.mp hr).1,(abs_le.mp hr).2]

private theorem endpoint_at (a : ℤ) : (endpoint a).Contains (Real.exp ((a:ℝ)/S)) := by
  have hs : (a:ℝ)/S = (↑(256:ℕ):ℝ)*((a:ℝ)/Q) := by norm_num [Q,S]; ring
  rw [hs,Real.exp_nat_mul]
  have h := (seed_at a).sq.sq.sq.sq.sq.sq.sq.sq
  simp only [← pow_mul] at h
  exact h

theorem Contains.exp (ha : A.Contains x) : A.exp.Contains (Real.exp x) := by
  intro ok
  change ((A.ok && (endpoint A.lo).ok) && (endpoint A.hi).ok) = true at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨hl,hu⟩ := ha ok.1.1
  exact ⟨(endpoint_at _ ok.1.2).1.trans (Real.exp_le_exp.mpr hl),
    (Real.exp_le_exp.mpr hu).trans (endpoint_at _ ok.2).2⟩

end FixedBox
end SphericalCovering

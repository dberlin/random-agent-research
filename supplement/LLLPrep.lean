import LLLWidths
import Cogentic.BinaryRationalCost

/-! Cost convention: padded binary arithmetic, including control, loads and
stores. `unitCost w` is the price of a scalar instruction on words of at
most `w` magnitude bits. For rationals this includes normalization. The
concrete word circuits below calibrate the price; no unit-cost integer
multiplication, division or GCD is used. Counters are ghost outputs (they
need not themselves be computed when projecting the answer). -/

namespace NoisyRecovery.Runtime
open Cogentic

def unitCost (w : ℕ) := BinaryRational.budget w

theorem unit_mono {a b} (h : a ≤ b) : unitCost a ≤ unitCost b := by
  unfold unitCost BinaryRational.budget; gcongr

theorem rational_circuits (x y : ℚ) {w : ℕ} (hx : BinaryRational.width x ≤ w)
    (hy : BinaryRational.width y ≤ w) :
    ((BinaryRational.binaryAdd x y).1 = x+y ∧ (BinaryRational.binaryAdd x y).2 ≤ unitCost w) ∧
    ((BinaryRational.binarySub x y).1 = x-y ∧ (BinaryRational.binarySub x y).2 ≤ unitCost w) ∧
    ((BinaryRational.binaryMul x y).1 = x*y ∧ (BinaryRational.binaryMul x y).2 ≤ unitCost w) ∧
    ((BinaryRational.binaryDiv x y).1 = x/y ∧ (BinaryRational.binaryDiv x y).2 ≤ unitCost w) :=
  ⟨BinaryRational.binaryAdd_spec x y w hx hy, BinaryRational.binarySub_spec x y w hx hy,
   BinaryRational.binaryMul_spec x y w hx hy, BinaryRational.binaryDiv_spec x y w hx hy⟩

theorem integer_divider (x y : ℕ) (hy : 0 < y) {w : ℕ} (hx : x.size ≤ w) (hw : y.size ≤ w) :
    let z := BinaryDivision.divide y.bits x.bits
    BinaryDivision.value z.quotient = x/y ∧ BinaryDivision.value z.remainder = x%y ∧
      z.gates ≤ unitCost w := by
  obtain ⟨a,b,c⟩ := BinaryDivision.divide_naturals x y hy
  refine ⟨a,b,c.trans ?_⟩
  calc
    _ ≤ w*(10*(w+w)+1) := by gcongr
    _ ≤ _ := by unfold unitCost BinaryRational.budget; nlinarith [Nat.zero_le (w^3)]

def input (u : Public) := u.L + u.K.size + u.a.size + u.b.size + u.α.num.natAbs.size + u.α.den.size

theorem length_le (u : Public) : u.L ≤ input u := by unfold input; omega

theorem rank_le (u : Public) : u.rank ≤ 16 * input u := Nat.mul_le_mul_left _ (length_le u)

theorem input_fields (u : Public) : u.N.size ≤ input u ∧ u.R.size ≤ input u ∧
    u.M.size ≤ input u ∧ u.K.size ≤ input u ∧ u.a.size ≤ input u ∧ u.b.size ≤ input u ∧
    BinaryRational.width u.α ≤ input u := by
  unfold input Public.L BinaryRational.width; omega

/-- Extended Euclid with one divmod, two products, two subtractions,
a branch and six register moves per nonterminal iteration. -/
def eg (a b : ℕ) (s t v w : ℤ) : (ℤ × ℤ) × ℕ :=
  if h : a = 0 then ((v,w), 0) else
    let q : ℤ := ↑(b/a)
    let r := eg (b%a) a (v-q*s) (w-q*t) s t
    (r.1, r.2+1)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem eg_eq (a b : ℕ) (s t v w : ℤ) :
    (eg a b s t v w).1 = (Nat.xgcdAux a s t b v w).2 ∧
    (eg a b s t v w).2 = (Elimination.gcdWithCount a b).2 := by
  induction a,b using Nat.gcd.induction generalizing s t v w with
  | H0 => rw [eg, Elimination.gcdWithCount]; simp
  | H1 a b h ih =>
    rw [eg, Elimination.gcdWithCount, Nat.xgcdAux_rec h]
    simp only [h.ne', ↓reduceDIte]
    rw [← Int.natCast_ediv]
    exact ⟨(ih _ _ _ _).1, congrArg (·+1) (ih _ _ _ _).2⟩

/-- A trace invariant for *every* Euclidean register file, not just the
final Bézout pair. `j` counts divisions already executed. -/
inductive EGState (a b : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → Prop
  | init : EGState a b 0 a b 1 0 0 1
  | next {j x y s t v w} : EGState a b j x y s t v w → 0 < x →
    EGState a b (j+1) (y%x) x (v-↑(y/x)*s) (w-↑(y/x)*t) s t

private theorem grow {s v : ℤ} {q L e : ℕ} (hs : s.natAbs ≤ 2^e) (hv : v.natAbs ≤ 2^e)
    (hq : q ≤ 2^L) : (v-↑q*s).natAbs ≤ 2^(e + (L+1)) := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add, pow_succ]
  have h := Nat.mul_le_mul hq hs
  have g := Nat.le_mul_of_pos_left (2^e) (by positivity : 0 < 2^L)
  rw [mul_comm (2^e), mul_comm (2^L) 2, mul_assoc]
  omega

theorem eg_state {a b j x y L : ℕ} {s t v w : ℤ} (ha : a.size ≤ L) (hb : b.size ≤ L)
    (h : EGState a b j x y s t v w) :
    j + (Elimination.gcdWithCount x y).2 = (Elimination.gcdWithCount a b).2 ∧
    x.size ≤ L ∧ y.size ≤ L ∧ s.natAbs ≤ 2^(j*(L+1)) ∧ t.natAbs ≤ 2^(j*(L+1)) ∧
    v.natAbs ≤ 2^(j*(L+1)) ∧ w.natAbs ≤ 2^(j*(L+1)) := by
  induction h with
  | init => simp [ha,hb]
  | @next j x y s t v w h hx ih =>
    obtain ⟨count,xx,yy,ss,tt,vv,ww⟩ := ih
    have q := (Nat.div_le_self y x).trans (Nat.size_le.mp yy).le
    rw [Elimination.gcdWithCount, dite_eq_right hx.ne'] at count
    rw [Nat.succ_mul]
    exact ⟨by dsimp only at count; omega, (Nat.size_le_size (Nat.mod_lt _ hx).le).trans xx, xx,
      grow ss vv q, grow tt ww q, ss.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      tt.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem eg_bits {a b j x y L : ℕ} {s t v w : ℤ} (ha : a.size ≤ L) (hb : b.size ≤ L)
    (h : EGState a b j x y s t v w) :
    j ≤ 2*L ∧ x.size ≤ L ∧ y.size ≤ L ∧
    ∀ z ∈ [s,t,v,w], z.natAbs ≤ 2 ^ (2*L*(L+1)) := by
  obtain ⟨cnt,xx,yy,ss,tt,vv,ww⟩ := eg_state ha hb h
  have := Elimination.gcdWithCount_le a b
  have le : j ≤ 2*L := by omega
  refine ⟨le,xx,yy, fun z hz => ?_⟩
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (L+1) le))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-- Coprimality makes the final divisor in the CRT formula one. -/
def merge (a b x y : ℕ) : ℕ × ℕ :=
  let z := eg a b 1 0 0 1
  (((a * z.1.1 * y + b * z.1.2 * x) % ((a:ℤ)*b)).toNat, 12*z.2+9)

theorem merge_spec {a b x y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a.Coprime b) :
    (merge a b x y).1 = (Nat.chineseRemainder h x y).val ∧ (merge a b x y).2 ≤ 12*(2*a.size)+9 := by
  obtain ⟨e,c⟩ := eg_eq a b 1 0 0 1
  rw [Nat.xgcdAux_val] at e
  constructor
  · simp only [merge, e, Nat.chineseRemainder, Nat.chineseRemainder', dite_eq_right ha, dite_eq_right hb,
      h.gcd_eq_one, h.lcm_eq_mul, Nat.cast_one, Int.ediv_one, Nat.cast_mul]
  · simp only [merge,c]; gcongr; exact Elimination.gcdWithCount_le _ _

/-- Most-significant-bit bisection, avoiding a dependency on the Newton
iteration count of the native `sqrt`. The second output counts scalar
instructions: shift, add, square, compare, select, decrement and branch. -/
def bisect (n : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x,1)
  | m+1, x =>
    let y := x + 2^m
    let r := bisect n m (if y*y ≤ n then y else x)
    (r.1, r.2+7)

theorem bisect_spec {n m x : ℕ} (hl : x ≤ n.sqrt) (hr : n.sqrt < x + 2^m) :
    (bisect n m x).1 = n.sqrt ∧ (bisect n m x).2 = 1+7*m := by
  induction m generalizing x with
  | zero => simp [bisect]; omega
  | succ m ih =>
    rw [pow_succ] at hr
    rw [bisect, Nat.mul_succ]
    split
    next h =>
      have e := ih (Nat.le_sqrt.mpr h) (by omega)
      exact ⟨e.1, by dsimp only; omega⟩
    next h =>
      have e := ih hl (lt_of_not_ge (mt Nat.le_sqrt.mp h))
      exact ⟨e.1, by dsimp only; omega⟩

structure Prep where
  B : ℕ
  c : ℕ
  k : ℕ
  s : ℕ

def prepare (u : Public) : Prep × ℕ :=
  let x := merge u.N u.R 0 u.a
  let y := merge (u.N*u.R) u.M x.1 u.b
  let z := bisect u.N u.N.size 0
  (⟨z.1,y.1,⌊(u.rank:ℚ)*u.α⌋₊,4*u.K⟩, x.2+y.2+z.2+16)

def prepOps (L : ℕ) := (12*(2*L)+9)*2 + (1+7*L) + 16

theorem prepare_spec (u : Public) :
    (prepare u).1 = ⟨u.B,u.c,u.k,u.s⟩ ∧ (prepare u).2 ≤ prepOps (input u) := by
  obtain ⟨x,cx⟩ := merge_spec (x := 0) (y := u.a) u.hn.ne' u.hr.ne' u.hnr
  obtain ⟨y,cy⟩ := merge_spec (x := (merge u.N u.R 0 u.a).1) (y := u.b)
    (Nat.mul_pos u.hn u.hr).ne' u.hm.ne' (u.hnm.mul_left u.hrm)
  obtain ⟨z,cz⟩ := bisect_spec (n := u.N) (m := u.N.size) (Nat.zero_le _)
    (by rw [zero_add]; exact (Nat.sqrt_le_self _).trans_lt (Nat.lt_size_self _))
  have ns := (input_fields u).1
  have nr : (u.N*u.R).size ≤ input u := by
    apply Nat.size_le.mpr
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self u.N)
      (Nat.lt_size_self u.R).le (by positivity)) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold input Public.L; omega)
  exact ⟨by simp only [prepare, z, y]; rw [x]; rfl, by unfold prepare prepOps; dsimp only; omega⟩

end NoisyRecovery.Runtime

#print axioms NoisyRecovery.Runtime.rational_circuits
#print axioms NoisyRecovery.Runtime.eg_bits
#print axioms NoisyRecovery.Runtime.prepare_spec

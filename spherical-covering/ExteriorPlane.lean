module

public import PackedMass
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! A signed parameter plane, with the inner polynomial indexed by the
fast coordinate. The same ring operations can be evaluated at complex
arguments or at a pair of radix powers, without constructing a dense grid. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Finset Polynomial PackedSigns

abbrev Plane := Polynomial (Polynomial ℤ)

namespace Plane

/-- Evaluation in the fast coordinate `x` and the slow coordinate `y`. -/
def atXY {R : Type*} [CommRing R] (x y : R) : Plane →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y

/-- Kronecker substitution with the row length as exponent stride. -/
def encode (w stride : ℕ) : Plane →+* ℤ :=
  (evalRingHom (radix w : ℤ)).comp (evalRingHom (C (radix w : ℤ)^stride))

structure Box (p : Plane) (stride rows : ℕ) : Prop where
  hy : p.natDegree < rows
  hx : ∀ j < rows, (p.coeff j).natDegree < stride

def lane (p : Plane) (stride i : ℕ) : ℤ := (p.coeff (i/stride)).coeff (i%stride)

variable {p q : Plane} {w stride rows t e : ℕ}

lemma blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (rows stride : ℕ) :
    ∑ i ∈ range (rows*stride), f i =
      ∑ j ∈ range rows, ∑ i ∈ range stride, f (i+j*stride) := by
  induction rows with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

lemma lane_eq (p : Plane) {i : ℕ} (hi : i < stride) (j : ℕ) :
    lane p stride (i+j*stride) = (p.coeff j).coeff i := by
  rw [lane,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

/-- The homomorphic encoding is exactly the integer whose signed lanes are checked. -/
theorem encode_eq_pack (w : ℕ) (hp : Box p stride rows) :
    encode w stride p = pack w (rows*stride) (lane p stride) := by
  let r : ℤ := radix w
  change eval r (p.eval (C r^stride)) = _
  rw [eval_eq_sum_range' hp.hy,pack,blocks]
  change evalRingHom r _ = _
  rw [map_sum]
  refine sum_congr rfl fun j hj => ?_
  change eval r (p.coeff j * (C r^stride)^j) = _
  rw [eval_mul,eval_pow,eval_pow,eval_C,eval_eq_sum_range' (hp.hx j (mem_range.mp hj)),sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [lane_eq p (mem_range.mp hi),pow_add,Nat.mul_comm j stride,pow_mul]
  unfold r
  ring

/-- Assemble a signed plane from the recovered integer digits, without arrays. -/
def of_coeff (rows stride : ℕ) (f : ℕ → ℤ) : Plane :=
  ∑ j ∈ range rows, monomial j (∑ i ∈ range stride, monomial i (f (j*stride+i)))

private lemma row_coeff {R : Type*} [CommRing R] (f : ℕ → R) (n k : ℕ) :
    (∑ j ∈ range n, monomial j (f j)).coeff k = if k < n then f k else 0 := by
  simp [Finsupp.single_apply]

private lemma row_degree {R : Type*} [CommRing R] (f : ℕ → R) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, monomial j (f j)).natDegree < n := by
  rw [Nat.lt_iff_le_pred hn,natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [row_coeff,ite_eq_right (by omega)]

theorem coeff_of_coeff (f : ℕ → ℤ) {j i : ℕ} (hj : j < rows) (hi : i < stride) :
    ((of_coeff rows stride f).coeff j).coeff i = f (j*stride+i) := by
  rw [of_coeff,row_coeff,ite_eq_left hj,row_coeff,ite_eq_left hi]

theorem box_of_coeff (f : ℕ → ℤ) (hr : 0 < rows) (hs : 0 < stride) :
    Box (of_coeff rows stride f) stride rows := by
  unfold of_coeff
  refine ⟨row_degree _ hr,fun j hj => ?_⟩
  rw [row_coeff,ite_eq_left hj]
  exact row_degree _ hs

theorem encode_of_coeff (w : ℕ) (f : ℕ → ℤ) (hr : 0 < rows) (hs : 0 < stride) :
    encode w stride (of_coeff rows stride f) = pack w (rows*stride) f := by
  rw [encode_eq_pack w (box_of_coeff f hr hs)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Nat.mul_comm] at h
  rw [lane,coeff_of_coeff f (Nat.div_lt_of_lt_mul h) (Nat.mod_lt i hs),
    Nat.mul_comm (i/stride),Nat.div_add_mod]

/-! Lifting an integer-valued bound through one polynomial variable. -/
structure Charge (R : Type*) [CommRing R] where
  cost : R → ℤ
  zero : cost 0 = 0
  nonneg : ∀ r, 0 ≤ cost r
  add : ∀ r s, cost (r+s) ≤ cost r + cost s
  mul : ∀ r s, cost (r*s) ≤ cost r * cost s

namespace Charge
variable {R : Type*} [CommRing R] (v : Charge R)

private def total (p : Polynomial R) : ℤ := p.sum fun _ r => v.cost r

private lemma total_zero : v.total 0 = 0 := by simp [total]

private lemma total_nonneg (p : Polynomial R) : 0 ≤ v.total p :=
  sum_nonneg fun _ _ => v.nonneg _

private lemma total_range {p : Polynomial R} {n : ℕ} (h : p.natDegree < n) :
    v.total p = ∑ i ∈ range n, v.cost (p.coeff i) :=
  p.sum_over_range' (fun _ => v.zero) n h

private lemma total_add (p q : Polynomial R) : v.total (p+q) ≤ v.total p + v.total q := by
  let n := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  have hs : (p+q).natDegree < n := Nat.lt_succ_of_le (natDegree_add_le p q)
  rw [v.total_range hp,v.total_range hq,v.total_range hs,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact v.add _ _

private lemma total_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) :
    v.total (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v.total (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.total_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (v.total_add _ _).trans (add_le_add le_rfl ih)

private lemma total_monomial (n : ℕ) (a : R) : v.total (monomial n a) = v.cost a :=
  sum_monomial_index a (fun _ r => v.cost r) v.zero

private lemma total_mul (p q : Polynomial R) : v.total (p*q) ≤ v.total p*v.total q := by
  have he (r : Polynomial R) : ∑ i ∈ r.support, monomial i (r.coeff i) = r := sum_monomial_eq r
  conv => lhs; rw [← he p,← he q,sum_mul]
  apply (v.total_sum _ _).trans
  conv => rhs; rw [total,total,sum_def,sum_def,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  apply (v.total_sum _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [monomial_mul_monomial,v.total_monomial]
  exact v.mul _ _

private def poly : Charge (Polynomial R) :=
  ⟨v.total,v.total_zero,v.total_nonneg,v.total_add,v.total_mul⟩

private lemma coeff_le (p : Polynomial R) (i : ℕ) : v.cost (p.coeff i) ≤ v.total p := by
  by_cases h : i ∈ p.support
  · exact single_le_sum (f := fun j => v.cost (p.coeff j)) (fun _ _ => v.nonneg _) h
  rw [notMem_support_iff.mp h,v.zero]
  exact v.total_nonneg _

private lemma eval_le (φ : R →+* ℂ) (hφ : ∀ a, ‖φ a‖ ≤ (v.cost a:ℝ)) (p : Polynomial R)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖p.eval₂ φ z‖ ≤ (v.total p:ℝ) := by
  rw [eval₂_eq_sum,total,sum_def,sum_def,Int.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow,hz,one_pow,mul_one]
  exact hφ _

end Charge

private def absolute : Charge ℤ :=
  ⟨abs,abs_zero,abs_nonneg,abs_add_le,fun r s => (abs_mul r s).le⟩

def mass (p : Plane) : ℤ := p.sum fun _ a => a.sum fun _ b => |b|

lemma mass_nonneg (p : Plane) : 0 ≤ mass p := absolute.poly.total_nonneg p
lemma mass_add (p q : Plane) : mass (p+q) ≤ mass p + mass q := absolute.poly.total_add p q
lemma mass_mul (p q : Plane) : mass (p*q) ≤ mass p * mass q := absolute.poly.total_mul p q
lemma mass_sum {ι : Type*} (s : Finset ι) (f : ι → Plane) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := absolute.poly.total_sum s f

lemma coeff_le_mass (p : Plane) (j i : ℕ) : |(p.coeff j).coeff i| ≤ mass p :=
  (absolute.coeff_le _ i).trans (absolute.poly.coeff_le p j)

lemma mass_eq_sum (hp : Box p stride rows) :
    mass p = ∑ i ∈ range (rows*stride), |lane p stride i| := by
  change absolute.poly.total p = _
  rw [absolute.poly.total_range hp.hy,blocks]
  refine sum_congr rfl fun j hj => ?_
  change absolute.total (p.coeff j) = _
  rw [absolute.total_range (hp.hx j (mem_range.mp hj))]
  exact sum_congr rfl fun i hi => by rw [lane_eq p (mem_range.mp hi)]; rfl

lemma norm_le_mass (p : Plane) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖atXY x y p‖ ≤ (mass p:ℝ) := by
  apply absolute.poly.eval_le (eval₂RingHom (Int.castRingHom ℂ) x) _ p hy
  intro a
  apply absolute.eval_le (Int.castRingHom ℂ) _ a hx
  intro b
  change ‖(b:ℂ)‖ ≤ ((|b|:ℤ):ℝ)
  rw [Complex.norm_intCast,Int.cast_abs]

/-- Packed mass soundness needs an independent no-carry estimate on every digit. -/
theorem check_mass (hp : Box p stride rows)
    (hb : ∀ j < rows, ∀ i < stride, (t:ℤ) + |(p.coeff j).coeff i| < (2:ℤ)^w)
    (h : check w (rows*stride) t (encode w stride p) e) :
    mass p ≤ ((e % (radix w-1) : ℕ) : ℤ) := by
  rw [mass_eq_sum hp]
  rw [encode_eq_pack w hp] at h
  refine PackedSigns.check_mass ?_ h
  intro i hi
  have hs : 0 < stride := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  rw [Nat.mul_comm] at hi
  exact hb _ (Nat.div_lt_of_lt_mul hi) _ (Nat.mod_lt i hs)

theorem bound (hp : Box p stride rows)
    (hb : ∀ j < rows, ∀ i < stride, (t:ℤ) + |(p.coeff j).coeff i| < (2:ℤ)^w)
    (h : check w (rows*stride) t (encode w stride p) e)
    {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖atXY x y p‖ ≤ ((e % (radix w-1) : ℕ) : ℝ) := by
  apply (norm_le_mass p hx hy).trans
  simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (check_mass hp hb h)

end Plane
end SphericalCovering.AngularLoss.Exterior.C16

module

public import ExteriorConeFactors
public import ExteriorConeSeedWeights
import all ExteriorLaurentGrid
import all ExteriorPlane

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Moment
open Ops Finset Polynomial Cone.Seed

/-- Nonnegative standard Chebyshev coefficients. `Rows` includes the τ
multiplicity; only the positive physical frequencies still need doubling. -/
def original (r : Rows) (k i : ℕ) : ℤ :=
  (Weight.copies k:ℤ) * ((r[k]?.getD [])[i]?.getD 0)

/-- Round to 44 fractional bits, with half ticks rounded toward +∞. -/
def quant (r : Rows) (k i : ℕ) : ℤ :=
  if k < 36 ∧ i < 16 then (original r k i + 2^55) / 2^56 else 0

def accumulate (f : ℕ → Data 53 223) : ℕ → Data 53 223
  | 0 => 0
  | n+1 => accumulate f n + f n

/-- Mirror the reciprocal coordinate only. The two terms at `i=0`
coincide, including the factor two in the packet denominator. -/
def pack (r : Rows) : Data 53 223 :=
  accumulate (fun k => accumulate (fun i =>
    Data.monomial (15+i) k (quant r k i) + Data.monomial (15-i) k (quant r k i)) 16) 36

noncomputable section

private lemma accumulate_models (d : ℕ → Data 53 223) (f : ℕ → Plane) (n : ℕ)
    (h : ∀ k, Models (d k) (f k)) : Models (accumulate d n) (∑ k ∈ range n, f k) := by
  induction n with
  | zero => rw [sum_range_zero]; exact Models.zero
  | succ n ih => rw [accumulate, sum_range_succ]; exact ih.add (h n)

private lemma models_monomial (i k : ℕ) (v : ℤ) :
    Models (Data.monomial i k v : Data 53 223) (monomial k (monomial i v)) := by
  have hm := Models.monomial (stride := 53) (w := 223) i k v
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rw [← C_eq_intCast (R := Polynomial ℤ) v, ← C_eq_intCast (R := ℤ) v, Int.cast_id] at hm
  exact hm

def row (r : Rows) (k : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range 16, (monomial (15+i) (quant r k i) + monomial (15-i) (quant r k i))

def packedPlane (r : Rows) : Plane := ∑ k ∈ range 36, monomial k (row r k)

lemma pack_models (r : Rows) : Models (pack r) (packedPlane r) := by
  unfold pack packedPlane
  apply accumulate_models
  intro k
  rw [row, map_sum]
  apply accumulate_models
  intro i
  rw [map_add]
  exact (models_monomial ..).add (models_monomial ..)

lemma pack_box (r : Rows) : Plane.Box (packedPlane r) 31 36 := by
  unfold packedPlane
  refine ⟨Plane.row_degree _ (by decide : 0 < 36), fun k hk => ?_⟩
  rw [Plane.row_coeff, ite_eq_left hk, Nat.lt_iff_le_pred (by decide : 0 < 31),
    natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [row, finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  simp only [coeff_add, coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega : 15+i ≠ j),
    ite_eq_right (by omega : 15-i ≠ j), add_zero]

private lemma extract (j : ℕ) (hj : j < 53) (v : ℤ) (u : ℂ) :
    (∑ l ∈ range 53, (((monomial j v : Polynomial ℤ).coeff l : ℤ):ℂ) * u^l) = v*u^j := by
  rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro l _ hl
    simp [coeff_monomial, hl.symm]

variable {u : ℂ} {τ : ℝ}

private lemma pair (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ))
    (i : ℕ) (hi : i < 16) (q : ℤ) :
    ((q:ℂ)*u^(15+i) + q*u^(15-i)) / u^15 = ↑(2*(q:ℝ)*cheb (82*τ-1) i) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h := Laurent.symmetric hn he i
  push_cast
  rw [mul_comm (2:ℂ), mul_assoc, h, inv_pow, div_eq_iff (pow_ne_zero 15 hn),
    pow_add, show u^(15-i) = u^15 / u^i from
      (eq_div_iff (pow_ne_zero i hn)).mpr (by rw [← pow_add, Nat.sub_add_cancel (by omega)])]
  field_simp

theorem packed_value (r : Rows) (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ))
    (k : ℕ) (hk : k < 36) :
    ((∑ j ∈ range 53, (((packedPlane r).coeff k).coeff j:ℂ)*u^j)/u^15).re =
      ∑ i ∈ range 16, 2*(quant r k i:ℝ)*cheb (82*τ-1) i := by
  rw [packedPlane, Plane.row_coeff, ite_eq_left hk, row]
  simp only [finsetSum_coeff, Int.cast_sum, sum_mul]
  rw [sum_comm, sum_div, Complex.re_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  simp only [coeff_add, Int.cast_add, add_mul, sum_add_distrib]
  rw [extract _ (by omega), extract _ (by omega), pair hu he i h, Complex.ofReal_re]

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Moment

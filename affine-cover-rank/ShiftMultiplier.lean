import FlatGeometry
import SpectralTail

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n m : ℕ}

/-- Fourier multiplier on a linear image, realized by shifts in the primal image. -/
def shiftFilter (A : Cube m →ₗ[ZMod 2] Cube n) (w : Cube m → ℝ) (f : Cube n → ℝ)
    (z : Cube n) : ℝ := ∑ t, walsh w t / 2^m * f (A t + z)

theorem walsh_shiftFilter (A : Cube m →ₗ[ZMod 2] Cube n) (w : Cube m → ℝ) (f : Cube n → ℝ)
    (u : Cube n) : walsh (shiftFilter A w f) u = w (tr A u) * walsh f u := by
  let c := fun t => walsh w t / 2 ^ m
  have shift (t) : ∑ z, f (A t + z) * chi u z = chi (tr A u) t * walsh f u := by
    rw [show chi (tr A u) t = chi u (A t) from congrArg sgn (dot_tr _ _ _)]
    convert row_transform f u (A t) using 1
    exact sum_congr rfl fun z _ => by rw [add_comm, mul_comm]
  have inverse : ∑ t, c t * chi (tr A u) t = w (tr A u) := by
    simp only [c, div_mul_eq_mul_div, ← sum_div]
    rw [show ∑ t, walsh w t * chi (tr A u) t = ∑ t, walsh w t * chi t (tr A u) from
      sum_congr rfl fun _ _ => by rw [chi_comm], walsh_inversion]
    field_simp
  change ∑ z, (∑ t, c t * f (A t + z)) * chi u z = _
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, shift, ← mul_assoc, ← sum_mul, inverse]

/-- Multiplication by a function of `Aᵀu` needs only shifts in the image of `A`. -/
theorem shift_multiplier (f : Cube n → ℝ) (A : Cube m →ₗ[ZMod 2] Cube n)
    (X U Y : Finset (Cube n)) (stable : ∀ x ∈ U, ∀ t, x + A t ∈ X) (w : Cube m → ℝ) :
    ∃ g : Cube n → ℝ, (∀ u, walsh g u = w (tr A u) * walsh f u) ∧
      (tbl g U Y).rank ≤ (tbl f X Y).rank := by
  classical
  let c := fun t => walsh w t / 2 ^ m
  let g := shiftFilter A w f
  refine ⟨g, walsh_shiftFilter A w f, ?_⟩
  · let R : Matrix U X ℝ := Matrix.of fun x v =>
      ∑ t, if x.val + A t = v.val then c t else 0
    have factor : tbl g U Y = R * tbl f X Y := by
      ext x y
      simp only [tbl, Matrix.of_apply, R, Matrix.mul_apply, sum_mul, g, shiftFilter, c]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      let v : X := ⟨x.val + A t, stable x.val x.property t⟩
      rw [sum_eq_single v]
      · simp only [v, ite_true, add_assoc, add_left_comm]
      · intro z _ hz
        rw [ite_eq_right (fun h => hz (Subtype.ext h.symm)), zero_mul]
      · simp
    rw [factor]
    exact Matrix.rank_mul_le_right _ _

end
end AffineCoverRank.Flats

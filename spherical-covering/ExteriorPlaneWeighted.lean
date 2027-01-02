module

public import ExteriorPlaneOps
public import ExteriorPackedWeights

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Ops
open Polynomial Finset PackedSigns

variable {m w r maxWeight : ℕ} {W : ℕ → ℕ} {d : Data m w} {p : Plane} {u : ℂ}

/-- Each weight acts on one slow-coordinate row. The actual support box is
proved separately, so intermediate overestimates of `cols` and `rows` do not
prevent using the packed word when its mass budget is safe. -/
def Data.weightedCharge (d : Data m w) (r maxWeight : ℕ) (W : ℕ → ℕ) : ℕ :=
  if d.budget < 2^w ∧ maxWeight*d.budget < radix w-1 then
    weighted w m r d.word W
  else maxWeight*d.budget

namespace Models

/-- The packed charge bounds the coefficient mass with arbitrary nonnegative
row weights, including the structural fallback when carries are possible. -/
theorem weighted_mass (hp : Models d p) (hb : Plane.Box p m r) (hW : ∀ k < r, W k ≤ maxWeight) :
    ∑ k ∈ range r, (W k:ℤ) * ∑ j ∈ range m, |(p.coeff k).coeff j| ≤
      (d.weightedCharge r maxWeight W : ℤ) := by
  have hm := hp.mass
  rw [Plane.mass_eq_sum hb] at hm
  unfold Data.weightedCharge
  split
  · rename_i h
    rw [Nat.mul_comm r m] at hm
    rw [hp.word,Plane.encode_eq_pack w hb,Nat.mul_comm r m,weighted_eq hm hW h.2 h.1]
    apply le_of_eq
    refine sum_congr rfl fun k _ => congrArg ((W k:ℤ) * ·) (sum_congr rfl fun j hj => ?_)
    rw [Nat.add_comm (k*m),Plane.lane_eq p (mem_range.mp hj)]
  · rw [Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Int.natCast_nonneg _))
    rw [Plane.blocks,mul_sum]
    refine sum_le_sum fun k hk => ?_
    have he : (∑ j ∈ range m, |Plane.lane p m (j+k*m)|) = ∑ j ∈ range m, |(p.coeff k).coeff j| :=
      sum_congr rfl fun j hj => by rw [Plane.lane_eq p (mem_range.mp hj)]
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hW k (mem_range.mp hk))
      (sum_nonneg fun _ _ => abs_nonneg _)

/-- Removing the Laurent offset in the unit phase does not enlarge a slice. -/
theorem slice_norm (p : Plane) (m k center : ℕ) (hu : ‖u‖ = 1) :
    ‖(∑ j ∈ range m, ((p.coeff k).coeff j:ℂ)*u^j) / u^center‖ ≤
      ∑ j ∈ range m, |((p.coeff k).coeff j:ℝ)| := by
  rw [norm_div,norm_pow,hu,one_pow,div_one]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_intCast]

theorem weighted_norm (hp : Models d p) (hb : Plane.Box p m r) (hW : ∀ k < r, W k ≤ maxWeight)
    (hu : ‖u‖ = 1) (center : ℕ) :
    ∑ k ∈ range r, (W k:ℝ) * ‖(∑ j ∈ range m, ((p.coeff k).coeff j:ℂ)*u^j) / u^center‖ ≤
      (d.weightedCharge r maxWeight W : ℝ) := by
  have h := (Int.cast_le (R := ℝ)).mpr (hp.weighted_mass hb hW)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_abs] at h
  exact le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (slice_norm p m k center hu) (Nat.cast_nonneg _)) h

/-- Weighted absolute sum of the real Chebyshev coefficients after evaluating
only the fast (phase) coordinate. -/
theorem weighted_bound (hp : Models d p) (hb : Plane.Box p m r) (hW : ∀ k < r, W k ≤ maxWeight)
    (hu : ‖u‖ = 1) (center : ℕ) :
    ∑ k ∈ range r, (W k:ℝ) * |((∑ j ∈ range m, ((p.coeff k).coeff j:ℂ)*u^j) / u^center).re| ≤
      (d.weightedCharge r maxWeight W : ℝ) := by
  refine le_trans (sum_le_sum fun k _ => ?_) (hp.weighted_norm hb hW hu center)
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)

end Models
end SphericalCovering.AngularLoss.Exterior.C16.Ops

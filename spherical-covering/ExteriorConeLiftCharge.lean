module

public import ExteriorConeChunk
public import ExteriorConeContraction

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Chunk
open Finset Set

/-- The convolution is accumulated as a signed integer before taking the
weighted mass. Reference rows use 50 bits versus 90 in field × moment. -/
def residual (d : ℕ) (b : ℕ → Chunk) (ref : ℕ → ℕ → Block) (j i : ℕ) : Block :=
  accumulate (fun k => ((b k).data i).scale (PowerLift.factor d k j)) (d+1) -
    (ref j i).scale (2^40 * 4^d)

def residualFee (d o : ℕ) (b : ℕ → Chunk) (ref : ℕ → ℕ → Block) (j i : ℕ) : ℚ :=
  (fee (residual d b ref j i) o:ℚ) / (2^90*4^d)

noncomputable section
variable {d o : ℕ} {b : ℕ → Chunk} {ref : ℕ → ℕ → Block}
    {u : ℂ} {a x X T : ℝ} {p q : ℕ → ℕ → Plane}

private lemma row_error (hu : ‖u‖ = 1) (o : ℕ)
    (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a)
    (j i : ℕ) (hp : ∀ k < d+1, Supports ((b k).data i) (p k i))
    (hq : Supports (ref j i) (q j i)) :
    |atOrder o a x (fun z => (∑ k ∈ range (d+1), (PowerLift.factor d k j:ℝ) / 4^d *
      (spatial (p k i) u 26 z / 2^90)) - spatial (q j i) u 26 z / 2^50)| ≤
      (residualFee d o b ref j i:ℝ) := by
  let r : Plane := (∑ k ∈ range (d+1), (PowerLift.factor d k j:ℤ) * p k i) -
    ((2^40 * 4^d:ℤ):Plane)*q j i
  have hr : Supports (residual d b ref j i) r :=
    (Supports.accumulate fun k hk => (hp k hk).scale (PowerLift.factor d k j)).sub
      (hq.scale (2^40 * 4^d))
  have he : (fun z => (∑ k ∈ range (d+1), (PowerLift.factor d k j:ℝ) / 4^d *
      (spatial (p k i) u 26 z / 2^90)) - spatial (q j i) u 26 z / 2^50) =
      fun z => (1/(2^90 * 4^d:ℝ)) * spatial r u 26 z := by
    funext z
    unfold r
    rw [spatial_sub, spatial_sum, mul_sub, mul_sum]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [spatial_scale]
      push_cast
      ring
    · rw [spatial_scale]
      push_cast
      field_simp
      ring
  rw [he, atOrder_scale o hne (spatial_differentiable r u 26 a), abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 1/(2^90*4^d)), one_div, inv_mul_eq_div,
    residualFee]
  push_cast
  exact div_le_div_of_nonneg_right (hr.fee_le hu o ha hx hne) (by positivity)

lemma lifted_error (hu : ‖u‖ = 1) (o : ℕ)
    (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a)
    (hT : T ∈ Icc (0:ℝ) 1) (hX : |X| ≤ 1)
    (hp : ∀ k < d+1, ∀ i < 14, Supports ((b k).data i) (p k i))
    (hq : ∀ j ≤ d, ∀ i < 14, Supports (ref j i) (q j i)) :
    |atOrder o a x (fun z => (∑ k ∈ range (d+1), T^k * value (p k) u X z) -
      ∑ j ∈ range (d+1), ∑ i ∈ range 14, cheb X i * cheb (2*T-1) j *
        (spatial (q j i) u 26 z / 2^50))| ≤
      ∑ j ∈ range (d+1), ∑ i ∈ range 14, (residualFee d o b ref j i:ℝ) := by
  have h := atOrder_power_error o hne hT hX d (range (d+1)) (fun k => k) (range 14)
    (fun k hk => Nat.le_of_lt_succ (mem_range.mp hk))
    (fun k i z => spatial (p k i) u 26 z / 2^90)
    (fun j i z => spatial (q j i) u 26 z / 2^50)
    (fun k _ i _ => (spatial_differentiable _ _ _ a).div_const _)
    (fun j _ i _ => (spatial_differentiable _ _ _ a).div_const _)
    (fun j hj i hi => row_error hu o ha hx hne j i
      (fun k hk => hp k hk i (mem_range.mp hi))
      (hq j (Nat.le_of_lt_succ (mem_range.mp hj)) i (mem_range.mp hi)))
  simpa only [value, mul_sum, mul_assoc] using h

/-- At each power the two input quantizations have already been charged.
Only the difference of the two lifted polynomials is charged per output cell. -/
theorem comparison {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hu : ‖u‖ = 1) (ha : a ∈ Icc (-2.25:ℝ) 3.25) (hx : x ∈ Icc (-2.25:ℝ) 3.25)
    (hne : x ≠ a) (hT : T ∈ Icc (0:ℝ) 1) (hX : |X| ≤ 1)
    (h : ∀ k ≤ d, (b k).Correct o u X a x (F k))
    (hq : ∀ j ≤ d, ∀ i < 14, Supports (ref j i) (q j i))
    (eq : ∀ z, g z = ∑ j ∈ range (d+1), ∑ i ∈ range 14,
      cheb X i * cheb (2*T-1) j * (spatial (q j i) u 26 z / 2^50)) :
    |atOrder o a x (fun z => ∑ k ∈ range (d+1), T^k * F k z) - atOrder o a x g| ≤
      ((∑ k ∈ range (d+1), (b k).error : ℚ):ℝ) +
      ((∑ j ∈ range (d+1), ∑ i ∈ range 14, residualFee d o b ref j i : ℚ):ℝ) := by
  choose! p hp he using fun k hk => (h k hk).witness
  let v := fun z => ∑ k ∈ range (d+1), T^k * value (p k) u X z
  have hd : DifferentiableAt ℝ v a :=
    DifferentiableAt.fun_sum fun k _ => (value_diff (p k) u X a).const_mul _
  have hg : DifferentiableAt ℝ g a := by
    rw [funext eq]
    exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun i _ =>
      ((spatial_differentiable _ _ _ a).div_const _).const_mul _
  push_cast
  refine (abs_sub_le _ (atOrder o a x v) _).trans (add_le_add ?_ ?_)
  · have hf := fun k (hk : k ∈ range (d+1)) => (h k (Nat.le_of_lt_succ (mem_range.mp hk))).diff
    unfold v
    rw [atOrder_sum o hne _ (fun k z => T^k * F k z) (fun k hk => (hf k hk).const_mul _),
        atOrder_sum o hne _ (fun k z => T^k * value (p k) u X z)
          (fun k _ => (value_diff (p k) u X a).const_mul _), ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [atOrder_scale o hne (hf k hk), atOrder_scale o hne (value_diff (p k) u X a),
      ← mul_sub, abs_mul, abs_pow, abs_of_nonneg hT.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hT.1 hT.2)).trans
      (he k (Nat.le_of_lt_succ (mem_range.mp hk)))
  · rw [← atOrder_sub o hne hd hg, funext eq]
    exact lifted_error hu o ha hx hne hT hX (fun k hk => hp k (Nat.le_of_lt_succ hk)) hq

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Chunk

module

public import PachUpperBall
public import PachUpperTree

@[expose] public section

namespace PachSelection

open Matrix Finset Real

variable {k : ℕ}

/-- The averaging term in the tree matrix restores the homogeneous coordinate;
its other contributions are a common translation by the centroid. -/
theorem ballAugment_tree_abs_det (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) :
    |(ballAugment (fun i => p + ∑ j, t i j • (x j - x i))).det| =
      |(treeMatrix t).det| * |(ballAugment x).det| := by
  let z := fun i => p + ∑ j, t i j • (x j - x i)
  let c := ((k : ℝ) + 1)⁻¹ • (∑ j, x j)
  have he : treeMatrix t * ballAugment x = ballAugment (fun i => -(z i - (p + c))) := by
    unfold treeMatrix
    rw [Matrix.add_mul, Matrix.sub_mul]
    ext i j
    cases j using Fin.cases with
    | zero =>
      have hd : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [Matrix.mul_apply, diagonal_apply, mul_inv_cancel₀ hd]
    | succ j =>
      rw [Matrix.add_apply, Matrix.sub_apply, diagonal_mul]
      simp [Matrix.mul_apply, z, c, WithLp.ofLp_sum, Finset.sum_apply, mul_sub,
        sum_sub_distrib, sum_mul, mul_sum]
      ring
  rw [← abs_mul, ← det_mul, he, ballAugment_abs_det_neg, ballAugment_det_sub]

private theorem ball_factor_cancel (hk : 0 < k) :
    (((k : ℝ) / (k + 1)) ^ k / k.factorial) *
      (√((k : ℝ) + 1) * (((k : ℝ) + 1) / k) ^ ((k : ℝ) / 2)) =
      √((k : ℝ) + 1) / k.factorial * ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) := by
  let q := (k : ℝ) / (k + 1)
  have hq : 0 < q := by unfold q; positivity
  have he : ((k : ℝ) + 1) / k = q⁻¹ := (inv_div _ _).symm
  have hp : q ^ k = q ^ ((k : ℝ) / 2) * q ^ ((k : ℝ) / 2) := by
    rw [← rpow_add hq, add_halves, rpow_natCast]
  rw [he, inv_rpow hq.le, hp]
  have hn := (rpow_pos_of_pos hq ((k : ℝ) / 2)).ne'
  change _ = _ * q ^ ((k : ℝ) / 2)
  field_simp

/-- The product form of the unit-ball estimate; no division by a Jacobian or a
volume is needed, so the comparison also covers degenerate point families. -/
theorem ball_volume_prod_le (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (V : Fin (k+1) → ℝ) (ht : ∀ i j, i ≠ j → 0 < t i j)
    (hz : ∀ i, ‖p + ∑ j, t i j • (x j - x i)‖ ≤ 1) (hV : ∀ i, 0 ≤ V i)
    (hrow : ∀ i, V i ≤ |(ballAugment x).det| * ((k : ℝ)^k / k.factorial) *
      ∏ j ∈ univ.erase i, t i j) :
    ∏ i, V i ≤ (√((k : ℝ) + 1) / k.factorial *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)) ^ (k+1) := by
  have hv := prod_le_prod₀ (s := univ) (fun i _ => hV i) (fun i _ => hrow i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hv
  have hb := ballAugment_det_le hk _ hz
  rw [ballAugment_tree_abs_det] at hb
  have ht' := tree_det_bound t (by simp) ht
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ht'
  let a := ((k : ℝ) / (k + 1)) ^ k / k.factorial
  let D := |(ballAugment x).det|
  have ha : 0 ≤ a := by unfold a; positivity
  have he : D * ((k : ℝ)^k / k.factorial) = a * D * ((k : ℝ) + 1)^k := by
    unfold a
    rw [div_pow]
    field_simp
  rw [← ball_factor_cancel hk]
  refine hv.trans ?_
  rw [he, mul_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht' (by unfold D; positivity)).trans ?_
  rw [← mul_pow, mul_assoc, mul_comm D]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb ha) _

/-- Dividing the volumes by the volume of the unit ball yields the normalized
geometric mean with the exact constant used in the sharp rate. -/
theorem ball_volume_geom_mean_le (hk : 0 < k) (V : Fin (k+1) → ℝ)
    (hV : ∀ i, 0 ≤ V i)
    (hprod : ∏ i, V i ≤ (√((k : ℝ) + 1) / k.factorial *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)) ^ (k+1)) :
    (∏ i, V i / ballKappa k) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤
      √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
        ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) := by
  have hb := ballKappa_pos hk
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have h := div_le_div_of_nonneg_right hprod (pow_nonneg hb.le (k+1))
  rw [← div_pow] at h
  refine (rpow_le_rpow (div_nonneg (prod_nonneg fun i _ => hV i) (by positivity))
    h (by positivity : 0 ≤ (↑(k+1 : ℕ) : ℝ)⁻¹)).trans ?_
  rw [pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero k)]
  exact le_of_eq (by ring)

end PachSelection

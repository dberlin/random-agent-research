module

public import ApexProductTree
public import ApexProductContact
public import PachShear

/-! Exact determinant and translation factors in the common-apex estimate. -/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Real ConeRow
open scoped RealInnerProductSpace

variable {k : ℕ}

/-- The contact pyramid volume divided by the regular contact pyramid volume
`κₖ Uₖ` from Theorems 7 and 10. -/
noncomputable def apexPyramidRatio (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (i : Fin (k+1)) : ℝ :=
  (|(ballAugment x).det| * ((k : ℝ)^k / k.factorial) * (∏ j ∈ univ.erase i, t i j)) /
    (√((k : ℝ) + 1) / k.factorial * ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2))

/-- Equilateral simplices, with strictly positive edge length. -/
def ApexRegular (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∀ i j, i ≠ j → ‖x i - x j‖ = l

private noncomputable def contactScale (k : ℕ) : ℝ :=
  √(k : ℝ) ^ k / √((k : ℝ) + 1) ^ (k+1)

private theorem ratio_eq (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (i : Fin (k+1)) :
    apexPyramidRatio x t i = (contactScale k * |(ballAugment x).det|) *
      (((k : ℝ) + 1)^k * ∏ j ∈ univ.erase i, t i j) := by
  have hk' : 0 < (k : ℝ) := by positivity
  have he : ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) =
      (√(k : ℝ) / √((k : ℝ) + 1)) ^ k := by
    rw [← sqrt_div hk'.le, sqrt_eq_rpow, ← rpow_mul_natCast (by positivity : 0 ≤ (k : ℝ)/(k+1))]
    congr 1; ring
  have hs (a : ℝ) (ha : 0 ≤ a) : a ^ k = (√a ^ k)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt ha]
  unfold apexPyramidRatio contactScale
  rw [he, div_pow, pow_succ, hs k hk'.le, hs ((k : ℝ)+1) (by positivity)]
  field_simp

private noncomputable def coord (z : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (i : Option (Fin k)) : Fin k → ℝ := WithLp.ofLp (z ((finSuccEquiv k).symm i))

private theorem dot_eq (a b : EuclideanSpace ℝ (Fin k)) :
    WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪a,b⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem contact_abs_eq (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) :
    |(normalizedContact (coord z)).det| = contactScale k * |(ballAugment z).det| := by
  let e := finSuccEquiv k
  have he : (Matrix.of fun i (j : Option (Fin k)) => j.elim 1 (coord z i)) =
      (ballAugment z).reindex e e := by
    ext i j
    cases j <;> rfl
  rw [det_normalizedContact, Fintype.card_fin, he, Matrix.det_reindex_self, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ √(k : ℝ) ^ k / √((k : ℝ) + 1) ^ (k+1))]
  rfl

private theorem compensate (hk : 0 < k) {p : EuclideanSpace ℝ (Fin k)} (hp : ‖p‖ < 1)
    {z : Fin (k+1) → EuclideanSpace ℝ (Fin k)} (hz : ∀ i, ‖z i‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    let δ := contactScale k * |(ballAugment z).det|
    let H := (∏ i, (1 - ⟪p, z i⟫)) ^ (r / ((k : ℝ) + 1))
    δ * H ≤ 1 ∧ (δ * H = 1 → p = 0 ∧ ∀ i j, i ≠ j → ⟪z i, z j⟫ = -1 / (k : ℝ)) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hp' : WithLp.ofLp p ⬝ᵥ WithLp.ofLp p < 1 := by
    rw [dot_eq, real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg p]
  have hz' (i) : coord z i ⬝ᵥ coord z i = 1 := by
    unfold coord
    rw [dot_eq, real_inner_self_eq_norm_sq, hz, one_pow]
  have he : (∏ i, (1 - WithLp.ofLp p ⬝ᵥ coord z i)) = ∏ i, (1 - ⟪p,z i⟫) := by
    rw [← Equiv.prod_comp (finSuccEquiv k).symm (fun i => 1 - ⟪p, z i⟫)]
    exact prod_congr rfl fun i _ => by unfold coord; rw [dot_eq]
  have h := det_contact_compensation hz' hp' hr.le hr'
  have eh := det_contact_compensation_eq_iff hz' hp' hr.le hr'
  rw [contact_abs_eq, he, Fintype.card_fin] at h eh
  refine ⟨h, fun h1 => ?_⟩
  obtain ⟨h0, hg⟩ := eh.mp h1
  refine ⟨?_, fun i j hij => ?_⟩
  · exact congrArg (WithLp.toLp 2) (h0.resolve_left hr.ne')
  · have he' := hg _ _ ((finSuccEquiv k).injective.ne hij)
    simpa only [coord, Equiv.symm_apply_apply, dot_eq] using he'

private theorem regular_of_tree (hk : 0 < k) (x z : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hz : ∀ i, z i = ∑ j, t i j • (x j - x i)) (hu : ∀ i, ‖z i‖ = 1)
    (hg : ∀ i j, i ≠ j → ⟪z i, z j⟫ = -1 / (k : ℝ))
    (ht : ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → t i j = c) : ApexRegular x := by
  obtain ⟨c, hc, ht⟩ := ht
  have he (i) : z i = c • ((∑ j, x j) - ((k : ℝ) + 1) • x i) := by
    rw [hz]
    have hf (j) : t i j • (x j - x i) = c • (x j - x i) := by
      by_cases h : i = j
      · simp [h]
      · rw [ht i j h]
    simp only [hf, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  refine ⟨√(2 + 2 / (k : ℝ)) / (c * ((k : ℝ)+1)), by positivity, fun i j hij => ?_⟩
  have ed : z j - z i = (c * ((k : ℝ)+1)) • (x i - x j) := by
    rw [he, he, ← smul_sub, sub_sub_sub_cancel_left, ← smul_sub, mul_smul]
  have hs := norm_sub_sq_real (z j) (z i)
  rw [hu, hu, hg j i hij.symm, ed, norm_smul, Real.norm_of_nonneg (by positivity)] at hs
  rw [eq_div_iff (by positivity), mul_comm]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ c * ((k : ℝ) + 1) * ‖x i - x j‖)]
  congr 1
  rw [hs]
  ring

theorem apexHeight_pos {p z : EuclideanSpace ℝ (Fin k)} (hp : ‖p‖ < 1) (hz : ‖z‖ = 1) :
    0 < 1 - ⟪p,z⟫ := by
  have hp' : WithLp.ofLp p ⬝ᵥ WithLp.ofLp p < 1 := by
    rw [dot_eq, real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg p]
  have hz' : WithLp.ofLp z ⬝ᵥ WithLp.ofLp z = 1 := by
    rw [dot_eq, real_inner_self_eq_norm_sq, hz, one_pow]
  rw [← dot_eq]
  exact sub_pos.mpr (abs_lt.mp (contact_abs_dot_lt_one hp' hz')).2

/-- The exact joint bound on all contact pyramids and heights, with rigidity.
It applies to any positive coefficients yielding unit contacts, not only to the
optimizers. The ratio and the height are the two supporting-power variables. -/
theorem apexProduct_bound (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0) (hp : ‖p‖ < 1)
    (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (z : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (ht : ∀ i j, i ≠ j → 0 < t i j) (hz : ∀ i, z i = p + ∑ j, t i j • (x j - x i))
    (hu : ∀ i, ‖z i‖ = 1) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    let Q := (∏ i, apexPyramidRatio x t i) * (∏ i, (1 - ⟪p,z i⟫)) ^ r
    Q ≤ 1 ∧ (Q = 1 → p = 0 ∧ ApexRegular x) := by
  let D := contactScale k * |(ballAugment x).det|
  let H := (∏ i, (1 - ⟪p,z i⟫)) ^ (r / ((k : ℝ) + 1))
  let B := (((k : ℝ)+1)^k)^(k+1) * ∏ i, ∏ j ∈ univ.erase i, t i j
  have hD : 0 < D := mul_pos (by unfold contactScale; positivity) (abs_pos.mpr hx)
  have hh (i) : 0 < 1 - ⟪p,z i⟫ := apexHeight_pos hp (hu i)
  have hH : 0 < H := rpow_pos_of_pos (prod_pos fun i _ => hh i) _
  have hHpow : H ^ (k+1) = (∏ i, (1 - ⟪p,z i⟫)) ^ r := by
    unfold H
    rw [← rpow_mul_natCast (prod_nonneg fun i _ => (hh i).le), Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity)]
  have htree := tree_det_bound t (by simp) ht
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at htree
  have ht' : B ≤ |(treeMatrix t).det| ^ (k+1) := htree
  have e : (∏ i, apexPyramidRatio x t i) * (∏ i, (1 - ⟪p,z i⟫)) ^ r =
      (D * H) ^ (k+1) * B := by
    simp only [ratio_eq hk, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [← hHpow, mul_pow D H]; unfold D B; ring
  have h := compensate hk hp hu hr hr'
  dsimp only at h
  have ez : |(ballAugment z).det| = |(treeMatrix t).det| * |(ballAugment x).det| := by
    rw [show z = _ from funext hz, ballAugment_tree_abs_det]
  rw [ez] at h
  have ef : contactScale k * (|(treeMatrix t).det| * |(ballAugment x).det|) * H =
      (D * H) * |(treeMatrix t).det| := by unfold D; ring
  rw [ef] at h
  have nn : 0 ≤ D * H * |(treeMatrix t).det| := by positivity
  have hle := pow_le_pow_left₀ nn h.1 (k+1)
  rw [one_pow] at hle
  have hmid := mul_le_mul_of_nonneg_left ht' (pow_nonneg (mul_pos hD hH).le (k+1))
  rw [← mul_pow] at hmid
  dsimp only
  rw [e]
  refine ⟨hmid.trans hle, fun he => ?_⟩
  have h1 := le_antisymm hle (he.symm.le.trans hmid)
  have h2 := h.2 (le_antisymm h.1 ((pow_le_pow_iff_left₀ zero_le_one nn
    (Nat.succ_ne_zero k)).mp (by rw [h1, one_pow])))
  have et : B = |(treeMatrix t).det| ^ (k+1) := by
    apply mul_left_cancel₀ (pow_pos (mul_pos hD hH) (k+1)).ne'
    rw [he, ← mul_pow, h1]
  have ht1 := tree_det_rigidity t (by simpa using hk) ht (by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using et)
  exact ⟨h2.1, regular_of_tree hk x z t (fun i => by rw [hz, h2.1, zero_add]) hu h2.2 ht1⟩

end PachSelection

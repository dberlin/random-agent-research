module

public import ApexProductPower

/-! The regular solid angle via the Gram matrix of the edges at a vertex. -/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Real ConeRow
open scoped RealInnerProductSpace

variable {k : ℕ}

/-- In the coordinate simplex, a combination of the `k` edges has squared
length `(∑ u)² + ∑ u²`. -/
def regularAngleBody (k : ℕ) : Set (Fin k → ℝ) :=
  {u | (∀ j, 0 ≤ u j) ∧ (∑ j, u j)^2 + ∑ j, (u j)^2 ≤ 1}

/-- The normalized angle `ρₖ` in Theorems 7, 9 and 10. -/
noncomputable def regularSolidAngle (k : ℕ) : ℝ :=
  √((k : ℝ)+1) * volume.real (regularAngleBody k) / ballKappa k

theorem regularSolidAngle_pos (hk : 0 < k) : 0 < regularSolidAngle k := by
  let S (r : ℝ) := {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ r}
  have hs : S (1/2) ⊆ regularAngleBody k := by
    rintro u ⟨hu, h⟩
    have hh : ∑ j, u j ^ 2 ≤ (∑ j, u j) ^ 2 := by
      rw [sq (∑ j, u j), sum_mul]
      exact sum_le_sum fun j _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (single_le_sum (f := u) (fun i _ => hu i) (mem_univ j)) (hu j)
    refine ⟨hu, ?_⟩
    nlinarith [sum_nonneg (s := univ) fun j _ => hu j]
  have hs' : regularAngleBody k ⊆ S 1 := by
    rintro u ⟨hu, h⟩
    exact ⟨hu, by nlinarith [sum_nonneg (s := univ) fun j => fun _ => sq_nonneg (u j)]⟩
  have hf : volume (S 1) ≠ ⊤ := by
    have e : 0 < volume.real (S 1) := (coeff_simplex_volume k).symm ▸ (by positivity : 0 < 1 / (k.factorial : ℝ))
    intro he
    simp [Measure.real, he] at e
  have hm := measureReal_mono hs (measure_ne_top_of_subset hs' hf)
  have hpos : 0 < volume.real (S (1/2)) := by
    unfold S
    rw [coeff_simplex_volume_scaled k _ (by norm_num)]
    positivity
  exact div_pos (mul_pos (by positivity) (hpos.trans_le hm)) (ballKappa_pos hk)

private theorem regular_gram {x : Fin (k+1) → EuclideanSpace ℝ (Fin k)} (hx : ApexRegular x)
    (i : Fin (k+1)) : ∃ c : ℝ, 0 < c ∧ ∀ j l : Fin k,
      ⟪x (i.succAbove j) - x i, x (i.succAbove l) - x i⟫ =
        c^2 * ((if j = l then 1 else 0) + 1) := by
  obtain ⟨r,hr,he⟩ := hx
  refine ⟨√(r^2 / 2), by positivity, fun j l => ?_⟩
  rw [sq_sqrt (by positivity)]
  have hj := he (i.succAbove j) i (Fin.succAbove_ne _ _)
  have hl := he (i.succAbove l) i (Fin.succAbove_ne _ _)
  by_cases h : j = l
  · subst l
    rw [real_inner_self_eq_norm_sq, hj, ite_eq_left rfl]; ring
  · rw [ite_eq_right h]
    have hs := norm_sub_sq_real (x (i.succAbove j) - x i) (x (i.succAbove l) - x i)
    rw [sub_sub_sub_cancel_right, hj, hl,
      he (i.succAbove j) (i.succAbove l) (Fin.succAbove_right_injective.ne h)] at hs
    linarith

private theorem regular_jacobian {x : Fin (k+1) → EuclideanSpace ℝ (Fin k)} (i : Fin (k+1))
    {c : ℝ} (hc : 0 < c) (hg : ∀ j l : Fin k,
      ⟪x (i.succAbove j) - x i, x (i.succAbove l) - x i⟫ =
        c^2 * ((if j = l then 1 else 0) + 1)) :
    |(ballAugment x).det| = √((k : ℝ)+1) * c^k := by
  let a : Fin k → ℝ := fun _ => 1
  have he : (edges x i)ᵀ * edges x i = c^2 • (1 + vecMulVec a a) := by
    ext j l
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, vecMulVec_apply, show a j * a l = 1 by simp [a], ← hg]
    simp [edges, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h := congrArg Matrix.det he
  rw [det_mul, det_transpose, det_smul, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin,
    show a ⬝ᵥ a = (k : ℝ) by simp [a, dotProduct], ← sq] at h
  rw [← edges_det x i, ← Real.sqrt_sq (abs_nonneg _), sq_abs, h, add_comm (1 : ℝ),
    Real.sqrt_mul (by positivity), ← pow_mul, Nat.mul_comm, pow_mul,
    Real.sqrt_sq (by positivity), mul_comm]

private theorem regular_norm {x : Fin (k+1) → EuclideanSpace ℝ (Fin k)} (i : Fin (k+1))
    {c : ℝ} (hg : ∀ j l : Fin k,
      ⟪x (i.succAbove j) - x i, x (i.succAbove l) - x i⟫ =
        c^2 * ((if j = l then 1 else 0) + 1)) (u : Fin k → ℝ) :
    ‖liftEdges x i u‖^2 = (∑ j, c * u j)^2 + ∑ j, (c * u j)^2 := by
  rw [← real_inner_self_eq_norm_sq, liftEdges_apply, inner_sum,
    sq (∑ j, c * u j), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_inner, mul_sum]
  have he (l : Fin k) : ⟪u l • (x (i.succAbove l) - x i), u j • (x (i.succAbove j) - x i)⟫ =
      c * u j * (c * u l) + if l = j then (c * u j)^2 else 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, hg]
    by_cases h : l = j
    · subst l; simp; ring
    · simp [h]; ring
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- Every regular simplex, at every vertex and without any scale convention,
has the same normalized solid angle. -/
theorem ballConeVolume_regular (hk : 0 < k) {x : Fin (k+1) → EuclideanSpace ℝ (Fin k)}
    (hx : ApexRegular x) (i : Fin (k+1)) :
    ballConeVolume x i 0 = ballKappa k * regularSolidAngle k := by
  obtain ⟨c, hc, hg⟩ := regular_gram hx i
  let L := (diagonal fun _ : Fin k => c).toLin'
  have hL (u : Fin k → ℝ) (j : Fin k) : L u j = c * u j := by
    simp [L, toLin'_apply, mulVec_diagonal]
  have he (u : Fin k → ℝ) : u ∈ domain x i 0 ↔ L u ∈ regularAngleBody k := by
    rw [mem_domain, zero_add]
    simp only [regularAngleBody, Set.mem_ofPred_eq, hL, mul_nonneg_iff_of_pos_left hc,
      ← regular_norm i hg]
    exact and_congr_right fun _ => by constructor <;> intro h <;> nlinarith [norm_nonneg (liftEdges x i u)]
  have him : L '' domain x i 0 = regularAngleBody k := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩; exact (he u).mp hu
    · intro hv
      have e : L (fun j => v j / c) = v := funext fun j => by rw [hL, mul_div_cancel₀ _ hc.ne']
      exact ⟨_, (he _).mpr (e.symm ▸ hv), e⟩
  have hvol : volume.real (regularAngleBody k) = c^k * volume.real (domain x i 0) := by
    unfold Measure.real
    rw [← him, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), show LinearMap.det L = c^k by
        unfold L; rw [LinearMap.det_toLin', det_diagonal, prod_const, card_univ, Fintype.card_fin],
      abs_of_pos (pow_pos hc _)]
  rw [domain_volume, regular_jacobian i hc hg, regularSolidAngle,
    mul_div_cancel₀ _ (ballKappa_pos hk).ne', hvol, mul_assoc]

/-- Equality in the upper bound at a centered regular simplex, in all dimensions. -/
theorem apexProduct_regular (hk : 0 < k) {x : Fin (k+1) → EuclideanSpace ℝ (Fin k)}
    (hx : ApexRegular x) :
    (∏ i, ballConeVolume x i 0) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ = ballKappa k * regularSolidAngle k := by
  simp only [ballConeVolume_regular hk hx, prod_const, card_univ, Fintype.card_fin]
  exact pow_rpow_inv_natCast (mul_pos (ballKappa_pos hk) (regularSolidAngle_pos hk)).le
    (Nat.succ_ne_zero k)

end PachSelection

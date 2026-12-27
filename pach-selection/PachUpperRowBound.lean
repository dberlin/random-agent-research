module

public import PachUpperRow
public import PachUpperRowOpt
public import PachUpperSimplex
public import PachUpperBallProduct

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset ConeRow Real

variable {k : ℕ}

private theorem coeff_volume_bound (hk : 0 < k) {D : Set (Fin k → ℝ)}
    (hn : ∀ u ∈ D, ∀ j, 0 ≤ u j) {t : Fin k → ℝ} (ht : ∀ j, 0 < t j)
    (hs : ∀ u ∈ D, ∑ j, u j / t j ≤ k) :
    volume.real D ≤ (k : ℝ)^k / k.factorial * ∏ j, t j := by
  let S := {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ (k : ℝ)}
  let L := (diagonal t).toLin'
  have hsub : D ⊆ L '' S := by
    intro u hu
    refine ⟨fun j => u j / t j, ⟨fun j => div_nonneg (hn u hu j) (ht j).le, hs u hu⟩, ?_⟩
    ext j
    simp [L, toLin'_apply, mulVec_diagonal, mul_div_cancel₀ _ (ht j).ne']
  have hS : volume.real S = (k : ℝ)^k / k.factorial :=
    coeff_simplex_volume_scaled k k (by positivity)
  have him : volume.real (L '' S) = (k : ℝ)^k / k.factorial * ∏ j, t j := by
    unfold Measure.real
    rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      show LinearMap.det L = ∏ j, t j by unfold L; rw [LinearMap.det_toLin', det_diagonal],
      abs_of_pos (prod_pos fun j _ => ht j), mul_comm]
    exact congrArg (· * ∏ j, t j) hS
  rw [← him]
  refine measureReal_mono hsub ?_
  intro htop
  have hpos : 0 < volume.real (L '' S) := by
    rw [him]
    exact mul_pos (by positivity) (prod_pos fun j _ => ht j)
  simp [Measure.real, htop] at hpos

/-- Each positive-volume cone supplies an actual point in the unit ball and the
coefficient product controlling its volume. -/
theorem ballConeVolume_row (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (i : Fin (k+1)) (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0)
    (hv : 0 < ballConeVolume x i p) :
    ∃ t : Fin (k+1) → ℝ, (∀ j, i ≠ j → 0 < t j) ∧
      ‖p + ∑ j, t j • (x j - x i)‖ ≤ 1 ∧
      ballConeVolume x i p ≤ |(ballAugment x).det| * ((k : ℝ)^k / k.factorial) *
        ∏ j ∈ univ.erase i, t j := by
  rw [domain_volume] at hv
  have hpos := pos_of_mul_pos_right hv (abs_nonneg _)
  have hn (u) (hu : u ∈ domain x i p) := ((mem_domain x i p u).mp hu).1
  obtain ⟨t, ht, ht', hs⟩ := coeff_max_support (domain_compact x i p hx)
    (domain_convex x i p) hn hpos
  let v : Fin (k+1) → ℝ := i.insertNth 1 t
  have hv' (j : Fin k) : v (i.succAbove j) = t j := by simp [v]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj.symm
    rw [hv']; exact ht' l
  · rw [liftEdges_row]
    simp_rw [hv']
    exact ((mem_domain x i p t).mp ht).2
  · have hp : ∏ j ∈ univ.erase i, v j = ∏ j, t j := by
      have he := Fin.prod_univ_succAbove v i
      rw [← mul_prod_erase univ v (mem_univ i)] at he
      simpa [v] using he
    rw [domain_volume, hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (coeff_volume_bound hk hn ht' hs) (abs_nonneg _)

/-- The unit-ball product bound for actual translated cones of a nondegenerate
simplex, including the case of zero intersections. -/
theorem ballConeVolume_prod_le (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0) :
    ∏ i, ballConeVolume x i p ≤ (√((k : ℝ) + 1) / k.factorial *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2)) ^ (k+1) := by
  have hn (i) : 0 ≤ ballConeVolume x i p := measureReal_nonneg
  by_cases h : ∀ i, 0 < ballConeVolume x i p
  · choose t ht hz hr using fun i => ballConeVolume_row hk x i p hx (h i)
    exact ball_volume_prod_le hk x p (Matrix.of t) _ ht hz hn hr
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (le_antisymm hi (hn i))]
    positivity

theorem ballConeVolume_geom_mean_le (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p / ballKappa k) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤
      √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
        ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) :=
  ball_volume_geom_mean_le hk _ (fun _ => measureReal_nonneg) (ballConeVolume_prod_le hk x p hx)

/-- A common lower bound on the normalized cone volumes satisfies the same
sharp upper estimate. The lower bound need not be positive. -/
theorem le_of_ballConeVolume (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0) {c : ℝ}
    (h : ∀ i, c ≤ ballConeVolume x i p / ballKappa k) :
    c ≤ √((k : ℝ) + 1) / ((k.factorial : ℝ) * ballKappa k) *
      ((k : ℝ) / (k + 1)) ^ ((k : ℝ) / 2) := by
  have hb := ballKappa_pos hk
  rcases le_total c 0 with hc | hc
  · exact hc.trans (by positivity)
  have hp := prod_le_prod₀ (s := univ) (fun _ _ => hc) (fun i _ => h i)
  rw [prod_const, card_univ, Fintype.card_fin] at hp
  have hr := rpow_le_rpow (pow_nonneg hc _) hp (by positivity : 0 ≤ (↑(k+1 : ℕ) : ℝ)⁻¹)
  rw [pow_rpow_inv_natCast hc (Nat.succ_ne_zero k)] at hr
  exact hr.trans (ballConeVolume_geom_mean_le hk x p hx)

end PachSelection

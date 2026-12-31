module

public import CapAxis
public import CapBand

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Real Metric OrthantWitness

def omitted (k : ℕ) := (ball (0 : PachPoint (k+1)) 1) \ (source k ∪ opposite k)

lemma omitted_volume (k : ℕ) : volume.real (omitted k) + 2 * volume.real (source k) = ballKappa (k+1) := by
  have a := measureReal_sdiff_add_inter (μ:=volume) (s:=(ball (0 : PachPoint (k+1)) 1))
    ((source_measurable k).union (opposite_measurable k)) measure_ball_lt_top.ne
  rwa [Set.inter_eq_right.mpr (covered k),two_caps,ball_volume] at a

lemma omitted_upper (k : ℕ) : volume.real (omitted k) ≤ 4/√((k:ℝ)+1)*ballKappa (k+1) := by
  have h : omitted k ⊆ belt k := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa only [dist_zero_right] using (mem_ball.mp hx.1).le
    exact ⟨hx',(missing hx.1 hx.2).trans (div_le_div_of_nonneg_right hx' (by positivity))⟩
  have hf : volume (belt k) ≠ ⊤ := measure_ne_top_of_subset
    (show belt k ⊆ closedBall (0:(PachPoint (k+1))) 1 from fun _ hx => by rw [mem_closedBall,dist_zero_right]; exact hx.1)
    measure_closedBall_lt_top.ne
  refine ((measureReal_mono h hf).trans (belt_upper k)).trans
    ((mul_le_mul_of_nonneg_left (cylinder_aspect k) (by positivity)).trans_eq ?_)
  have hp : 0 < (k:ℝ)+1 := by positivity
  have he : 2/((k:ℝ)+1)*(2*√((k:ℝ)+1)) = 4/√((k:ℝ)+1) := by
    field_simp
    nlinarith only [sq_sqrt hp.le]
  rw [← mul_assoc,he]

/-- Quantitative `1/2 - O(1/√d)` for the exact one-sided cap. -/
theorem proportion (k : ℕ) : 0 ≤ 1/2 - sphericalMass (cut k) ∧
    1/2 - sphericalMass (cut k) ≤ 2 / √((k:ℝ)+1) := by
  have eq := omitted_volume k
  rw [source_sector,sector_mass (Nat.succ_pos k) (cut_measurable k)] at eq
  have hp := ballKappa_pos (Nat.succ_pos k)
  constructor
  · apply nonneg_of_mul_nonneg_left _ hp
    linarith only [eq,show 0 ≤ volume.real (omitted k) from measureReal_nonneg]
  · apply le_of_mul_le_mul_right _ hp
    have ub := omitted_upper k
    rw [show 4/√((k:ℝ)+1) = 2 * (2/√((k:ℝ)+1)) by ring] at ub
    linarith only [eq,ub]

lemma omitted_axis (k : ℕ) : mass (omitted k) 0 ≤ volume.real (omitted k) / ((k:ℝ)+1) := by
  have hm : MeasurableSet (omitted k) := measurableSet_ball.diff
    ((source_measurable k).union (opposite_measurable k))
  have hf : volume (omitted k) ≠ ⊤ := measure_ne_top_of_subset
    (show omitted k ⊆ (ball (0 : PachPoint (k+1)) 1) from fun _ hx => hx.1) measure_ball_lt_top.ne
  rw [← mul_one_div,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (ray_sq hf 0) (integrableOn_const hf) hm
  intro x hx
  have hs : |ray x 0| ≤ 1/((k:ℝ)+1) := by
    by_cases he : x = 0
    · simp [he,ray]; positivity
    have hp := norm_pos_iff.mpr he
    change |‖x‖⁻¹*x 0| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one_div]
    exact missing hx.1 hx.2
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by simp))

theorem conditioned_axis (k : ℕ) : volume.real (source k) ≤ ((k:ℝ)+1)*mass (source k) 0 := by
  have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (Homeomorph.neg (PachPoint (k+1))).measurableEmbedding (fun x => ray x 0 ^ 2) (source k)
  have he : (fun x : (PachPoint (k+1)) => ray (-x) 0 ^ 2) = fun x => ray x 0 ^ 2 := by funext x; simp [ray]
  rw [he] at h
  have hz : volume (opposite k) ≠ ⊤ := (opposite_volume k).trans_ne (source_finite k)
  have eq : mass (omitted k) 0 = mass (ball (0 : PachPoint (k+1)) 1) 0 - 2*mass (source k) 0 := by
    unfold omitted mass
    rw [setIntegral_sdiff ((source_measurable k).union (opposite_measurable k))
      (ray_sq measure_ball_lt_top.ne 0) (covered k),setIntegral_union (separate k)
        (opposite_measurable k) (ray_sq (source_finite k) 0) (ray_sq hz 0),two_mul]
    exact congrArg (fun t => mass (ball (0 : PachPoint (k+1)) 1) 0 - (mass (source k) 0 + t)) h
  have ha := omitted_axis k
  rw [eq,le_div_iff₀ (by positivity)] at ha
  linarith only [ha,omitted_volume k,ball_mass (0 : Fin (k+1))]

end PachSelection.LiftBound.Cap

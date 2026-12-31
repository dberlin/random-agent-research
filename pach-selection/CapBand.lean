module

public import CapDensity

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Real Metric OrthantWitness
variable {k : ℕ}
local notation "F" => PachPoint (k+1)
local notation "B" => ball (0:F) 1

lemma cylinder_aspect (k : ℕ) : ballKappa k ≤ 2 * √((k:ℝ)+1) * ballKappa (k+1) := by
  let d := (k:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have h1 : 1 ≤ d := by unfold d; simp
  let r := 1 / (2 * √d)
  have hr : 0 < r := by unfold r; positivity
  have hsq : r^2 = 1/(4*d) := by unfold r; rw [div_pow,mul_pow,sq_sqrt hd.le]; norm_num
  have hs : 0 ≤ 1-r^2 := sub_nonneg.mpr (by rw [hsq,div_le_one (by positivity)]; linarith)
  have hl : 1/2 ≤ (1-r^2)^k := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [hs]) k)
    rw [hsq]
    field_simp
    unfold d
    linarith
  have hb := ballKappa_prod_le k 1 hs hr.le zero_le_one (by nlinarith [mul_nonneg hs (sq_nonneg r)])
  have he : ballKappa 1 = 2 := by
    rw [ballKappa_eq (by decide : 0 < 1),pow_one,Nat.cast_one,
      Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
    field_simp
  rw [he,pow_one,one_pow,mul_one] at hb
  have hnn : 0 ≤ ballKappa k := measureReal_nonneg
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hnn)
    (show 0 ≤ 2*r by positivity)).trans hb
  change ballKappa k ≤ 2*√d*_
  rw [mul_comm (2*√d),← div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  unfold r
  ring

def opposite (k : ℕ) := (fun x : PachPoint (k+1) => -x) ⁻¹' source k

lemma opposite_measurable (k : ℕ) : MeasurableSet (opposite k) := measurable_neg (source_measurable k)

lemma separate (k : ℕ) : Disjoint (source k) (opposite k) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have ha : 0 < -x 0 := axis (show -x ∈ source k from hy)
  exact (not_lt_of_ge (neg_nonpos.mpr (axis hx).le)) ha

lemma opposite_volume (k : ℕ) : volume (opposite k) = volume (source k) :=
  (Measure.measurePreserving_neg volume).measure_preimage (source_measurable k).nullMeasurableSet

lemma covered (k : ℕ) : source k ∪ opposite k ⊆ ball (0 : PachPoint (k+1)) 1 := by
  rintro x (hx|hx)
  · exact source_ball k hx
  · simpa only [mem_ball,dist_zero_right,norm_neg] using source_ball k (show -x ∈ source k from hx)

lemma two_caps (k : ℕ) : volume.real (source k ∪ opposite k) = 2*volume.real (source k) := by
  simp only [Measure.real,measure_union (separate k) (opposite_measurable k),opposite_volume,
    ENNReal.toReal_add (source_finite k) (source_finite k),two_mul]

lemma missing {x : F} (hx : x ∈ B) (h : x ∉ source k ∪ opposite k) :
    |x 0| ≤ ‖x‖/((k:ℝ)+1) := by
  by_cases he : x = 0
  · simp [he]
  rw [mem_ball,dist_zero_right] at hx
  have hp := norm_pos_iff.mpr he
  rw [abs_le]
  constructor
  · by_contra! ha
    have ht : -x ∈ source k := by
      simp only [source,Set.mem_ofPred_eq,norm_neg,PiLp.neg_apply]
      exact ⟨hp,hx,by linarith⟩
    exact h (Or.inr ht)
  · by_contra! ha
    exact h (Or.inl ⟨hp,hx,ha.le⟩)

end PachSelection.LiftBound.Cap

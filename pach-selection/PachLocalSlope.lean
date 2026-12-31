module

public import PachLocalRegular
public import PachRegularDeficit

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Orthant Filter Topology Finset Real
variable {n : ℕ}
local notation "ι" => Fin (n+2)

lemma slope_sum (F : FacetWeights n) (I : Finset ι) (A : ArrayOn ι) :
    edgeSum I F.covariance (regular n) A / F.distance =
    ∑ i ∈ I, ∑ j ∈ I, F.direction i j * factor I A i j := by
  simp only [edgeSum,sum_div,F.gap_eq,direction]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Directional derivative along arbitrary approaching positive-definite
arrays. The sign is the paper's `x=-G` sign, so a positive sum gives a
positive deficit. The limit direction need not arise from a linear path. -/
theorem local_slope (hP : Plackett ι) {I : Finset ι} (hc : I.card < n+2) (hq : 2 ≤ I.card)
    {G : ℕ → FacetWeights n} (hp : ∀ k, Positive I (G k).covariance)
    (ht : Tendsto (fun k => (G k).distance) atTop (𝓝 0)) {A : ArrayOn ι}
    (ha : Tendsto (fun k => (G k).direction) atTop (𝓝 A)) (hd : ∀ i, A i i = 0) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun k => (regularAngle I - (G k).angle I)/(G k).distance)
      atTop (𝓝 (b*incidence A I)) := by
  have hr := regular_positive hc
  choose t hm he using fun k => plackett_mvt hP (hp k) hr (by simp [covariance,regular])
  let C (k : ℕ) := segment (G k).covariance (regular n) (t k)
  have hp' (k : ℕ) : Positive I (C k) := positive_segment (hp k) hr (hm k)
  have hC : Tendsto C atTop (𝓝 (regular n)) := segment_regular_limit ht hm
  obtain ⟨b,hb,hf⟩ := regular_factor hc hq
  have h₁ (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      Tendsto (fun k => (G k).direction i j * factor I (C k) i j) atTop (𝓝 (b*A i j)) := by
    have h := (entry_tendsto ha i j).mul (tendsto_factor hr hp' hC hi hj)
    have hm' : A i j * factor I (regular n) i j = b*A i j := by
      by_cases hij : i = j
      · subst j; rw [hd,zero_mul,mul_zero]
      · rw [hf i hi j hj hij,mul_comm]
    rwa [hm'] at h
  have h₂ : Tendsto (fun k => ∑ i ∈ I, ∑ j ∈ I, (G k).direction i j * factor I (C k) i j)
      atTop (𝓝 (∑ i ∈ I, ∑ j ∈ I, b*A i j)) :=
    tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => h₁ i hi j hj
  simp only [← mul_sum] at h₂
  refine ⟨b/(π*2^I.card),by positivity,?_⟩
  rw [div_mul_eq_mul_div,incidence]
  apply (h₂.div_const (π*2^I.card)).congr'
  filter_upwards with k
  rw [← slope_sum,show C k = segment (G k).covariance (regular n) (t k) from rfl,← he k,
    ratio,ratio,regularAngle,angle]
  rw [← mul_sub,← mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]

end PachSelection.FacetWeights

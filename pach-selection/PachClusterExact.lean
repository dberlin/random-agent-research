module

public import PachClusterBound

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open Finset Filter Topology

private lemma perturb_path (m : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (start : f 0 = 1/2)
    {p q : ℝ} (hp : p < 1/2) (hq : q < p^m*(1/4+p/2)^2) :
    ∃ d : ℝ, 0 < d ∧ p < f d ∧ q < p^m*((f d+p)/2)^2 := by
  have hg : Continuous (fun d => p^m*((f d+p)/2)^2) := by fun_prop
  have h₀ : p < f 0 := hp.trans_eq start.symm
  have h₁ : q < p^m*((f 0+p)/2)^2 := by
    rwa [start,show ((1:ℝ)/2+p)/2 = 1/4+p/2 by ring]
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ p < f d ∧ q < p^m*((f d+p)/2)^2 := by
    filter_upwards [self_mem_nhdsWithin,
      hf.continuousWithinAt (s := Set.Ioi 0) (x := 0) (Ioi_mem_nhds h₀),
      hg.continuousWithinAt (s := Set.Ioi 0) (x := 0) (Ioi_mem_nhds h₁)] with d hd h₀' h₁'
    exact ⟨hd,h₀',h₁'⟩
  exact he.exists

private lemma sections {f : ℝ × ℝ → ℝ} (hf : Continuous f) (d : ℝ) :
    Continuous (fun x : ℝ => f (x,0)) ∧ Continuous (fun x : ℝ => f (d,x)) := by
  have h : Continuous (fun x : ℝ => (x,(0:ℝ))) := continuous_id.prodMk continuous_const
  have k : Continuous (fun x : ℝ => (d,x)) := continuous_const.prodMk continuous_id
  exact ⟨hf.comp h,hf.comp k⟩

lemma perturb (m : ℕ) {p q : ℝ} (hp : p < 1/2) (hq : q < p^m*(1/4+p/2)^2) :
    ∃ d : ℝ, 0 < d ∧ p < chance univ (rows m d 0) ∧
      q < p^m*((chance univ (rows m d 0)+p)/2)^2 := by
  exact perturb_path m _ (sections (continuous_volume m) 0).1 (initial m) hp hq

private lemma interior_value {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ}
    (hp : 0 < p) (lo : p < f 0) (hi : f 1 = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ f t = p := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show p ∈ Set.Icc (f 1) (f 0) from ⟨hi.trans_le hp.le,lo.le⟩)
  refine ⟨t,ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_,he⟩
  · intro h
    subst t
    exact lo.ne he.symm
  · intro h
    subst t
    exact hp.ne (hi.symm.trans he)

/-- Exact volume is achieved before normalizing, at a strictly interior
angle and a strictly positive perturbation. Each middle deletion contains
the whole event, and the two extreme deletions obey the union estimate. -/
theorem exact_volume (m : ℕ) {p q : ℝ} (hp : 0 < p) (hp' : p < 1/2)
    (hq : q < p^m*(1/4+p/2)^2) :
    ∃ d t : ℝ, 0 < d ∧ 0 < t ∧ t < 1 ∧ LinearIndependent ℝ (rows m d t) ∧
      chance univ (rows m d t) = p ∧ q < ∏ i, deletion (rows m d t) i := by
  obtain ⟨d,hd,h₀,h₁⟩ := perturb m hp' hq
  have hc : Continuous (fun t => chance univ (rows m d t)) := (sections (continuous_volume m) d).2
  obtain ⟨t,ht₀,ht₁,he⟩ := interior_value hc hp h₀ (opposed m d)
  refine ⟨d,t,hd,ht₀,ht₁,independent m hd ht₀ ht₁,he,?_⟩
  have h := product_bound m d ht₁
  rw [he] at h
  exact h₁.trans_le h

end PachSelection.Spherical.Cluster

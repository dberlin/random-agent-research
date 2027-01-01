module

public import FaceRoundProjection

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset Set Filter Topology
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {m : ℕ} {X : ι → ι → ℝ}

def quadratic (X : ι → ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : ι → ℝ) :=
  c+L v+bilinear X v v

lemma feasible_compact (ι : Type) [Fintype ι] (m : ℕ) : IsCompact {p : ι → ℝ | Feasible m p} := by
  have he : {p : ι → ℝ | Feasible m p} = Set.Icc (fun _ => 0) (fun _ => 1) ∩
      {p : ι → ℝ | (∑ i, p i) = (m:ℝ)} := by
    ext p; simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_ofPred_eq,Feasible,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma quadratic_max (hp : Feasible m p) (X : ι → ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) :
    ∃ y, Feasible m y ∧ ∀ z, Feasible m z → quadratic X L c z ≤ quadratic X L c y := by
  have hl := L.continuous_of_finiteDimensional
  have hf : Continuous (quadratic X L c) := by unfold quadratic bilinear; fun_prop
  exact (feasible_compact ι m).exists_isMaxOn ⟨p,hp⟩ hf.continuousOn

lemma Feasible.eventually (hp : Feasible m p) {v : ι → ℝ} (hs : ∀ i ∉ fractional p, v i = 0)
    (hm : ∑ i, v i = 0) : ∀ᶠ t : ℝ in 𝓝 0, Feasible m (p+t • v) := by
  have he (i : ι) : ∀ᶠ t : ℝ in 𝓝 0, p i+t*v i ∈ Icc (0:ℝ) 1 := by
    by_cases hi : i ∈ fractional p
    · have hc : Continuous (fun t => p i+t*v i) := by fun_prop
      have h₀ : p i+0*v i ∈ Ioo (0:ℝ) 1 := by simpa using (show p i ∈ Ioo (0:ℝ) 1 from mem_fractional.mp hi)
      exact (hc.continuousAt.eventually (isOpen_Ioo.eventually_mem h₀)).mono (fun _ ht => Ioo_subset_Icc_self ht)
    exact .of_forall fun t => by rw [hs i hi,mul_zero,add_zero]; exact hp.1 i
  filter_upwards [eventually_all.mpr he] with t ht
  exact ⟨ht,by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,hp.2,hm,mul_zero,add_zero]⟩

lemma second_difference (hs : ∀ i j, X i j = X j i) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (p v : ι → ℝ) (t : ℝ) :
    quadratic X L c (p+t • v)+quadratic X L c (p+(-t) • v) =
      2*quadratic X L c p+2*t^2*bilinear X v v := by
  have he (s : ℝ) : bilinear X (p+s • v) (p+s • v) =
      bilinear X p p + 2*s*bilinear X v p + s^2*bilinear X v v := by
    rw [bilinear_add,bilinear_symm hs p,bilinear_add,bilinear_scale,bilinear_scale,
      bilinear_symm hs v (p+s • v),bilinear_add,bilinear_scale,bilinear_symm hs p v]
    ring
  simp only [quadratic,he,map_add,map_smul,smul_eq_mul]; ring

theorem negative_at_max (hs : ∀ i j, X i j = X j i) {L : (ι → ℝ) →ₗ[ℝ] ℝ} {c : ℝ}
    (hp : Feasible m p) (h : ∀ z, Feasible m z → quadratic X L c z ≤ quadratic X L c p) :
    NegativeOn X (fractional p) := by
  intro v hv hm
  have he := hp.eventually hv hm
  have ht₀ : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 (-0)) from continuous_neg.continuousAt)
  have hh : ∀ᶠ t : ℝ in 𝓝 0, Feasible m (p+(-t) • v) := ht₀.eventually he
  obtain ⟨t,⟨ht,ht'⟩,hp'⟩ := ((he.and hh).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  have h₀ : 0 < t := hp'
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*t^2 by positivity)
  linarith only [h _ ht,h _ ht',second_difference hs L c p v t]

end PachSelection.GramLift.Rounding

module

public import TiltUpper
public import TiltProfile

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I]

def tests (w : I → ℝ) (D : ℝ) :=
  {g : Cube I → ℝ | (∀ x, |g x| ≤ 1) ∧ HasWeightedDeg w D g}

def capacity (w b : I → ℝ) (D : ℝ) := sSup (value b '' tests w D)

lemma compact_tests (w : I → ℝ) (D : ℝ) : IsCompact (tests w D) := by
  have e : tests w D = Set.Icc (fun _ : Cube I => (-1:ℝ)) (fun _ => 1) ∩
      {g | HasWeightedDeg w D g} := by
    ext g
    exact and_congr (by simp only [abs_le]; exact forall_and) Iff.rfl
  rw [e]
  apply isCompact_Icc.inter_right
  unfold HasWeightedDeg
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
  exact isClosed_eq (show Continuous (fun f : Cube I → ℝ => walshCoeff f s) by
    unfold walshCoeff unifAvg; fun_prop) continuous_const

lemma zero_test (w : I → ℝ) (D : ℝ) : (fun _ => 0) ∈ tests w D :=
  ⟨fun _ => by norm_num,fun _ _ => by simp [walshCoeff,unifAvg]⟩

theorem maximum (w b : I → ℝ) (D : ℝ) : IsGreatest (value b '' tests w D) (capacity w b D) := by
  have h : Continuous (value b) := by unfold value unifAvg; fun_prop
  obtain ⟨g,hg,top⟩ := (compact_tests w D).exists_isMaxOn ⟨_,zero_test w D⟩ h.continuousOn
  have best : IsGreatest (value b '' tests w D) (value b g) := by
    refine ⟨⟨g,hg,rfl⟩,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact top hf
  rw [capacity,best.csSup_eq]
  exact best

/-- The upper endpoint for the clipped gain, with the supremum in
    `C(D)` attained, including at negative degree cutoffs. -/
theorem upper_capacity {w b : I → ℝ} {t : ℝ} (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1)
    (ht : 0 ≤ t) (D : ℝ) : capacity w b D ≤ exp (t*D)*scale w b t := by
  have h (i) : 0 ≤ shift w b t i ∧ shift w b t i ≤ t*w i :=
    clip_bounds (sqrt_nonneg _) ((le_abs_self _).trans (hb i)) (mul_nonneg ht (hw i).le)
  obtain ⟨g,⟨bound,deg⟩,eq⟩ := (maximum w b D).1
  rw [← eq]
  exact (le_abs_self _).trans (upper hb ht (fun i => (h i).1) (fun i => (h i).2) bound deg)

end PartialComposition.ProductLaw.Tilt

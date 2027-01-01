module

public import FaceFGSlack
public import FaceFGReverse

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.NeedleSelection
open Set MeasureTheory Real
open _root_.PachSelection.Orthant.Localization (moment moment_cont loss loss_cont radius_pos weight_pos atom)

variable {L : Plane →L[ℝ] ℝ} {c u : ℝ} {x y : Plane} {w : Profile}

def cost (L : Plane →L[ℝ] ℝ) (c : ℝ) : Test := ⟨moment L c,moment_cont L c⟩
def objective (L : Plane →L[ℝ] ℝ) (c u : ℝ) : Test := ⟨loss L c u,loss_cont L c u⟩

lemma cost_nonneg_iff (z : Plane) : 0 ≤ cost L c z ↔ 0 ≤ L z+c := by
  change 0 ≤ Localization.weight z*((L z+c)/Localization.radius z) ↔ _
  rw [mul_nonneg_iff_of_pos_left (weight_pos z),le_div_iff₀ (radius_pos z),zero_mul]

lemma cost_nonpos_iff (z : Plane) : cost L c z ≤ 0 ↔ L z+c ≤ 0 := by
  change Localization.weight z*((L z+c)/Localization.radius z) ≤ 0 ↔ _
  rw [← neg_nonneg,← mul_neg,mul_nonneg_iff_of_pos_left (weight_pos z),← neg_div,
    le_div_iff₀ (radius_pos z),zero_mul,neg_nonneg]

lemma crossing_of_atom {g : Test} (ha : ∀ z, 0 ≤ cost L c z → g z ≤ 0) (hxy : L x ≤ L y)
    (hw : w ∈ normalized) (hf : 0 ≤ segmentLaw w x y (cost L c)) (hg : 0 < segmentLaw w x y g) :
    x ≠ y ∧ ∃ s ∈ Ioo (0:ℝ) 1,
      (∀ t ∈ Icc (0:ℝ) s, cost L c (path x y t) ≤ 0) ∧
      (∀ t ∈ Icc s (1:ℝ), 0 ≤ cost L c (path x y t)) := by
  obtain ⟨⟨r,hr,hr'⟩,⟨t,ht,ht'⟩⟩ := segment_opposite ha hw hf hg
  let F (s : ℝ) := L x+c+s*(L y-L x)
  have he (s : ℝ) : L (path x y s)+c = F s := by
    simp only [path,map_add,map_smul,smul_eq_mul,F]; ring
  have hm : Monotone F := fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy))
  have h₀ : F 0 < 0 := by
    apply (hm hr.1.le).trans_lt
    rw [← he,← not_le,← cost_nonneg_iff]; exact hr'.not_ge
  have h₁ : 0 < F 1 := by
    apply lt_of_lt_of_le _ (hm ht.2.le)
    rw [← he,← not_le,← cost_nonpos_iff]; exact ht'.not_ge
  have hne : x ≠ y := by
    intro h
    have h' : F 0 = F 1 := by unfold F; rw [h]; ring
    exact h₀.not_ge (h₁.le.trans_eq h'.symm)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show 0 ∈ Icc (F 0) (F 1) from ⟨h₀.le,h₁.le⟩)
  have hs₀ := hs.1.lt_of_ne (fun h => h₀.ne ((congrArg F h).trans hs'))
  have hs₁ := hs.2.lt_of_ne (fun h => h₁.ne (hs'.symm.trans (congrArg F h)))
  refine ⟨hne,s,⟨hs₀,hs₁⟩,?_,?_⟩
  · intro a ha; rw [cost_nonpos_iff,he]; exact (hm ha.2).trans_eq hs'
  intro a ha; rw [cost_nonneg_iff,he]; exact hs'.symm.trans_le (hm ha.1)

lemma crossing (hu : 0 ≤ u) (hxy : L x ≤ L y) (hw : w ∈ normalized)
    (hf : 0 ≤ segmentLaw w x y (cost L c)) (hg : 0 < segmentLaw w x y (objective L c u)) :
    x ≠ y ∧ ∃ s ∈ Ioo (0:ℝ) 1,
      (∀ t ∈ Icc (0:ℝ) s, cost L c (path x y t) ≤ 0) ∧
      (∀ t ∈ Icc s (1:ℝ), 0 ≤ cost L c (path x y t)) :=
  crossing_of_atom (g := objective L c u) (atom hu) hxy hw hf hg

end PachSelection.Orthant.NeedleSelection

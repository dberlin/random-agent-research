module

public import PachTetraRigidity

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Real Finset Orthant
variable {u : Frame} {s t : ℝ}

def common (_ : Index) (_ : Unit) := (1:ℝ)

lemma common_unit : IsUnitFrame common := by intro i; simp [gram,common,dotProduct]

lemma common_gram (i j : Index) : gram common i j = 1 := by simp [gram,common,dotProduct]

lemma zero_budget {v : Frame} (hv : v ∈ admissible 0) : chance univ v = 1/2 := by
  have he (i j : Index) : gram v i j = 1 := by
    by_cases hij : i = j
    · subst j; exact hv.1 i
    obtain ⟨k,l,p⟩ := complete_pair hij
    have h := hv.2 k
    rw [perimeter_reindex v p.swap] at h
    have hz : edge v i j = 0 := by
      refine le_antisymm ?_ (arccos_nonneg _)
      linarith only [h,show 0 ≤ edge v l i from arccos_nonneg _,
        show 0 ≤ edge v l j from arccos_nonneg _]
    have hh := congrArg cos hz
    rwa [edge,cos_arccos (gram_bounds hv.1 i j).1 (gram_bounds hv.1 i j).2,cos_zero] at hh
  have heq : gram v = gram (regular 1) := by
    funext i j
    rw [he,regular_gram (by norm_num : (1:ℝ) ∈ Set.Icc (-(1:ℝ)/3) 1),ite_self]
  exact (chance_congr univ heq).trans regularVolume_right

lemma edge_shrink (hu : IsUnitFrame u) (hs : s ∈ Set.Ioc (0:ℝ) 1) (i j : Index) :
    edge (mix u common s) i j ≤ edge u i j ∧
    (edge (mix u common s) i j = edge u i j → edge u i j = 0) := by
  obtain ⟨hl,hr⟩ := gram_bounds hu i j
  rw [edge,edge,mix_gram _ _ (Set.Ioc_subset_Icc_self hs),common_gram]
  rcases hr.eq_or_lt with he|he
  · simp [he,arccos_one]
  have hlt : gram u i j < (1-s)*gram u i j+s*1 := by
    linarith only [mul_pos hs.1 (sub_pos.mpr he)]
  have hle : (1-s)*gram u i j+s*1 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr he).le]
  have h := arccos_lt_arccos hl hlt hle
  exact ⟨h.le,fun e => (h.ne e).elim⟩

/-- Strict budget improvement for all four constraints at once. -/
theorem perimeter_shrink (hu : u ∈ admissible t) (ht : 0 < t) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (i : Index) : perimeter (mix u common s) i < 3*t := by
  have h := hu.2 i
  obtain ⟨h₁,e₁⟩ := edge_shrink hu.1 hs (i.succAbove 0) (i.succAbove 1)
  obtain ⟨h₂,e₂⟩ := edge_shrink hu.1 hs (i.succAbove 0) (i.succAbove 2)
  obtain ⟨h₃,e₃⟩ := edge_shrink hu.1 hs (i.succAbove 1) (i.succAbove 2)
  unfold perimeter at h ⊢
  by_contra! hs'
  have h₁' := e₁ (by linarith only [h,h₁,h₂,h₃,hs'])
  have h₂' := e₂ (by linarith only [h,h₁,h₂,h₃,hs'])
  have h₃' := e₃ (by linarith only [h,h₁,h₂,h₃,hs'])
  linarith only [h₁',h₂',h₃',h₁,h₂,h₃,hs',ht]

end PachSelection.Spherical.Tetra

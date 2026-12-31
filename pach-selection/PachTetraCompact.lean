module

public import PachTetraPerimeter

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Real Finset Filter Topology
variable {ι κ : Type} [Fintype κ]

lemma gram_continuous (i j : ι) : Continuous (fun u : ι → κ → ℝ => gram u i j) := by
  unfold gram dotProduct; fun_prop

lemma entry_bounds {u : ι → κ → ℝ} (hu : IsUnitFrame u) (i : ι) (j : κ) :
    -1 ≤ u i j ∧ u i j ≤ 1 := by
  have h : (u i j)^2 ≤ 1 := by
    rw [sq,← hu i]
    exact single_le_sum (f := fun k => u i k * u i k) (fun _ _ => mul_self_nonneg _) (mem_univ j)
  constructor <;> nlinarith [sq_nonneg (u i j+1),sq_nonneg (u i j-1)]

lemma gram_bounds {u : ι → κ → ℝ} (hu : IsUnitFrame u) (i j : ι) :
    -1 ≤ gram u i j ∧ gram u i j ≤ 1 := by
  have hn (v : κ → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _
  have h₁ := hn (u i + u j)
  have h₂ := hn (u i - u j)
  rw [add_dotProduct,dotProduct_add,dotProduct_add] at h₁
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at h₂
  have hi := hu i
  have hj := hu j
  have hs := gram_symmetric u i j
  unfold gram at hi hj hs ⊢
  constructor <;> linarith only [h₁,h₂,hi,hj,hs]

theorem compact_frames : IsCompact {u : ι → κ → ℝ | IsUnitFrame u} := by
  have hc : IsClosed {u : ι → κ → ℝ | IsUnitFrame u} := by
    simp only [IsUnitFrame,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (gram_continuous i i) continuous_const
  apply (isCompact_Icc (a := fun _ : ι => fun _ : κ => (-1:ℝ))
    (b := fun _ _ => 1)).of_isClosed_subset hc
  exact fun _ hu => ⟨fun i j => (entry_bounds hu i j).1,fun i j => (entry_bounds hu i j).2⟩

namespace Tetra
abbrev Frame := Index → Index → ℝ

def admissible (t : ℝ) := {u : Frame | IsUnitFrame u ∧ ∀ i, perimeter u i ≤ 3*t}

def Minimizes (t : ℝ) (u : Frame) := u ∈ admissible t ∧ ∀ v ∈ admissible t,
  chance univ u ≤ chance univ v

theorem compact_admissible (t : ℝ) : IsCompact (admissible t) := by
  have hc : IsClosed {u : Frame | ∀ i, perimeter u i ≤ 3*t} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (perimeter_continuous i) continuous_const
  exact compact_frames.inter_right hc

lemma minimizer (t : ℝ) (hne : (admissible t).Nonempty) : ∃ u, Minimizes t u := by
  obtain ⟨u,hu,h⟩ := (compact_admissible t).exists_isMinOn hne
    (show ContinuousOn (chance univ) (admissible t) from fun v hv =>
      (chance_continuous univ (IsUnitFrame.nonzero hv.1)).continuousWithinAt)
  exact ⟨u,hu,fun v hv => h hv⟩

/-- A minimizer may be tested against a family in any finite Euclidean
ambient dimension, including the strict-budget and rank-lifting mixtures. -/
lemma Minimizes.compare {t : ℝ} {u : Frame} (h : Minimizes t u)
    {v : Index → κ → ℝ} (hv : IsUnitFrame v) (hp : ∀ i, perimeter v i ≤ 3*t) :
    chance univ u ≤ chance univ v := by
  obtain ⟨w,hw⟩ := square_rows v
  rw [← chance_congr univ hw]
  exact h.2 w ⟨fun i => by rw [hw,hv],fun i => by simpa only [perimeter,edge,hw] using hp i⟩

end Tetra
end PachSelection.Spherical

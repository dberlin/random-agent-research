module

public import MarginSummands

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
variable {n : ℕ} {μ : Fin n → ℝ} {B : ℝ} {P : (Fin n → ℝ) → ℝ}

private lemma common_grid {ι : Type} [Fintype ι] [Nonempty ι] (F : ι → (Fin n → ℝ) → ℝ)
    (h : ∀ i, Cost μ B (F i)) : ∃ a : Fin n → ℕ, (∑ i, (a i:ℝ)*μ i) ≤ B ∧
      ∀ j, Cost μ (∑ i, (a i:ℝ)*μ i) (F j) := by
  choose a fits le using fun i => (h i).tight
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun j => ∑ i, (a j i:ℝ)*μ i) univ_nonempty
  exact ⟨a j,le j,fun i => (fits i).mono (top _ (mem_univ _))⟩

lemma Displayed.tight (h : Displayed μ B P) :
    ∃ a : Fin n → ℕ, Displayed μ (∑ i, (a i:ℝ)*μ i) P ∧ (∑ i, (a i:ℝ)*μ i) ≤ B := by
  obtain ⟨main,m,r,p,q,pm,pp,pq,hm,hp,hq,left,right⟩ := h
  let F : Option (Option (Fin r ⊕ Fin n × Fin r)) → (Fin n → ℝ) → ℝ
    | none => P
    | some none => fun t => m t ^ 2
    | some (some (.inl j)) => fun t => p j t ^ 2
    | some (some (.inr (i,j))) => fun t => (1-t i^2)*q i j t^2
  have c : ∀ j, Cost μ B (F j) := by
    intro j
    cases j with
    | none => exact main
    | some j =>
      cases j with
      | none => exact hm
      | some j =>
        cases j with
        | inl j => exact hp j
        | inr ij => exact hq ij.1 ij.2
  obtain ⟨a,le,all⟩ := common_grid F c
  exact ⟨a,⟨all none,m,r,p,q,pm,pp,pq,all (some none),fun j => all (some (some (.inl j))),
    fun i j => all (some (some (.inr (i,j)))),left,right⟩,le⟩

/-- Direct cost of each displayed term, without any half-budget convention. -/
def displayCosts (μ : Fin n → ℝ) (test : ((Fin n → ℝ) → ℝ) → Prop) :=
  {B | ∃ P, Displayed μ B P ∧ test P}

theorem display_min (hμ : ∀ i, 0 < μ i) {test : ((Fin n → ℝ) → ℝ) → Prop}
    (nonempty : (displayCosts μ test).Nonempty) : ∃ d, IsLeast (displayCosts μ test) d := by
  refine grid_min hμ _ nonempty ?_
  rintro b ⟨p,hp,h⟩
  obtain ⟨a,ha,le⟩ := hp.tight
  exact ⟨a,⟨p,ha,h⟩,le⟩

end PartialComposition.Weighted

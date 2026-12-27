module

public import RankRelabel
public import RankChartDiagonal

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Chart

variable {E I X F : Type*} [Field F] [Fintype X] [Fintype I] [Fintype E] [Nontrivial I]

/-- Re-index the specified row as `none`. The other endpoint remains
among its neighbors, including in the lifted graph's isolated-selector step. -/
theorem undo [Infinite F] {l r : E → I} (e : E) (ne : l e ≠ r e)
    {T : (I → X) → F} {p : ℕ}
    (h : Completes (reduced l e) (reduced r e) (selector (l e) (r e) T) p) :
    Completes l r T (price (Fintype.card I - 1) (Fintype.card E) * p) := by
  let k := Fintype.card I - 1
  have big := Fintype.one_lt_card (α := I)
  let j : Fin k := ⟨0,by unfold k; omega⟩
  let : Nontrivial (Axis k) := ⟨none,some j,by simp⟩
  have card : Fintype.card I = Fintype.card (Axis k) := by
    simp only [Axis,Fintype.card_option,Fintype.card_fin,k]; omega
  obtain ⟨f,hi,_⟩ := label_pair card ne (show (none : Axis k) ≠ some j by simp)
  obtain ⟨D,hd,eq⟩ := h
  let V := fun y => D (y ∘ f.optionCongr)
  have insert (x : Axis k → X) (a : X) :
      V (insertSelector x a) = D (insertSelector (x ∘ f) a) := by
    apply congrArg D
    funext i; cases i <;> rfl
  have zero (A : Axis k → Set X) (ha : Admissible (f ∘ l) (f ∘ r) A)
      (x : Axis k → X) (hx : Accepts A x) (a : X) (ha' : a ∈ A none) (hne : a ≠ x none) :
      V (insertSelector x a) = 0 := by
    have hadm : Admissible l r (A ∘ f) := ha
    have acc : Accepts (A ∘ f) (x ∘ f) := fun i => hx (f i)
    have mem : a ∈ (A ∘ f) (l e) := by simpa only [Function.comp_apply,hi] using ha'
    rw [insert,selector_box eq hadm acc mem]
    simp [hi,hne]
  obtain ⟨U,hu,agree⟩ := Chart.diagonal (hd.relabel f.optionCongr) zero
  apply Completes.unlabel f
  refine ⟨U,hu,fun x hx => ?_⟩
  have valid : Valid l r (x ∘ f) := hx
  rw [agree x hx]
  change V (insertSelector x (x none)) = T (x ∘ f)
  rw [insert,← selector_diagonal eq valid,Function.comp_apply,hi]

end PartitionRank
end

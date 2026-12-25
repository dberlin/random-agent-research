module

public import SlackProtectDelete
public import SlackProtectLift

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical
variable {I J F : Type} [Field F] {X : I → Type} [Fintype I] [Nonempty I] [Fintype J]
    [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F) {q e m C : ℕ}

/-- The sections and the physical box are those on which transport was proved.
No hypothesis of feasibility or of nearness is transferred between fields. -/
theorem Good.preserves {D : Box F X} (h : Good T q e D) : Preserves T q e D := by
  intro E _ g c R hr
  let U := fun x => ∑ j, c j * g (T j x)
  have same : Same q e U ((D.toField g).project U) (D.toField g).letters := by
    unfold U
    rw [Box.project_mixture]
    exact h E g c
  have ranks := same.ranks hr
  refine ⟨(congrArg (min q) (decode_rank (D.toField g) U hr)).trans ranks,?_⟩
  intro l hl near p ok
  refine ⟨fun f t => ⟨same.1 R hr l hl near p ok _ le_rfl f t,
    same.2 R hr l hl ?_ p ok _ le_rfl f t⟩,?_⟩
  · change l ≤ rank hr U + e at near
    omega
  · intro a dep eq
    exact lift_list (D.toField g) U same hr hl near ok dep eq

/-- The one-box construction with two arbitrary predecessors, not required to
satisfy any size, transport, or mutual compatibility hypotheses. -/
theorem protected_box (hn : 3 ≤ Fintype.card I - 1) (A B : Box F X)
    (profiles : ∀ (U : J → (∀ i, X i) → F) (s : I), ProfileBound U s q e m) :
    ∃ D : Box F X, Preserves T q e D ∧ A.Inside D ∧ B.Inside D ∧
      D.side ≤ m + 2*(A.side+B.side) := by
  obtain ⟨D,h,ha,hb,sz⟩ := good_box T hn A B profiles
  exact ⟨D,h.preserves T,ha,hb,sz⟩

/-- Quantitative one-axis estimate needed on the rounded grid. The probe need
only treat nonempty input alphabets; otherwise there are no nonzero profiles. -/
theorem protected_of_profiles (hn : 3 ≤ Fintype.card I - 1)
    (profiles : ∀ [∀ i, Nonempty (X i)] (i j : ℕ), j ≤ i →
      ∀ (U : J → (∀ i, X i) → F) (s : I), ProfileBound U s (16^i) (16^j-1)
        (weight (Fintype.card I - 1) (Fintype.card J) C i j)) :
    Protected (Preserves T) (Fintype.card I - 1) (Fintype.card J) C := by
  intro i j hj A B
  have bound (U : J → (∀ i, X i) → F) (s : I) : ProfileBound U s (16^i) (16^j-1)
      (weight (Fintype.card I - 1) (Fintype.card J) C i j) := by
    cases isEmpty_or_nonempty (∀ i, X i) with
    | inr ne =>
      let : ∀ i, Nonempty (X i) := fun i => ⟨(Classical.choice ne) i⟩
      exact profiles i j hj U s
    | inl empty =>
      refine ⟨⊤,?_,?_⟩
      · have dim := (⊤ : Submodule F (X s → F)).finrank_quotient_add_finrank
        rw [finrank_top] at dim
        omega
      intro a _ E _ g c l hl G _ H _ out
      exact (out (Subsingleton.elim (0 : (∀ i, X i) → E) H ▸ G.space.zero_mem)).elim
  obtain ⟨D,h,ha,hb,sz⟩ := protected_box T hn A B bound
  exact ⟨D,h,ha,hb,_,(weight_sq _ _ _ _ _).le,sz⟩

#check Good.preserves
#print axioms Good.preserves
#check protected_box
#print axioms protected_box
#check protected_of_profiles
#print axioms protected_of_profiles
end SliceCore.Block.Rectangular.Slack

module

public import PrismRecover
public import PrismCover
public import PrismDegree
public import PrismConnect

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical OrderReversal

variable {V W I : Type} {E : Finset (Finset V)} {a n r : ℕ}

/-- Relabelling transports paths in the actual edge set. -/
theorem connected_relabel (σ : V ≃ W) (h : Connected E) : Connected (relabel σ E) := by
  have lift (x y : V) (p : Reach E x y) : Reach (relabel σ E) (σ x) (σ y) := by
    induction p with
    | refl => exact .refl
    | tail _ he ih =>
      refine ih.tail ?_
      exact mem_image.mpr ⟨_, he, by simp⟩
  intro x y
  simpa using lift _ _ (h (σ.symm x) (σ.symm y))

section
variable [DecidableEq V] (mark : Fin a ↪ V) (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3)

theorem incident (v : V) (h : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    ∃ e ∈ E, v ∈ e := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < #{e ∈ E | v ∈ e} by rw [h]; decide)
  exact ⟨e,mem_filter.mp he⟩

/-- Use the cyclic order on the marks. No consistency between the choices of
incident edges is required, even if both ends pick the same edge. -/
def arrange (mark : Fin a ↪ V) (h : ∀ v, #{e ∈ E | v ∈ e} = 3) : Marks V (Fin a) where
  mark := mark
  pick i := (incident (mark i) h).choose
  next := finRotate a

theorem arrange_valid (h : ∀ v, #{e ∈ E | v ∈ e} = 3) : Valid (arrange mark h) E :=
  fun i => (incident (mark i) h).choose_spec

include cubic in
theorem arranged_structure (σ : Vertex V (Fin a) ≃ Fin n) (simple : Graph E)
    (hit : ∀ v, ∃ i, Reach E v (mark i)) :
    let F := relabel σ (graph (arrange mark cubic) E)
    Graph F ∧ Connected F ∧ (∀ v, #{f ∈ F | v ∈ f} = 3) ∧ F.card = E.card + 12*a := by
  refine ⟨relabel_simple _ (graph_simple _ simple), connected_relabel _
    (graph_connected _ _ (cycles_finRotate a) hit), ?_, ?_⟩
  · intro v
    rw [relabel_degree]
    exact graph_degree (arrange_valid mark cubic) cubic _
  · rw [relabel_card, graph_card (arrange_valid mark cubic) cubic, Fintype.card_fin]
end

variable [Fintype I] (m : Marks V I)

theorem cover_price (price : ∀ k, (∃ C, Cover E C ∧ C.card ≤ k) ↔ r ≤ k) (k : ℕ) :
    (∃ C, Cover (graph m E) C ∧ C.card ≤ k) ↔ r + 5 * Fintype.card I ≤ k := by
  rw [cover_iff]
  constructor
  · rintro ⟨C,hc,le⟩
    have := (price C.card).mp ⟨C,hc,le_rfl⟩
    omega
  · intro le
    obtain ⟨C,hc,h⟩ := (price r).mpr le_rfl
    exact ⟨C,hc,by omega⟩

theorem joint (hn : 2 ≤ n) (σ : Vertex V I ≃ Fin n) (simple : Graph E)
    (price : ∀ k, (∃ C, Cover E C ∧ C.card ≤ k) ↔ r ≤ k) (s : ℕ) :
    Fits (targets (code n) (aux n) (relabel σ (graph m E))) s ↔
      base (relabel σ (graph m E)) + r + 5 * Fintype.card I ≤ s := by
  unfold base
  rw [relabel_joint hn σ (graph_simple m simple) (cover_price m price), relabel_card,
    Nat.add_assoc ((aux n).card + (graph m E).card)]

/-- The inherited test at every budget, with no assumption that the original
cover instance is positive or that the budget exceeds half the order. -/
theorem budget (hn : 2 ≤ n) (σ : Vertex V I ≃ Fin n) (simple : Graph E) (k : ℕ) :
    let F := relabel σ (graph m E)
    let T := targets (code n) (aux n) F
    Fits T (T.card + 5 * Fintype.card I + k) ↔ ∃ C, Cover E C ∧ C.card ≤ k := by
  dsimp only
  rw [joint m hn σ simple (coverPrice_spec simple),
    count_targets (code_separates n) (relabel_simple σ (graph_simple m simple)),
    coverPrice_spec simple]
  unfold base
  omega

#check arranged_structure
#check joint
#check budget
#print axioms arranged_structure
#print axioms joint
#print axioms budget
end Multi.Prism

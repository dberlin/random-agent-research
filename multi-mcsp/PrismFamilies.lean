module

public import PrismPrice
public import CubicReversal

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical OrderReversal

variable {t : ℕ}

/-- One entire left class and half of the next. All marks are fixed before the
nine permutations are chosen. -/
def shoreMarks (t : ℕ) : Fin (3*t) ↪ ShoreVertex (2*t) :=
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin (2*t) ⊕ Fin t) = 3*t by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
  let f : Fin (2*t) ⊕ Fin t → ShoreVertex (2*t) := Sum.elim
    (fun x => (false,0,x)) (fun x => (false,1,⟨x.val,by omega⟩))
  have inj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f, Fin.ext_iff] at h ⊢ <;> assumption
  ⟨f ∘ e.symm, inj.comp e.symm.injective⟩

def cliqueMarks (a : ℕ) : Fin a ↪ Fin 4 × Fin a :=
  ⟨fun i => (0,i), fun _ _ h => congrArg Prod.snd h⟩

theorem shore_hit (g : Graphs (2*t)) (v : ShoreVertex (2*t)) :
    ∃ i, Reach (shore g) v (shoreMarks t i) := by
  obtain ⟨x,hx⟩ := shore_reach g 0 v
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin (2*t) ⊕ Fin t) = 3*t by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
  refine ⟨e (.inl x), ?_⟩
  have eq : shoreMarks t (e (.inl x)) = (false,0,x) := by
    simp [shoreMarks,e]
  rw [eq]
  exact reach_of_path hx

theorem clique_hit (a : ℕ) (v : Fin 4 × Fin a) :
    ∃ i, Reach (cliqueGraph a) v (cliqueMarks a i) :=
  ⟨v.2,reach_of_eq_or_edge (cliqueGraph_mark v)⟩

abbrev YesNumbering (t : ℕ) := Vertex (ShoreVertex (2*t)) (Fin (3*t)) ≃ Fin (36*t)
abbrev NoNumbering (t : ℕ) := Vertex (Fin 4 × Fin (3*t)) (Fin (3*t)) ≃ Fin (36*t)

theorem numberings (t : ℕ) : Nonempty (YesNumbering t) ∧ Nonempty (NoNumbering t) := by
  constructor
  · refine ⟨Fintype.equivFinOfCardEq ?_⟩
    rw [Fintype.card_sum, shore_vertices, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  · refine ⟨Fintype.equivFinOfCardEq ?_⟩
    simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

variable (σ : YesNumbering t) (ρ : NoNumbering t)

def yes (g : Graphs (2*t)) :=
  relabel σ (graph (arrange (shoreMarks t) (shore_degree g)) (shore g))

def no := relabel ρ (graph (arrange (cliqueMarks (3*t)) (cliqueGraph_degree (a := 3*t)))
  (cliqueGraph (3*t)))

theorem yes_distinct : Function.Injective (yes σ) := by
  intro g h eq
  apply shore_injective
  exact recover_eq (arrange (shoreMarks t) (shore_degree g))
    (m' := arrange (shoreMarks t) (shore_degree h)) rfl (relabel_injective σ eq)

theorem yes_structure (g : Graphs (2*t)) :
    Graph (yes σ g) ∧ Connected (yes σ g) ∧ (∀ v, #{f ∈ yes σ g | v ∈ f} = 3) ∧
    (yes σ g).card = 54*t := by
  obtain ⟨s,c,d,e⟩ := arranged_structure _ (shore_degree g) σ (shore_graph g) (shore_hit g)
  refine ⟨s,c,d,e.trans ?_⟩
  rw [shore_card]; omega

theorem no_structure :
    Graph (no ρ) ∧ Connected (no ρ) ∧ (∀ v, #{f ∈ no ρ | v ∈ f} = 3) ∧
    (no ρ).card = 54*t := by
  obtain ⟨s,c,d,e⟩ := arranged_structure _ cliqueGraph_degree ρ (cliqueGraph_graph _) (clique_hit _)
  refine ⟨s,c,d,e.trans ?_⟩
  rw [cliqueGraph_card]; omega

def width (t : ℕ) := (aux (36*t)).card + 54*t

theorem yes_width (g : Graphs (2*t)) : base (yes σ g) = width t := by
  rw [base, (yes_structure σ g).2.2.2, width]

theorem no_width : base (no ρ) = width t := by
  rw [base, (no_structure ρ).2.2.2, width]

/-- The joint side of Theorem 8 for the connected instances, at all budgets. -/
theorem connected_joint (ht : 0 < t) (g : Graphs (2*t)) (s : ℕ) :
    (Fits (targets (code (36*t)) (aux (36*t)) (yes σ g)) s ↔ width t + 21*t ≤ s) ∧
    (Fits (targets (code (36*t)) (aux (36*t)) (no ρ)) s ↔ width t + 24*t ≤ s) := by
  have hn : 2 ≤ 36*t := by omega
  have y := yes_width σ g
  have z := no_width ρ
  unfold yes at y ⊢
  unfold no at z ⊢
  rw [joint _ hn σ (shore_graph g) (shore_cover g), y,
    joint _ hn ρ (cliqueGraph_graph _) (cliqueGraph_cover _), z, Fintype.card_fin]
  omega

#check yes_distinct
#check yes_structure
#check no_structure
#check connected_joint
#print axioms numberings
#print axioms yes_distinct
#print axioms yes_structure
#print axioms no_structure
#print axioms connected_joint
end Multi.Prism

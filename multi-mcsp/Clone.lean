module

public import Reduction

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical
variable {V K B D : Type} [Fintype K] [Fintype B]

/-- Each edge has an orientation for addressing, not for the cover problem. -/
structure Edges (V K : Type) where
  left : K → V
  right : K → V
  diff : ∀ e, left e ≠ right e
  unique : Function.Injective (fun e => ({left e, right e} : Finset V))

def Blocks (G : Edges V K) (C : Finset V) := ∀ e, G.left e ∈ C ∨ G.right e ∈ C

def pair (G : Edges V K) (t : K × B × B) : Finset (V × B) :=
  {(G.left t.1, t.2.1), (G.right t.1, t.2.2)}

def graph (G : Edges V K) (B : Type) [Fintype B] := univ.image (pair (B := B) G)

omit [Fintype K] [Fintype B] in
private theorem injective (G : Edges V K) : Function.Injective (pair (B := B) G) := by
  rintro ⟨e, a, b⟩ ⟨f, c, d⟩ eq
  have h := congrArg (Finset.image Prod.fst) eq
  have ef : e = f := G.unique (by simpa [pair] using h)
  subst f
  have h₁ : (G.left e, a) ∈ pair G (e, c, d) := eq ▸ (by simp [pair] : (G.left e, a) ∈ pair G (e, a, b))
  have h₂ : (G.right e, b) ∈ pair G (e, c, d) := eq ▸ (by simp [pair] : (G.right e, b) ∈ pair G (e, a, b))
  simp [pair, G.diff e, (G.diff e).symm] at h₁ h₂
  rw [h₁, h₂]

theorem count (G : Edges V K) (B : Type) [Fintype B] :
    (graph G B).card = Fintype.card K * Fintype.card B ^ 2 := by
  rw [graph, card_image_of_injective _ (injective G), card_univ, Fintype.card_prod,
    Fintype.card_prod, sq]

theorem simple (G : Edges V K) (B : Type) [Fintype B] : Graph (graph G B) := by
  intro e he
  obtain ⟨⟨k, a, b⟩, _, rfl⟩ := mem_image.mp he
  simp [pair, G.diff k]

/-- Complete fibres, not majority fibres, recover a source cover. -/
theorem extract [Fintype V] (G : Edges V K) (Z : Finset (V × B)) (h : Cover (graph G B) Z) :
    ∃ C, Blocks G C ∧ C.card * Fintype.card B ≤ Z.card := by
  let C := univ.filter fun v => ∀ a : B, (v, a) ∈ Z
  refine ⟨C, ?_, ?_⟩
  · intro e
    simp only [C, mem_filter, mem_univ, true_and]
    by_contra! miss
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := miss
    obtain ⟨x, hx, hz⟩ := h (pair G (e,a,b)) (mem_image_of_mem _ (mem_univ _))
    simp only [pair, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha hz
    · exact hb hz
  · have sub : C ×ˢ (univ : Finset B) ⊆ Z := by
      rintro ⟨v, a⟩ ha
      exact (mem_filter.mp (mem_product.mp ha).1).2 a
    simpa using card_le_card sub

/-- Exact threshold equivalence, including budgets below the output count. -/
theorem joint [Fintype V] (G : Edges V K) {S : V × B → Finset D} {A : Finset (Finset D)}
    (hs : Separates S) (ha : Dictionary S A) (s : ℕ) :
    Fits (targets S A (graph G B)) s ↔ ∃ C, Blocks G C ∧
      A.card + Fintype.card K * Fintype.card B ^ 2 + C.card * Fintype.card B ≤ s := by
  rw [exact_cost hs (simple G B) ha, count]
  constructor
  · rintro ⟨Z, hz, le⟩
    obtain ⟨C, hc, bound⟩ := extract G Z hz
    exact ⟨C, hc, (Nat.add_le_add_left bound _).trans le⟩
  · rintro ⟨C, h, le⟩
    refine ⟨C ×ˢ (univ : Finset B), ?_, by simpa using le⟩
    intro e he
    obtain ⟨⟨k, a, b⟩, _, rfl⟩ := mem_image.mp he
    rcases h k with hl | hr
    · exact ⟨(G.left k, a), by simp [pair], by simp [hl]⟩
    · exact ⟨(G.right k, b), by simp [pair], by simp [hr]⟩

#check joint
#print axioms joint
#print axioms count
end Multi.Clone

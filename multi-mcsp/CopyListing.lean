module

public import CopyRead
public import CopyFamily
public import PrismWriterDictionary
import all PrismWriterSelector
import all PrismWriterSelectorFamilies
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.CopyPadded
open Finset Classical OrderReversal Prism Lookup Clone Reference PrismWriter PrismWriter.Selector

attribute [local instance high] Reference.tableEq

variable {e n k : ℕ}

/-- Raw vertex number `c*n+j`; greedy rank reversal is internal to the decoder. -/
def numbering (n : ℕ) : Fin 4 × Fin n ≃ Fin (4*n) where
  toFun p := pack p.1 p.2
  invFun j := (lane j, index j)
  left_inv := by
    rintro ⟨c,j⟩
    exact Prod.ext (Fin.ext (pack_high ..)) (Fin.ext (pack_low ..))
  right_inv j := pack_index j

def graphOf (E : Finset (Finset (Fin n))) := relabel (numbering n) (fourCopies E)

def columnsOf (E : Finset (Finset (Fin n))) := targets (code (4*n)) (aux (4*n)) (graphOf E)

def size (E : Finset (Finset (Fin n))) := (aux (4*n)).card + 4*E.card

def pairs (x y : Fin e → Fin n) :=
  List.ofFn fun i => edge (code (4*n)) {copies x i, copies y i}

def listing (x y : Fin e → Fin n) :=
  (DictionaryOrder.words (4*n)).map mono ++ pairs x y

private theorem indexed_edge (c : Fin 4) (j : Fin e) (x y : Fin e → Fin n) :
    (({x j,y j} : Finset (Fin n)).image (Prod.mk c)).image (numbering n) =
      {copies x (pack c j),copies y (pack c j)} := by
  simp only [image_insert, image_singleton, copies_pack]
  rfl

private theorem four_mem {V : Type} [δ : DecidableEq V] (E : Finset (Finset V))
    (a : Finset (Fin 4 × V)) :
    a ∈ fourCopies E ↔ ∃ c : Fin 4, ∃ b ∈ E, b.image (Prod.mk c) = a := by
  have eq : δ = fun x y => propDecidable (x = y) := Subsingleton.elim _ _
  subst δ
  simp only [fourCopies, mem_image, mem_product, mem_univ, true_and, Prod.exists]

private theorem pairs_mem {E : Finset (Finset (Fin n))} {x y : Fin e → Fin n}
    (repr : ∀ f, f ∈ E ↔ ∃ j, {x j,y j} = f) (g : Table (CodeBit (4*n))) :
    g ∈ pairs x y ↔ g ∈ (graphOf E).image (edge (code (4*n))) := by
  rw [pairs, List.mem_ofFn, mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨_,(mem_numbered ..).mpr ⟨_,(four_mem ..).mpr ⟨lane i,{x (index i),y (index i)},
      (repr _).mpr ⟨index i,rfl⟩,rfl⟩,rfl⟩,?_⟩
    rw [indexed_edge, pack_index]
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_numbered ..).mp hf
    obtain ⟨c,b,hb,rfl⟩ := (four_mem ..).mp ha
    obtain ⟨j,rfl⟩ := (repr b).mp hb
    exact ⟨pack c j,congrArg (edge (code (4*n))) (indexed_edge c j x y).symm⟩

theorem listing_equiv {E : Finset (Finset (Fin n))} (simple : Graph E)
    {x y : Fin e → Fin n} (len : e = E.card) (repr : ∀ f, f ∈ E ↔ ∃ j, {x j,y j} = f) :
    ∃ L : Fin (size E) ≃ ↥(columnsOf E), List.ofFn (fun i => (L i).val) = listing x y := by
  refine list_equiv _ _ (fourCopies_columns (numbering n) simple) ?_ ?_
  · have card := List.toFinset_card_of_nodup (DictionaryOrder.words_nodup (4*n))
    rw [DictionaryOrder.words_set] at card
    simp [listing, pairs, size, len, card]
  intro g
  rw [listing, List.mem_append, pairs_mem repr, columnsOf, targets, mem_union]
  apply or_congr _ Iff.rfl
  simp only [List.mem_map, mem_image, ← DictionaryOrder.words_set (4*n), List.mem_toFinset]

/-- The two endpoints at position `j` are those of the original j-th edge
in lexicographic order, before any copy is made. -/
theorem sorted_listing (d : Instance) :
    let l := ordered Fin.val d.E
    ∃ x y : Fin l.length → Fin d.n, Monotone x ∧
      (∀ j, l.get j = {x j,y j}) ∧ (∀ j, x j < y j) ∧
      ∃ L : Fin (size d.E) ≃ ↥(columnsOf d.E),
        List.ofFn (fun i => (L i).val) = listing x y := by
  intro l
  obtain ⟨x,y,h,lt,hx⟩ := orderedEnds (Equiv.refl _) d.simple
  have ends (j : Fin l.length) : l.get j = {x j,y j} :=
    (h j).trans (by ext; simp)
  refine ⟨x,y,hx,ends,lt,listing_equiv d.simple (ordered_length ..) ?_⟩
  intro f
  have hm : f ∈ l ↔ f ∈ d.E := ordered_mem ..
  rw [← hm, List.mem_iff_get]
  exact exists_congr fun j => by rw [ends]

#print axioms listing_equiv
#print axioms sorted_listing
end Multi.CopyPadded
end

module

public import LabelParents
public import AdjacentReversal.WHT

@[expose] public section
noncomputable section
namespace Multi.LabelPrice
open AdjacentReversal Finset
open scoped Classical
attribute [local instance high] AdjacentReversal.tableEq
variable {r m : ℕ} {η : Bool} {cell : Vertex r η → Grid m}

def Frequent (cell : Vertex r η → Grid m) :=
  ∀ (c : Fin 4) (t : Fin 3) (x : Fin (4^m)),
    2 ≤ #{v : Vertex r η | colour v = c ∧ gridCoord cell t v = x}

private lemma other (h : Frequent cell) (v : Vertex r η) (t : Fin 3) (x : Fin (4^m)) :
    ∃ w, w ≠ v ∧ colour w = colour v ∧ gridCoord cell t w = x := by
  by_contra no
  have sub : univ.filter (fun w : Vertex r η => colour w = colour v ∧ gridCoord cell t w = x)
      ⊆ ({v} : Finset (Vertex r η)) := by
    intro w hw
    exact mem_singleton.mpr (Classical.byContradiction fun e => no ⟨w,e,(mem_filter.mp hw).2⟩)
  have bad := (h (colour v) t x).trans (card_le_card sub)
  rw [card_singleton] at bad
  omega

private lemma separate_pair {D : Type} {S : Vertex r η → Finset D} (sep : Sep2 S)
    (v u w : Vertex r η) (sub : S v ⊆ S u ∪ S w) : u = v ∨ w = v := by
  by_contra! diff
  have small (c) : (filter (fun i => colour i = c) ({u,w} : Finset (Vertex r η))).card ≤ 2 :=
    (card_filter_le _ _).trans card_le_two
  apply sep v {u,w} small (by simp [Ne.symm diff.1,Ne.symm diff.2])
  intro i hi
  rcases mem_union.mp (sub hi) with a|a
  · exact mem_biUnion.mpr ⟨u,by simp,a⟩
  · exact mem_biUnion.mpr ⟨w,by simp,a⟩

lemma grid_shared (hc : ValidCells cell) (h : Frequent cell) : Shared (label cell) := by
  have sep := label_sep2 hc
  constructor
  · exact separate_pair sep
  · intro v
    apply nonempty_iff_ne_empty.mpr
    intro empty
    exact sep v ∅ (by simp) (notMem_empty _) (by rw [empty]; exact empty_subset _)
  intro v i hi
  rcases mem_union.mp hi with pair|last
  · rcases mem_union.mp pair with left|right
    · obtain ⟨w,ne,c,e⟩ := other h v 0 (cell v).1
      change (cell w).1 = _ at e
      refine ⟨w,ne,mem_union_left _ (mem_union_left _ ?_)⟩
      rwa [c,e]
    · obtain ⟨w,ne,c,e⟩ := other h v 1 (cell v).2
      change (cell w).2 = _ at e
      refine ⟨w,ne,mem_union_left _ (mem_union_right _ ?_)⟩
      rwa [c,e]
  · obtain ⟨w,ne,c,e⟩ := other h v 2 (xorFin (cell v).1 (cell v).2)
    change xorFin (cell w).1 (cell w).2 = _ at e
    refine ⟨w,ne,mem_union_right _ ?_⟩
    rwa [c,e]

/-- The same fixed assignment as in the cheap-OR construction, with the
    placement and displacement conditions retained for subsequent levels. -/
theorem grid_cost (η : Bool) (hm : 2 ≤ m) (lo : 4*4^m ≤ r) (hi : r+6 ≤ 4^m*4^m) :
    ∃ cell : Vertex r η → Grid m, ValidCells cell ∧ Frequent cell ∧
      (∀ (p : Fin r) (c : Fin 4), cell (.inl (p,c)) = cell (.inl (p,0))) ∧
      #{p : Fin r | cell (.inl (p,0)) ≠ quadOrder m ⟨p.val,by omega⟩} ≤ 4*4^m ∧
      ∀ s, Fits (univ.image fun v => mono (label cell v)) s →
        2 * (4*r + if η then 6 else 0) ≤ s := by
  obtain ⟨cell,hc,f,same,price⟩ := exists_cheapCells (η:=η) hm lo hi
  refine ⟨cell,hc,f,same,price,fun s fit => ?_⟩
  rw [← card_vertex]
  exact labels_alone (grid_shared hc f) fit

end Multi.LabelPrice

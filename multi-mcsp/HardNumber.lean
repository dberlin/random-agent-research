module

public import HardAddress
public import HardLadder
public import LadderConsequences

@[expose] public section
noncomputable section
namespace Multi.Hard
open Finset Classical Multi.TwistedLadder Multi.ParityEdges

def vertexIndex (j : ℕ) : Vertex (dyadic j) → Fin (dyadic j).n
  | .rung i b => ⟨number i b,number_lt i b⟩
  | .int _ => ⟨0,by rw [dyadic_size]; positivity⟩

/-- The labels used by the actual matrix generator form a permutation of
    the graph's vertices. Internal vertices are impossible at these sizes. -/
def labels (j : ℕ) : Vertex (dyadic j) ≃ Fin (dyadic j).n :=
  Equiv.ofBijective (vertexIndex j) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro v w h
    obtain ⟨i,b,rfl⟩ := all_rungs j v
    obtain ⟨k,c,rfl⟩ := all_rungs j w
    have e : number i b = number k c := congrArg Fin.val h
    unfold number at e
    have := Bool.toNat_le b
    have := Bool.toNat_le c
    have ik : i = k := Fin.ext (by omega)
    subst k
    have bit : b.toNat = c.toNat := Nat.add_left_cancel e
    have same : b = c := by cases b <;> cases c <;> simp_all
    rw [same],
    (card_vertex _).trans (Fintype.card_fin _).symm⟩)

theorem labels_color {j : ℕ} (v : Vertex (dyadic j)) :
    (color (dyadic j) v).val = (labels j v).val % 4 := by
  obtain ⟨i,b,rfl⟩ := all_rungs j v
  exact number_color i b

theorem matrix_exact {j : ℕ} (x : Cube (dyadic j).b) (v w : Vertex (dyadic j)) :
    (adjacency j x)[(labels j v).val * (dyadic j).n + (labels j w).val]?.getD false = true ↔
      twistedLadder (dyadic j) x v w := by
  obtain ⟨i,b,rfl⟩ := all_rungs j v
  obtain ⟨k,c,rfl⟩ := all_rungs j w
  exact adjacency_read x i k b c

/-- The order printed by the machine is also bijective: each of the guard
    and data inputs is recovered by its own bit test. -/
def rowIndex {u : ℕ} (hu : 1 ≤ u) (v : Bool × Finset (Fin (u-1))) : Fin (2^u) :=
  ⟨rank (inputRow u v.1 v.2),by simpa only [inputRow_length hu] using rank_lt (inputRow u v.1 v.2)⟩

theorem row_decode {u : ℕ} (hu : 1 ≤ u) (b : Bool) (X : Finset (Fin (u-1))) :
    ((rowIndex hu (b,X)).val.testBit 0,
      univ.filter (fun i : Fin (u-1) => (rowIndex hu (b,X)).val.testBit (i.val+1) = true)) = (b,X) := by
  apply Prod.ext
  · exact Nat.testBit_bit_zero _ _
  · ext i
    simp [rowIndex,test_rank,inputRow]

def rows {u : ℕ} (hu : 1 ≤ u) : (Bool × Finset (Fin (u-1))) ≃ Fin (2^u) :=
  Equiv.ofBijective (rowIndex hu) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    rintro ⟨b,X⟩ ⟨c,Y⟩ h
    exact (row_decode hu b X).symm.trans (by rw [h,row_decode]),
    (LadderConsequences.card_row_eq u hu).trans (Fintype.card_fin _).symm⟩)

theorem table_exact {u : ℕ} (hu : 1 ≤ u) (f : Table (Fin (u-1))) (b : Bool) (X : Finset (Fin (u-1))) :
    (scalarBits u f)[(rows hu (b,X)).val]?.getD false = true ↔ f b X := by
  change (scalarBits u f)[(rowIndex hu (b,X)).val]?.getD false = true ↔ _
  rw [List.getElem?_eq_getElem (by rw [scalarBits_length]; exact (rowIndex hu _).isLt)]
  have h := row_decode hu b X
  have hg := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  dsimp only at hg hd
  simp only [scalarBits,List.getElem_map,List.getElem_range,Option.getD_some,hg,hd,decide_eq_true_eq]

end Multi.Hard

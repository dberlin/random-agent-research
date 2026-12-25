module
public import ExactSeed
public import AuxiliaryPencilFinish
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.Next
open Classical Finset AuxPencil
variable {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
  {a b c d : I} {k : ℕ}

/-- Two initial trace forms, without singleton padding. All but the diagonal
seed slots are used. The last row and column batches can be partially empty. -/
theorem pencil (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ad : a ≠ d) (bd : b ≠ d)
    (cd : c ≠ d) (hk : 2 ≤ k)
    (ha : Fintype.card (Z a) = 2*k) (hb : Fintype.card (Z b) = k)
    (hc : Fintype.card (Z c) = k*k*k) (hd : Fintype.card (Z d) = k*k*k+1) :
    ∃ cuts : Fin (4*(k*k)-1) → Cut I, (∀ j, (cuts j).fixed ⊆ {d,c,b,a}) ∧
      ∀ (F : Type) [Field F], Auxiliary Z {d,c,b,a} {c,b} F cuts (k*k * (k*k)) := by
  let U : Axes Z ∅ a b ((Unit × Bool) × Fin k) (Fin k) :=
    ⟨by simp,by simp,ab.symm,Fintype.equivOfCardEq (by simp [ha]),Fintype.equivFinOfCardEq hb⟩
  let V : Axes Z {a,b} c d (Fin (k*k*k)) (Fin (k*k*k+1)) :=
    ⟨by simp [ac.symm,bc.symm],by simp [ad.symm,bd.symm],cd.symm,
      Fintype.equivFinOfCardEq hc,Fintype.equivFinOfCardEq hd⟩
  let z : Fin k := ⟨0,by omega⟩
  let K := ↥(seedSlots (Unit × Bool) z)
  let L := K ⊕ Fin (k*k) ⊕ Fin (k*k+1)
  have pos : 0 < k*k*k := by positivity
  have out : ∃ i, i ∉ ({a,b} : Finset I) := ⟨c,V.fresh⟩
  let seed : K → Cut I := fun _ => ⟨{a,b},insert_nonempty _ _,out⟩
  have sub : ({a} : Finset I) ⊆ {a,b} := by simp
  let C := pairCuts V pos (Fin (k*k)) (Fin (k*k+1)) seed sub
  have size : Fintype.card L = 4*(k*k)-1 := by
    have h := seed_count (H := Unit × Bool) z
    simp only [Fintype.card_prod,Fintype.card_unit,Fintype.card_bool,Fintype.card_fin,one_mul,
      mul_assoc] at h
    simp only [L,K,Fintype.card_sum,Fintype.card_fin]
    omega
  have axes : ({c,d,a,b} : Finset I) = {d,c,b,a} := by
    ext i; simp only [mem_insert,mem_singleton,or_left_comm,or_comm]
  have free : ({c,d,a,b} : Finset I) \ {d,a} = {c,b} := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,no⟩
      exact h.imp_right fun e => (e.resolve_left (fun he => no (.inl he))).resolve_left
        (fun he => no (.inr he))
    · rintro (rfl|rfl)
      · exact ⟨.inl rfl,fun h => h.elim cd ac.symm⟩
      · exact ⟨.inr (.inr (.inr rfl)),fun h => h.elim bd ab.symm⟩
  have rank : Fintype.card (Fin k × Fin (k*k*k)) = k*k * (k*k) := by
    simp only [Fintype.card_prod,Fintype.card_fin]; ring
  obtain ⟨er⟩ := Function.Embedding.nonempty_of_card_le (α := Unit × Fin (k*k*k-1))
    (β := Fin (k*k) × Fin k) (by simp)
  obtain ⟨ec⟩ := Function.Embedding.nonempty_of_card_le (α := Unit × (Unit ⊕ Unit ⊕ Fin (k*k*k)))
    (β := Fin (k*k+1) × Fin k) (by simp [add_mul]; omega)
  have frame (F : Type) [Field F] :
      Nonempty (Frame Z {c,d,a,b} {d,a} C Unit (Fin k × Fin (k*k*k)) F) :=
    ⟨AuxPencil.pair (exactSeed (Classical.arbitrary _) U z F out) V pos er ec⟩
  suffices ∃ l, l = 4*(k*k)-1 ∧ ∃ cuts : Fin l → Cut I, (∀ j, (cuts j).fixed ⊆ {d,c,b,a}) ∧
      ∀ (F : Type) [Field F], Auxiliary Z {d,c,b,a} {c,b} F cuts (k*k * (k*k)) by
    obtain ⟨l,hl,h⟩ := this
    subst l
    exact h
  refine ⟨Fintype.card L,size,fun j => C ((Fintype.equivFin L).symm j),?_,?_⟩
  · rw [← axes]
    exact fun _ => (Classical.choice (frame ℚ)).early _
  · intro F _
    rw [← axes,← free]
    exact finish (Classical.choice (frame F)) (Fintype.equivFinOfCardEq rank).symm

#check pencil
#print axioms pencil
end SliceCore.Block.Joint.TwoList.Linked.Next

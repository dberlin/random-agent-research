module

public import DenseHCJoin
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DenseHC.Join
open Sum
variable {H U J : Type}

noncomputable def count (r : H → Prop) := Nat.card {i // r i}

private theorem parts [Fintype H] [Fintype J] (r : H ⊕ J → Prop) :
    count r = count (fun i => r (inl i)) + count (fun j => r (inr j)) := by
  classical
  let e : {i // r i} ≃ {i // r (inl i)} ⊕ {j // r (inr j)} := {
    toFun := fun i => match i with
      | ⟨inl k,h⟩ => inl ⟨k,h⟩
      | ⟨inr k,h⟩ => inr ⟨k,h⟩
    invFun := Sum.elim (fun i => ⟨inl i.val,i.property⟩) (fun j => ⟨inr j.val,j.property⟩)
    left_inv := by rintro ⟨k|k,h⟩ <;> rfl
    right_inv := by rintro (k|k) <;> rfl }
  unfold count
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sum]

private theorem none_count (J : Type) : count (fun _ : J => False) = 0 := by
  let e : {i : J // False} ≃ Empty :=
    ⟨fun i => False.elim i.property,Empty.elim,fun i => False.elim i.property,fun i => nomatch i⟩
  exact (Nat.card_congr e).trans (by simp)

private theorem all_count (J : Type) [Fintype J] :
    count (fun _ : J => True) = Fintype.card J := by
  let e : {i : J // True} ≃ J := ⟨Subtype.val,fun i => ⟨i,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

private theorem complement [Fintype H] (r : H → Prop) :
    count r + count (fun i => ¬r i) = Fintype.card H := by
  classical
  let e : {i // r i} ⊕ {i // ¬r i} ≃ H := Equiv.sumCompl r
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sum,count] using Nat.card_congr e

variable [Fintype H] [Fintype U]

private theorem marked (r : H → Prop) : count (mark (U := U) r) = count r := by
  rw [parts,parts]
  change count r + count (fun _ : U => False) + count (fun _ : Unit => False) = _
  simp only [none_count,Nat.add_zero]

def degree (H U : Type) [Fintype H] [Fintype U] : V H U → ℕ
  | inl _ => Fintype.card (Big H U)
  | inr (inl _) => Fintype.card (Big H U)
  | inr (inr _) => Fintype.card H + Fintype.card (Small H U)

theorem out_count {G R : DGraph H} (h : SameDegrees G R) (v : V H U) :
    count (complete R G v) = degree H U v := by
  rw [parts,parts (H := Small H U) (J := Big H U)]
  rcases v with i|(s|t)
  · change count (G i) + (count (fun _ : Small H U => False) +
      count (fun t : Big H U => ¬mark (R i) t)) = Fintype.card (Big H U)
    rw [none_count,Nat.zero_add,show count (G i) = count (R i) from (h i).1,← marked (U := U) (R i)]
    exact complement _
  · change count (fun _ : H => False) + (count (fun _ : Small H U => False) +
      count (fun _ : Big H U => True)) = Fintype.card (Big H U)
    rw [none_count,none_count,all_count,Nat.zero_add,Nat.zero_add]
  · change count (fun i => ¬missing R t i) + (count (fun _ : Small H U => True) +
      count (mark (U := U) (missing R t))) = Fintype.card H + Fintype.card (Small H U)
    rw [marked,all_count]
    have := complement (missing R t)
    omega

theorem both_counts {G R : DGraph H} (h : SameDegrees G R) (hr : Sym R) (hg : Sym G)
    (v : V H U) : count (complete R G v) = degree H U v ∧
      count (fun j => complete R G j v) = degree H U v := by
  have eq : (fun j => complete R G j v) = complete R G v := by
    funext j
    exact propext ⟨symm hr hg j v,symm hr hg v j⟩
  rw [eq]
  exact ⟨out_count h v,out_count h v⟩

end DenseHC.Join

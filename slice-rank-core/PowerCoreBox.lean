module

public import PowerCoreExact

/-! Original-coordinate and original-member restrictions, with no product
condition on the chosen sublist. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F R : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s : ℝ} {ρ : I → ℝ} {b : ℕ}

def subfamily (T : R → (∀ i, X i) → F) (C : ∀ i, Finset (X i)) (Q : Finset R) :=
  fun r : Q => fun y : ∀ i, C i => T r.val (fun i => (y i).val)

private theorem realize {A B : Type*} [Fintype A] (f : A ↪ B) :
    ∃ C : Finset B, C.card = Fintype.card A ∧ ∃ e : A ≃ C, ∀ y, (e y).val = f y := by
  let C := univ.map f
  let g := fun y : A => (⟨f y,mem_map.mpr ⟨y,mem_univ _,rfl⟩⟩ : C)
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => f.injective (congrArg Subtype.val h),fun y => ?_⟩
    obtain ⟨x,_,eq⟩ := mem_map.mp y.property
    exact ⟨x,Subtype.ext eq⟩
  exact ⟨C,by simp [C],Equiv.ofBijective g bij,fun _ => rfl⟩

theorem core_exact [Fintype R] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (hb : 0 < b) (hp : 0 < energy s ρ T) :
    ∃ (C : ∀ i, Finset (X i)) (Q : Finset R),
      (∀ i, (C i).card = min b (Fintype.card (X i))) ∧ Q.card = min b (Fintype.card R) ∧
      0 < energy s ρ (subfamily T C Q) ∧
      1/energy s ρ (subfamily T C Q) ≤ 1/energy s ρ T +
        (∑ i, budget (lossScale s ρ) b (Fintype.card (X i))) + budget (lossScale s ρ) b (Fintype.card R) := by
  let Y := fun i => Fin (min b (Fintype.card (X i)))
  let S := Fin (min b (Fintype.card R))
  obtain ⟨f,pos,hf⟩ := axes_exact (Y:=Y) hs hs' hr T hb hp (fun _ => Fintype.card_fin _)
  obtain ⟨g,good,hg⟩ := members_exact (S:=S) hs hs' hr _ hb pos (Fintype.card_fin _)
  choose C card e he using fun i => realize (f i)
  obtain ⟨Q,cq,l,hl⟩ := realize g
  refine ⟨C,Q,fun i => (card i).trans (Fintype.card_fin _),cq.trans (Fintype.card_fin _),?_⟩
  rw [← energy_relabel hs hr e l (subfamily T C Q)]
  simp only [subfamily,hl,he]
  exact ⟨good,hg.trans (add_le_add_left hf _)⟩

omit [Nonempty I] in
private theorem total {L : ℝ} (hl : 0 ≤ L) (X : I → Type*) [∀ i, Fintype (X i)] (b n : ℕ) :
    (∑ i, budget L b (Fintype.card (X i))) + budget L b n ≤ L*((Fintype.card I : ℝ)+1)/b := by
  have one (m : ℕ) : budget L b m ≤ L/b := sub_le_self _ (div_nonneg hl (Nat.cast_nonneg _))
  refine (add_le_add (sum_le_sum (s:=univ) fun i _ => one (Fintype.card (X i))) (one n)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]; ring

/-- The constant counts the member list exactly once, irrespective of how
many passive axes label it. Only active multipliers enter `lossScale`. -/
theorem retained_core [Fintype R] (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (T : R → (∀ i, X i) → F) (hb : 0 < b) (hp : 0 < energy s ρ T) :
    ∃ (C : ∀ i, Finset (X i)) (Q : Finset R),
      (∀ i, (C i).card = min b (Fintype.card (X i))) ∧ Q.card = min b (Fintype.card R) ∧
      0 < energy s ρ (subfamily T C Q) ∧
      1/energy s ρ (subfamily T C Q) ≤ 1/energy s ρ T + lossScale s ρ*((Fintype.card I : ℝ)+1)/b := by
  obtain ⟨C,Q,sides,count,pos,recip⟩ := core_exact hs hs' hr T hb hp
  refine ⟨C,Q,sides,count,pos,recip.trans ?_⟩
  rw [add_assoc]
  exact add_le_add_right (total (lossScale_nonneg hs hr) X b (Fintype.card R)) _

#check core_exact
#print axioms core_exact
#check retained_core
#print axioms retained_core
end SliceCore.TensorTransport.Power

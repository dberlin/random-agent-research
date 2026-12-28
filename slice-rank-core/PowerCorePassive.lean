module

public import PowerCoreCap

/-! An arbitrary finite test may be specified inside larger active and
passive alphabets. The selected members are genuine original tuples,
not formal linear combinations, and need not form a passive box. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I F J : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*} {Y : J → Type*}

private theorem project {A : Type*} {S : Finset A} (D : Finset S) :
    ∃ C : Finset A, C ⊆ S ∧ C.card = D.card ∧ ∃ e : D ≃ C, ∀ x, (e x).val = x.val.val := by
  let C := D.image Subtype.val
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  let f := fun x : D => (⟨x.val.val,mem_image.mpr ⟨x.val,x.property,rfl⟩⟩ : C)
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : C => z.val) h)),fun y => ?_⟩
    obtain ⟨x,hx,eq⟩ := mem_image.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  exact ⟨C,sub,card_image_of_injective _ Subtype.val_injective,Equiv.ofBijective f bij,fun _ => rfl⟩

/-- `P` may encode any eligibility and compatibility restrictions.
In particular an empty test and the empty product of passive axes are allowed. -/
theorem passive_core {a ε : ℝ} (ha : 1 ≤ a) (he : 0 < ε) (he' : ε < 1)
    (T : (∀ j, Y j) → (∀ i, X i) → F) (S : ∀ i, Finset (X i)) (P : Finset (∀ j, Y j)) :
    let s := 1+1/a
    let k := (Fintype.card I : ℝ)
    let L := (a+1)*k^(1/a)/2
    let A := energy s (fun _ => 1) (subfamily T S P)
    let b := ⌊L*(k+1)*A/ε⌋₊
    ∃ (C : ∀ i, Finset (X i)) (Q : Finset (∀ j, Y j)),
      (∀ i, C i ⊆ S i) ∧ Q ⊆ P ∧ (∀ i, (C i).card = min b (S i).card) ∧ Q.card = min b P.card ∧
      (1-ε)*A ≤ energy s (fun _ => 1) (subfamily T C Q) ∧ energy s (fun _ => 1) (subfamily T C Q) ≤ A := by
  obtain ⟨D,B,hd,hb,cost⟩ := manuscript_core ha (subfamily T S P) he he'
  choose C sub size e eq using fun i => project (D i)
  obtain ⟨Q,subQ,count,g,hg⟩ := project B
  have sp : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  refine ⟨C,Q,sub,subQ,fun i => ?_,?_,?_⟩
  · simpa only [Fintype.card_coe] using (size i).trans (hd i)
  · simpa only [Fintype.card_coe] using count.trans hb
  · rw [← energy_relabel sp (fun _ => zero_lt_one) e g (subfamily T C Q)]
    simp only [subfamily,hg,eq]
    exact ⟨cost,energy_restrict_le sp (fun _ => zero_lt_one) (X:=fun i => S i) (Y:=fun i => D i)
      (fun _ => Subtype.val) (S:=B) Subtype.val (subfamily T S P)⟩

#check passive_core
#print axioms passive_core
end SliceCore.TensorTransport.Power

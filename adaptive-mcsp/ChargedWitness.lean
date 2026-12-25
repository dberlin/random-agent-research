module

public import WindowShift
public import SelectorLookup

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {G L r h X Y d Q w u t : ℕ}

/-- The only free wires are constants and the two binary address fields.
The padding coordinate contributes no wires. -/
def addressBank (X Y w u : ℕ) (P : Type) : Bank (Address X Y P) :=
  {fun _ => false, fun _ => true} ∪
  (Set.range (fun i : Fin w => fun x => x.1.1.val.testBit i.val) ∪
   Set.range (fun i : Fin u => fun x => x.1.2.val.testBit i.val))

def witnessCost (G L r h X Y w u t : ℕ) :=
  w * (1 + (X + G * r) * 3) +
    (Y * (2 * u) + G * (t + h) * (Y - 1) +
      (G * ((2 ^ h - 1) * 4) + G * L * (2 * t) + G * (L * 2 ^ h) +
        G * r * (L - 1) + 5 * (G * r)))

/-- Every member of the separated population is computed from the actual
address bits. Neither the selector nor the window is a free input. -/
theorem charged_witness (P : Type) [Fintype P] [Nonempty P] (H : Budget G L r h X Y d Q)
    (hx : X ≤ 2 ^ w) (hy : Y ≤ 2 ^ u) (hl : L ≤ 2 ^ t) :
    ∃ Z : Finset (Address X Y P → Bool),
      2 ^ (h * r * (G * L)) ≤ Z.card * 2 ^ (G * L + h * r * d) ∧
      (∀ f ∈ Z, Cost (addressBank X Y w u P) (witnessCost G L r h X Y w u t) {f}) ∧
      ∀ f ∈ Z, ∀ g ∈ Z, f ≠ g →
        (2 : ℤ) * (Q : ℤ)^2 * |dot univ f g| ≤ Fintype.card (Address X Y P) := by
  classical
  obtain ⟨b,s,C,size,inj,coh⟩ := exists_witness P H
  refine ⟨C.image (payloadTable P b s), by rwa [card_image_of_injOn inj], ?_, ?_⟩
  · rintro _ hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    let S := addressBank X Y w u P
    have hz : (fun _ => false) ∈ S := Or.inl (Or.inl rfl)
    have ho : (fun _ => true) ∈ S := Or.inl (Or.inr rfl)
    have addr (i : ℕ) (hi : i < w) : (fun x => x.1.1.val.testBit i) ∈ S :=
      Or.inr (Or.inl ⟨⟨i,hi⟩,rfl⟩)
    apply (windowShift_cost b (fun x : Address X Y P => x.1.1) w hx hz ho addr).keep.trans
    exact payloadTable_lookup_cost P b s a (selectorBinaryCode hl) H.columns hy
      (Or.inl hz) (Or.inl ho) (fun i => Or.inl (Or.inr (Or.inr ⟨i,rfl⟩)))
      (fun i => Or.inr (Set.mem_range_self i))
  · intro f hf g hg ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨a',ha',rfl⟩ := mem_image.mp hg
    exact coh a ha a' ha' (fun e => ne (congrArg _ e))

#check charged_witness
#print axioms charged_witness
end AdaptiveMCSP

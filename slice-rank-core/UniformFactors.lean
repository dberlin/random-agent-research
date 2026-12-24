module

public import Envelope
public import Essential

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I J F : Type} [Field F] [Fintype I] [Fintype J] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- The common space is chosen before the extension, combination, list, and partner. -/
theorem uniform_factors (T : J → (∀ i, X i) → F) (s : I) (q : ℕ) (hq : 0 < q) :
    ∃ W : Submodule F (X s → F), Module.finrank F W ≤ Fintype.card J * cost q (Fintype.card I - 1) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (f : X s → E),
        Essential (fun j x => g (T j x)) s q f → f ∈ extendSpace g W := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  let V := ∀ i, X i
  obtain ⟨Y, size, cover⟩ := envelope (fun j => Rect.pad (T j)) s t
  let L : (V → F) →ₗ[F] (X s → F) := LinearMap.funLeft F F (Rect.embed (V := X) s)
  refine ⟨Y.map L, (Submodule.finrank_map_le _ _).trans size, ?_⟩
  intro E _ g f h
  obtain ⟨c, l, len, p, H, dep, other, essential⟩ := h
  let U := fun x => ∑ j, c j * g (T j x)
  have onH : On (Finset.univ.erase s) (Rect.pad H) := fun x y e =>
    dep _ _ fun i hi => congrFun (e i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) i
  have no : ¬ Block.Realizes (Rect.pad U) p := by
    intro rep
    have hp : Realizes (X := fun _ => V) (Rect.pad U) p := rep
    apply essential
    simpa only [U, Rect.pad, Rect.embed, Function.update_self] using
      hp.pull (Y := X) (Rect.embed (V := X))
  obtain ⟨G, out, mem⟩ := singleton_witness (p := p) (Nat.le_of_lt_succ len)
    (U := Rect.pad U) (f := fun v => f (v s)) (s := s) (H := Rect.pad H) onH
    (other.pull (Y := fun _ => V) fun i w => w i) no
  have inside := cover E g c (le_refl t) G _ onH out (fun v => f (v s)) mem
  have pull (u : V → E) (hu : u ∈ extendSpace g Y) :
      (fun v => u (Rect.embed (V := X) s v)) ∈ extendSpace g (Y.map L) := by
    induction hu using Submodule.span_induction with
    | mem y h =>
      obtain ⟨z, rfl⟩ := h
      exact Submodule.subset_span ⟨⟨L z.val, z.val, z.property, rfl⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  simpa only [Rect.embed, Function.update_self] using pull _ inside

#check uniform_factors
#print axioms uniform_factors
end SliceCore.Block.Rectangular

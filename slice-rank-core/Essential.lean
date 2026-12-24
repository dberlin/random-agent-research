module

public import FactorRows
public import SingletonWitness
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I J F : Type} [Field F] [Fintype I] [Fintype J] {X : I → Type}

/-- A distinguished slice is essential if the remaining prescribed list alone cannot work.
Its partner need not split into smaller blocks. -/
def Essential (T : J → (∀ i, X i) → F) (s : I) (q : ℕ) (f : X s → F) : Prop :=
  ∃ (c : J → F) (l : ℕ) (_ : l < q) (p : Fin l → Pattern I) (H : (∀ i, X i) → F),
    (∀ x y, (∀ i, i ≠ s → x i = y i) → H x = H y) ∧
    Realizes (fun x => (∑ j, c j * T j x) - f (x s) * H x) p ∧
    ¬ Realizes (fun x => ∑ j, c j * T j x) p

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- One space for all mixtures, partner functions, and lists, including crossing cuts. -/
theorem essential_span (T : J → (∀ i, X i) → F) (s : I) (q : ℕ) (hq : 0 < q) :
    Module.finrank F (Submodule.span F {f | Essential T s q f}) ≤
      Fintype.card J * cost q (Fintype.card I - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨b, sub, spans, li⟩ := exists_linearIndependent F {f | Essential T s (t+1) f}
  let _ : Finite b := li.finite
  let _ : Fintype b := Fintype.ofFinite b
  rw [← spans, ← (show Set.range ((↑) : b → X s → F) = b from Subtype.range_coe),
    finrank_span_eq_card li]
  let V := ∀ i, X i
  let f : b → V → F := fun z v => z.val (v s)
  have ind : LinearIndependent F f := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp li a
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, f, Rect.embed,
      Function.update_self] using congrFun ha (Rect.embed (V := X) s x)
  apply factor_cap (fun j => Rect.pad (T j)) s t b f ind
  intro z
  obtain ⟨c, l, len, p, H, dep, other, essential⟩ := sub z.property
  have wit := singleton_witness (p := p) (Nat.le_of_lt_succ len)
    (U := Rect.pad (fun x => ∑ j, c j * T j x)) (f := f z) (s := s) (H := Rect.pad H)
  refine ⟨c, ?_⟩
  suffices ∃ G : System (Finset.univ.erase s) V F t, Rect.pad H ∉ G.space ∧
      ∀ v, rows s (Rect.pad (fun x => ∑ j, c j * T j x)) v - f z v • Rect.pad H ∈ G.space by
    obtain ⟨G, out, mem⟩ := this
    exact ⟨G, Rect.pad H, out, mem⟩
  apply wit
  · intro x y e
    exact dep _ _ fun i hi => congrFun (e i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)) i
  · exact other.pull (Y := fun _ => V) fun i w => w i
  · intro h
    have hp : Realizes (X := fun _ => V)
        (Rect.pad (fun x => ∑ j, c j * T j x)) p := h
    apply essential
    simpa only [Rect.pad, Rect.embed, Function.update_self] using
      hp.pull (Y := X) (Rect.embed (V := X))

#check essential_span
#print axioms essential_span
end SliceCore.Block.Rectangular

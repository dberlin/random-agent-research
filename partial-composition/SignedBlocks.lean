module

public import SignedDisjunction
public import DisjunctionDegree
public import WeightedReflect

@[expose] public section
namespace PartialComposition.Weighted
open scoped Classical

/-- Sign reversal commutes with forced completion, including at inputs
    with illegal blocks. No symmetry assumption on the outer map is needed. -/
theorem wildcard_reflect {I : Type} [Fintype I] {J : I → Type} (f : Promise (Cube I))
    (g : ∀ i, Promise (Cube (J i))) :
    wildcard (reflectInput f) g = wildcard f (fun i => reflectOutput (g i)) := by
  funext x
  have force (b : Bool) : (∀ z, agrees g x z → reflectInput f z = some b) ↔
      ∀ z, agrees (fun i => reflectOutput (g i)) x z → f z = some b := by
    constructor
    · intro h z hz
      have a : agrees g x (fun i => !(z i)) := by
        intro i v hv
        have t := hz i (!v) (by simp [reflectOutput,hv])
        simp only [t,Bool.not_not]
      simpa only [reflectInput,Bool.not_not] using h _ a
    · intro h z hz
      apply h (fun i => !(z i))
      intro i v hv
      change Bool.not (z i) = v
      change (g i (x i)).map Bool.not = some v at hv
      cases e : g i (x i) with
      | none => simp [e] at hv
      | some a =>
        rw [hz i a e]
        rw [e,Option.map_some] at hv
        exact Option.some.inj hv
  unfold wildcard
  split
  · rename_i left
    have h := (force left.choose).mp left.choose_spec
    split
    · rename_i right
      let z (i : I) := (reflectOutput (g i) (x i)).getD false
      have hz : agrees (fun i => reflectOutput (g i)) x z := by
        intro i v hv
        change reflectOutput (g i) (x i) = some v at hv
        unfold z
        rw [hv]
        rfl
      exact (h z hz).symm.trans (right.choose_spec z hz)
    · rename_i right
      exact (right ⟨_,h⟩).elim
  · rename_i left
    split
    · rename_i right
      exact (left ⟨_,(force right.choose).mpr right.choose_spec⟩).elim
    · rfl

end PartialComposition.Weighted

namespace PartialComposition.Unbounded.TotalOr
open Weighted
open scoped Classical

/-- Euclidean composition price for OR negative precisely at weight zero,
    with no ordering or equality assumption on the physical block widths. -/
theorem signed_euclidean {n : ℕ} {J : Fin n → Type} [∀ i, Fintype (J i)]
    (g : ∀ i, Promise (Cube (J i))) (both : ∀ i, Nonconstant (g i)) :
    let L := Real.sqrt (∑ i, (bdeg (g i):ℝ)^2)
    L ≤ 192 * 3^12 * (degree (blocks J) (composition (signed n) g) : ℝ) ∧
      degree (blocks J) (composition (signed n) g) ≤ degree (blocks J) (wildcard (signed n) g) ∧
      (degree (blocks J) (wildcard (signed n) g):ℝ) ≤ 56700*L := by
  let r := fun i => reflectOutput (g i)
  have hr (i) : Nonconstant (r i) := by
    intro b
    obtain ⟨x,hx⟩ := both i (!b)
    exact ⟨x,by simp [r,reflectOutput,hx]⟩
  have undo : (fun i => reflectOutput (r i)) = g := by
    funext i x
    unfold r reflectOutput
    cases g i x <;> simp
  have ordinary : composition (signed n) g = composition (problem n) r := by
    have h := composition_reflect (problem n) r
    rw [undo] at h
    exact h
  have forced : wildcard (signed n) g = wildcard (problem n) r :=
    wildcard_reflect (problem n) g
  rw [ordinary,forced]
  have eq (i) : bdeg (r i) = bdeg (g i) := bdeg_reflectOutput _
  simpa only [eq] using euclidean_degree r hr

end PartialComposition.Unbounded.TotalOr

module

public import Block

@[expose] public section
namespace Noise
noncomputable section
open Finset
open scoped Classical

namespace Exact

variable {X : Type} (H : Family X) (K : ℕ)

/-- The extra `none` state (outside `Code`) records that the block is already too far. -/
abbrev Code := ↥H × (Fin K → Option X)

def fits (A : Finset X) (f : X → Bool) : Prop := ∃ h ∈ H, dist A f h ≤ K

variable {H K}

def decode (c : Code H K) (x : X) : Bool :=
  if ∃ i, c.2 i = some x then !(c.1.val x) else c.1.val x

theorem encode {A : Finset X} {f : X → Bool} (hf : fits H K A f) :
    ∃ c : Code H K, ∀ x ∈ A, decode c x = f x := by
  obtain ⟨h, hh, hK⟩ := hf
  let D := A.filter fun x => f x ≠ h x
  have hc : Fintype.card ↥D ≤ Fintype.card (Fin K) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hK
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let slots := fun i => (Function.partialInv e i).map Subtype.val
  have mem (x : X) : (∃ i, slots i = some x) ↔ x ∈ D := by
    constructor
    · rintro ⟨i, hi⟩
      unfold slots at hi
      cases he : Function.partialInv e i with
      | none => simp [he] at hi
      | some y =>
        have hy : y.val = x := by simpa [he] using hi
        exact hy ▸ y.property
    · intro hx
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simp [slots, Function.partialInv_left e.injective]
  refine ⟨(⟨h, hh⟩, slots), fun x hx => ?_⟩
  simp only [decode, mem, D, mem_filter, hx, true_and]
  cases f x <;> cases h x <;> decide

def good (A : Finset X) (f : X → Bool) : Option (Code H K) → Prop
  | none => ¬ fits H K A f
  | some c => fits H K A f ∧ ∀ x ∈ A, decode c x = f x

variable (H K)

def pack (A : Finset X) (r : X → Bool) : Option (Code H K) :=
  if hr : fits H K A r then some (encode hr).choose else none

theorem pack_good (A : Finset X) (r f : X → Bool) (hr : ∀ x ∈ A, r x = f x) :
    good A f (pack H K A r) := by
  have hdist (h : X → Bool) : dist A r h = dist A f h := by
    unfold dist
    rw [filter_congr (p := fun x => r x ≠ h x) (q := fun x => f x ≠ h x)
      (fun x hx => by rw [hr x hx])]
  have he : fits H K A r ↔ fits H K A f := by simp only [fits, hdist]
  unfold pack
  split
  · rename_i hf
    exact ⟨he.mp hf, fun x hx => ((encode hf).choose_spec x hx).trans (hr x hx)⟩
  · rename_i hf
    exact mt he.mpr hf

def combine (A B : Finset X) : Option (Code H K) → Option (Code H K) → Option (Code H K)
  | some u, some v => pack H K (A ∪ B) (fun x => if x ∈ A then decode u x else decode v x)
  | _, _ => none

variable {H K}

theorem fits_mono {A B : Finset X} {f : X → Bool} (hab : A ⊆ B) :
    fits H K B f → fits H K A f := by
  rintro ⟨h, hh, hf⟩
  exact ⟨h, hh, (card_le_card (filter_subset_filter _ hab)).trans hf⟩

theorem combine_good (A B : Finset X) (f : X → Bool) (u v : Option (Code H K))
    (hu : good A f u) (hv : good B f v) : good (A ∪ B) f (combine H K A B u v) := by
  cases u with
  | none => exact mt (fits_mono subset_union_left) hu
  | some u =>
    cases v with
    | none => exact mt (fits_mono subset_union_right) hv
    | some v =>
      apply pack_good
      intro x hx
      split
      · exact hu.2 x ‹_›
      · exact hv.2 x ((mem_union.mp hx).resolve_left ‹_›)

theorem size [Fintype X] {n p : ℕ} (hX : Fintype.card X ≤ 2^n) (hH : H.card ≤ 2^p) :
    Fintype.card (Option (Code H K)) ≤ 2^(p+(n+1)*K+1) := by
  have hx : Fintype.card X + 1 ≤ 2^(n+1) := by
    have : 1 ≤ 2^n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin, Nat.pow_succ]
  have h : H.card * (Fintype.card X + 1)^K ≤ 2^(p+(n+1)*K) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul hH (Nat.pow_le_pow_left hx _)
  have : 1 ≤ 2^(p+(n+1)*K) := Nat.one_le_two_pow
  omega

end Exact

/-- Exact summaries are valid at every positive gap. They cost one hypothesis,
`K` optional exception addresses and a failure flag. -/
def exactBlock {X : Type} [Fintype X] {H : Family X} {n K g p : ℕ}
    (hX : Fintype.card X ≤ 2^n) (hH : H.card ≤ 2^p) (hg : 0 < g) :
    Block H n K g (p+(n+1)*K+1) where
  State := Option (Exact.Code H K)
  finite := inferInstance
  bound := Exact.size hX hH
  good _ := Exact.good
  leaf x v := Exact.pack H K {x} (fun _ => v)
  merge _ := Exact.combine H K
  report := Option.isSome
  init x f := Exact.pack_good H K {x} _ f (by simp)
  combine _ A B f u v _ _ := Exact.combine_good A B f u v
  finish f u hu := by
    cases u with
    | none => exact ⟨fun hn => absurd hn hu, fun _ => rfl⟩
    | some c =>
      refine ⟨fun _ => rfl, fun hf => ?_⟩
      obtain ⟨h, hh, hk⟩ := hu.1
      have := hf h hh
      omega

end
end Noise

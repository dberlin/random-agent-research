import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace LinearAvoid
open Finset
variable {X Y K : Type} [DecidableEq X] [DecidableEq K]

/-- `D` and `C` contain the baseline decoder and comparison queries. `stable`
expresses transcript invariance for a single changed row. `sound` expresses
correct decoding whenever fewer than R rivals precede the designated key. -/
theorem probe_bound (A : Finset X) (S : Finset K) (g : X → Y) (k : K)
    (decode : (X → Y) → K → Y) (before : (X → Y) → K → Finset K)
    (D : Finset X) (C : K → Finset X) (R q : ℕ)
    (stable : ∀ (x : X) (f : X → Y), x ∉ D → (∀ i, i ≠ x → f i = g i) →
      decode f k = decode g k ∧ ∀ u ∈ S, x ∉ C u → (u ∈ before f k ↔ u ∈ before g k))
    (least : before g k = ∅) (rivals : ∀ f, before f k ⊆ S.erase k)
    (sound : ∀ f, (before f k).card < R → decode f k ∉ Set.range f)
    (cost : ∀ u ∈ S.erase k, (C u).card ≤ q) :
    (A \ D).card * R ≤ (S.erase k).card * q := by
  have many (x : X) (hx : x ∈ A \ D) : R ≤ ∑ u ∈ S.erase k, if x ∈ C u then 1 else 0 := by
    let f : X → Y := fun i => if i = x then decode g k else g i
    obtain ⟨hd,hc⟩ := stable x f (mem_sdiff.mp hx).2 (fun i hi => ite_eq_right hi)
    have hr : R ≤ (before f k).card := by
      by_contra! small
      exact sound f small ⟨x, by rw [hd]; exact ite_eq_left rfl⟩
    rw [sum_boole]
    apply hr.trans (card_le_card ?_)
    intro u hu
    have hs := rivals f hu
    refine mem_filter.mpr ⟨hs, ?_⟩
    by_contra h
    have bad := (hc u (mem_of_mem_erase hs) h).mp hu
    simp [least] at bad
  calc
    _ = ∑ _x ∈ A \ D, R := by simp
    _ ≤ ∑ x ∈ A \ D, ∑ u ∈ S.erase k, if x ∈ C u then 1 else 0 := sum_le_sum many
    _ = ∑ u ∈ S.erase k, ∑ x ∈ A \ D, if x ∈ C u then 1 else 0 := sum_comm
    _ ≤ ∑ _u ∈ S.erase k, q := by
      apply sum_le_sum
      intro u hu
      rw [sum_boole]
      exact (card_le_card (show {x ∈ A \ D | x ∈ C u} ⊆ C u from fun _ hx =>
        (mem_filter.mp hx).2)).trans (cost u hu)
    _ = _ := by simp

#print axioms probe_bound
end LinearAvoid

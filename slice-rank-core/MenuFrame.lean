module

public import Menu
import Mathlib.Data.Fin.SuccPred

@[expose] public section
noncomputable section
namespace SliceCore.Menu
open Finset Classical

variable {r b : ℕ} {J V : Type}

private def axis (M : Menu r b J V) : Label r J V → Fin (r+1)
  | (i, .inl _) => i.castSucc
  | (_, .inr v) => M.graph.part v

private def eligible : Label r J V → Prop
  | (_, .inl _) => False
  | (_, .inr _) => True

private lemma row_cast (e : Fin r → J) (i : Fin r) :
    Guard.complete (row (V := V) e) i.castSucc = x i (e i) := by
  simp [Guard.complete, row, x, i.isLt]

private lemma row_last (e : Fin r → J) :
    Guard.complete (row (V := V) e) (Fin.last r) = w e := by
  simp [Guard.complete, row, w]

private lemma link_last (M : Menu r b J V) (i : Fin r) (j : J) :
    linkRow M i j (Fin.last r) = some (i, .inr (M.mark j)) := by
  simp [linkRow, ne_of_gt i.castSucc_lt_last]

variable [Fintype J] [Fintype V]

private lemma charge_w (e : Fin r → J) : Guard.charge eligible (w (V := V) e) = w e := by
  have hn : ¬∃ u, eligible u ∧ ∃ i, row (V := V) e i = some u := by
    rintro ⟨u, hu, i, hi⟩
    unfold row at hi
    split at hi
    · cases hi; exact hu
    · contradiction
  simp [Guard.charge, w, hn]

private def outerGraph (M : Menu r b J V) : Support (Fin (r+1)) (Outer r J V) where
  part := Guard.part (axis M)
  edges := univ.filter (Edge M)
  placed := by
    intro a ha t
    cases (mem_filter.mp ha).2 with
    | prim e =>
      induction t using Fin.lastCases with
      | last => rw [row_last]; rfl
      | cast i => rw [row_cast]; rfl
    | link i j =>
      by_cases h : t = i.castSucc
      · subst t; simp [Guard.complete, linkRow, Guard.part, axis]
      · by_cases hl : t = Fin.last r
        · subst t; simp [Guard.complete, link_last, Guard.part, axis, M.last]
        · simp [Guard.complete, linkRow, h, hl, Guard.part]
    | inner i a hin => exact M.graph.placed a hin t

private lemma mem_outer {M : Menu r b J V} {a : Fin (r+1) → Outer r J V} :
    a ∈ (outerGraph M).edges ↔ Edge M a := by
  simp [outerGraph]

private lemma covers_paid (M : Menu r b J V) {C : Finset (Outer r J V)}
    (h : Paid M C) : (outerGraph M).Covers C := by
  intro edge hEdge
  cases mem_outer.mp hEdge with
  | prim e =>
    rcases h.prim e with ⟨i, hi⟩ | hw
    · exact ⟨i.castSucc, by rwa [row_cast]⟩
    · exact ⟨Fin.last r, by rwa [row_last]⟩
  | link i j =>
    rcases h.link i j with hx | hy
    · exact ⟨i.castSucc, by simpa [Guard.complete, linkRow, x] using hx⟩
    · exact ⟨Fin.last r, by simpa [Guard.complete, link_last, y] using hy⟩
  | inner i a ha => exact h.inner i a ha

private lemma paid_image (M : Menu r b J V) {C : Finset (Outer r J V)}
    (hc : (outerGraph M).Covers C) : Paid M (C.image (Guard.charge eligible)) := by
  have hit {a : Fin (r+1) → Outer r J V} (h : Edge M a) : ∃ t, a t ∈ C :=
    hc _ (mem_outer.mpr h)
  constructor
  · intro e
    obtain ⟨t, ht⟩ := hit (.prim e)
    have hm := mem_image_of_mem (Guard.charge eligible) ht
    induction t using Fin.lastCases with
    | last => right; simpa only [row_last, charge_w] using hm
    | cast i => left; exact ⟨i, by simpa only [row_cast, x, Guard.charge] using hm⟩
  · intro i j
    obtain ⟨z, ⟨t, ht⟩, hz⟩ := Guard.paid (E := eligible)
      ⟨(i, .inr (M.mark j)), trivial, Fin.last r, link_last M i j⟩ (hit (.link i j))
    unfold linkRow at ht
    split at ht
    · cases ht; exact .inl hz
    · split at ht
      · cases ht; exact .inr hz
      · contradiction
  · intro i a ha
    obtain ⟨t, ht⟩ := hit (.inner i a ha)
    exact ⟨t, mem_image_of_mem (Guard.charge eligible) ht⟩

theorem frame_exists (M : Menu r b J V)
    (ord : ∃ z : Outer r J V → ℤ, ∀ a, Edge M a → ∀ c, Edge M c → a ≠ c →
      ∃ i, z (a i) < z (c i)) :
    ∃ G : Support (Fin (r+1)) (Outer r J V), G.Ordered ∧
      (∀ e : Fin r → J, G.part (w e) = Fin.last r) ∧
      (∀ C, Paid M C → G.Covers C) ∧
      ∀ C, G.Covers C → ∃ D : Finset (Outer r J V), Paid M D ∧ D.card ≤ C.card ∧
        ∃ f : Outer r J V → Outer r J V, D = C.image f ∧ ∀ e : Fin r → J, f (w e) = w e := by
  refine ⟨outerGraph M, ?_, fun _ => rfl, fun _ => covers_paid M, ?_⟩
  · simpa only [Support.Ordered, mem_outer] using ord
  · intro C hc
    exact ⟨_, paid_image M hc, card_image_le, Guard.charge eligible, rfl, charge_w⟩

#print axioms frame_exists
end SliceCore.Menu

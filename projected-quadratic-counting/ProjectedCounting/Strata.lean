import ProjectedCounting.ActiveSpans

/-! Recover exact strata from containment counts on any finite subposet.
The inversion takes only the candidate list and the containment-count function.
No order on incomparable candidates or enumeration of visible inputs is needed. -/

namespace ProjectedCounting

section Inversion

variable {P : Type*} [DecidableEq P]

/-- Materialize one round as key-value pairs so a lookup does not recursively
recompute its entry. A key outside the table returns zero. -/
private def tabulate (C : Finset P) (g : P → ℕ) : P → ℕ :=
  let rows := C.image fun t => (t, g t)
  fun s => ∑ row ∈ rows, if row.1 = s then row.2 else 0

private theorem tabulate_apply (C : Finset P) (g : P → ℕ) {s : P} (hs : s ∈ C) :
    tabulate C g s = g s := by
  unfold tabulate
  rw [Finset.sum_image (fun _ _ _ _ he => congrArg Prod.fst he)]
  simp [hs]

variable [PartialOrder P] [DecidableLT P]

/-- Round `n+1` evaluates precisely the entries with `n` strict supersets in `C`.
Each containment count is requested in just one round. -/
private def invertRounds (C : Finset P) (f : P → ℕ) : ℕ → P → ℕ
  | 0 => fun _ => 0
  | n + 1 =>
    let prev := invertRounds C f n
    tabulate C fun s =>
      let above := C.filter (s < ·)
      if above.card = n then f s - ∑ t ∈ above, prev t else prev s

/-- Finite upper-set inversion by subtraction, with no recursion on the poset. -/
def invert (C : Finset P) (f : P → ℕ) : P → ℕ := invertRounds C f C.card

omit [DecidableEq P] in
private theorem fewer_above (C : Finset P) {s t : P} (ht : t ∈ C) (hst : s < t) :
    (C.filter (t < ·)).card < (C.filter (s < ·)).card := by
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨huC, htu⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huC, hst.trans htu⟩
  · intro h
    exact lt_irrefl t (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨ht, hst⟩))).2

variable [DecidableLE P]

/-- Upper-set sums determine the exact value at every candidate, including
candidates whose exact stratum is empty. -/
theorem invert_of_upperSums (C : Finset P) (f g : P → ℕ)
    (hf : ∀ s ∈ C, f s = ∑ t ∈ C with s ≤ t, g t) {s : P} (hs : s ∈ C) :
    invert C f s = g s := by
  have round (n : ℕ) : ∀ s ∈ C, (C.filter (s < ·)).card < n → invertRounds C f n s = g s := by
    induction n with
    | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro u hu hlt
      rw [invertRounds, tabulate_apply C _ hu]
      dsimp only
      split
      next h =>
        have he : (∑ t ∈ C with u < t, invertRounds C f n t) = ∑ t ∈ C with u < t, g t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          obtain ⟨htC, hut⟩ := Finset.mem_filter.mp ht
          exact ih t htC (h ▸ fewer_above C htC hut)
        have hfilt : C.filter (u ≤ ·) = insert u (C.filter (u < ·)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨ht, hut⟩
            exact hut.eq_or_lt.imp Eq.symm (fun hlt' => ⟨ht, hlt'⟩)
          · rintro (rfl | ⟨ht, hlt'⟩)
            · exact ⟨hu, le_rfl⟩
            · exact ⟨ht, hlt'.le⟩
        rw [he, hf u hu, hfilt, Finset.sum_insert (by simp), Nat.add_sub_cancel]
      next h => exact ih u hu (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) h)
  apply round C.card s hs
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h =>
    lt_irrefl s (Finset.mem_filter.mp (h hs)).2⟩

end Inversion

open scoped Classical

variable {L B X : Type*} [AddCommGroup L] [Module (ZMod 2) L]
  [AddCommGroup B] [Module (ZMod 2) B] [FiniteDimensional (ZMod 2) L]

/-- `xs` may in particular be the inputs at a fixed value of the constant terms.
The left hand side uses only graph containment queries; the right hand side is
the exact histogram entry for the compressed active span. -/
theorem invert_graphCounts (D : Finset (L × B)) (k : ℕ) (hk : Module.finrank (ZMod 2) L ≤ k)
    (xs : Finset X) (a : X → L →ₗ[ZMod 2] B)
    {S : Submodule (ZMod 2) (L × B)} (hS : S ∈ candidates D k) :
    invert (candidates D k) (fun T => (xs.filter fun x => T ≤ (a x).graph).card) S =
      (xs.filter fun x => activeSpan D (a x) = S).card := by
  refine invert_of_upperSums (candidates D k) _
    (fun T => (xs.filter fun x => activeSpan D (a x) = T).card) ?_ hS
  intro T hT
  rw [Finset.sum_card_fiberwise_eq_card_filter xs _ (fun x => activeSpan D (a x))]
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  rw [Finset.mem_filter, le_activeSpan_iff hT]
  exact ⟨fun hx => ⟨activeSpan_mem_candidates D (a x) hk, hx⟩, And.right⟩

/-- Sum any selection of the recovered strata, without assuming the selected
candidates actually occur. -/
theorem invert_graphCounts_filter (D : Finset (L × B)) (k : ℕ) (hk : Module.finrank (ZMod 2) L ≤ k)
    (xs : Finset X) (a : X → L →ₗ[ZMod 2] B)
    (accept : Submodule (ZMod 2) (L × B) → Prop) [DecidablePred accept] :
    (∑ S ∈ candidates D k with accept S,
      invert (candidates D k) (fun T => (xs.filter fun x => T ≤ (a x).graph).card) S) =
        (xs.filter fun x => accept (activeSpan D (a x))).card := by
  calc
    _ = ∑ S ∈ candidates D k with accept S, (xs.filter fun x => activeSpan D (a x) = S).card :=
      Finset.sum_congr rfl fun _ hS => invert_graphCounts D k hk xs a (Finset.mem_filter.mp hS).1
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter xs _ (fun x => activeSpan D (a x))]
      congr 1
      refine Finset.filter_congr fun x _ => ?_
      rw [Finset.mem_filter, and_iff_right (activeSpan_mem_candidates D (a x) hk)]

end ProjectedCounting

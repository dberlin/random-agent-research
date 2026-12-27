module

public import Wires4
public import Wires5

/-!
# Theorem 2: live wires at a restriction with small loads

For arbitrary nonnegative prices: if every unexposed bit has load less than
one, each bottom wire out of a live gate has price less than one, and these
prices sum to at most the number of free bits (paper, Lemma 4, second item).
Also: without live gates there are no known pins.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

variable {b B d : ℕ}

namespace Thm2

/-- The bottom wires out of live gates. -/
noncomputable def liveWires (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B)) :
    Finset (PinIx C) :=
  univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s

theorem mem_liveWires {C : Circuit b B d} {π : PA b B} {R : Finset (Fin B)} {e : PinIx C} :
    e ∈ liveWires C π R ↔ ∃ s ∈ liveGates C π R, e.src = some s := by
  unfold liveWires
  simp

/-- A live wire has price less than one. -/
theorem price_lt_one (C : Circuit b B d) (price : PinIx C → ℝ) (hp : ∀ e, 0 ≤ price e)
    (π : PA b B) (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) price π i j < 1)
    {e : PinIx C} (he : e ∈ liveWires C π R) : price e < 1 := by
  obtain ⟨s, hs, hsrc⟩ := mem_liveWires.1 he
  obtain ⟨hsv, ij, hij, ht⟩ := Wires4.live_wire C π R hs hsrc
  have h3 : price e ≤ load (wireKills C) price π ij.1 ij.2 := by
    unfold load
    exact Finset.single_le_sum (f := price) (fun x _ => hp x)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsv, ht⟩)
  have h4 := hload ij.1 ij.2 (Finset.mem_filter.1 hij).2.2
  linarith

/-- The prices of the live wires sum to at most the number of free bits. -/
theorem live_sum_le (C : Circuit b B d) (price : PinIx C → ℝ) (hp : ∀ e, 0 ≤ price e)
    (π : PA b B) (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) price π i j < 1) :
    ∑ e ∈ liveWires C π R, price e ≤ ((freeBits π R).card : ℝ) := by
  have hnn : ∀ (e : PinIx C) (ij : Fin B × Fin b),
      0 ≤ (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
        price e else 0) := by
    intro e ij
    split_ifs
    · exact hp e
    · exact le_rfl
  calc ∑ e ∈ liveWires C π R, price e
      ≤ ∑ e ∈ liveWires C π R, ∑ ij ∈ freeBits π R,
          (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
            price e else 0) := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨s, hs, hsrc⟩ := mem_liveWires.1 he
        obtain ⟨hsv, ij, hij, ht⟩ := Wires4.live_wire C π R hs hsrc
        have h := Finset.single_le_sum
          (f := fun ij : Fin B × Fin b =>
            if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price e else 0)
          (fun ij _ => hnn e ij) hij
        simpa [hsv, ht] using h
    _ ≤ ∑ e : PinIx C, ∑ ij ∈ freeBits π R,
          (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
            price e else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ => Finset.sum_nonneg fun ij _ => hnn e ij
    _ = ∑ ij ∈ freeBits π R, ∑ e : PinIx C,
          (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
            price e else 0) := Finset.sum_comm
    _ = ∑ ij ∈ freeBits π R, load (wireKills C) price π ij.1 ij.2 := by
        simp only [load, Finset.sum_filter]
    _ ≤ ∑ _ij ∈ freeBits π R, (1 : ℝ) :=
        Finset.sum_le_sum fun ij hij => (hload ij.1 ij.2 (Finset.mem_filter.1 hij).2.2).le
    _ = ((freeBits π R).card : ℝ) := by simp

/-- Every live gate has a bottom wire. -/
theorem exists_wire_of_live (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B)) {s : ℕ}
    (hs : s ∈ liveGates C π R) : ∃ e : PinIx C, e ∈ liveWires C π R ∧ e.src = some s := by
  have hs' := hs
  unfold liveGates at hs'
  obtain ⟨-, ⟨e, he⟩, -⟩ := Finset.mem_filter.1 hs'
  exact ⟨e, mem_liveWires.2 ⟨s, hs, he⟩, he⟩

/-- Without live gates nothing is known. -/
theorem knownSrc_empty (C : Circuit b B d) (Hub : ℕ → Finset ℕ) :
    ∀ j l i, knownSrc C ∅ Hub j l i = false
  | 0, _, _ => rfl
  | j + 1, l, i => by
    rcases lt_trichotomy l j with h | h | h
    · rw [CubeCount.knownSrc_succ_of_lt C ∅ Hub h]
      exact knownSrc_empty C Hub j l i
    · subst h
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0
        rw [CubeCount.knownSrc_succ_zero]
        simp
      · rw [CubeCount.knownSrc_succ_self C ∅ Hub (by omega)]
        have : (C.upper l i).pins.any (Pin.known (knownSrc C ∅ Hub l)) = false := by
          rw [List.any_eq_false]
          intro p _
          cases p with
          | const v => simp [Pin.known]
          | wire l' g n => simp [Pin.known, knownSrc_empty C Hub l l' g]
        simp [this]
    · exact CubeCount.knownSrc_of_le C ∅ Hub (by omega) i

theorem knownTotal_empty (C : Circuit b B d) (Hub : ℕ → Finset ℕ) :
    knownTotal C ∅ Hub = 0 := by
  unfold knownTotal knownPins
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p _
  cases p with
  | const v => simp [Pin.known]
  | wire l' g n => simp [Pin.known, knownSrc_empty C Hub j l' g]

end Thm2

end SelectiveLookup

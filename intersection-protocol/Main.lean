import Phase

/-!
# The main theorem

* `phase_count`: by induction on the number `r` of phases still allowed: if `d ≤ 2 ^ B` and
  `d · 7^r < 4 · 8^r`, the rectangle costs at most `5 B r + 6` bits (a phase multiplies `d` by at
  most `7/8`; once `d ≤ 3` the trivial protocol costs at most `6` bits).
* `main`: with `b = ⌈log₂ d⌉`, the rectangle costs at most `30 b² + 6` bits.
* `main_protocol`: the same statement for protocol trees.
* `lower`: conversely every protocol needs at least `log₂ d` bits.
-/

namespace IntersectionProtocol

open Finset

variable {α : Type*} [DecidableEq α]

theorem phase_count (B : ℕ) : ∀ (r : ℕ) (X Y : Finset (Finset α)),
    (patterns X Y).card ≤ 2 ^ B → (patterns X Y).card * 7 ^ r < 4 * 8 ^ r →
    Solvable (5 * B * r + 6) X Y := by
  intro r
  induction r with
  | zero =>
    intro X Y _ h
    simp only [pow_zero, mul_one] at h
    exact (solvable_two_mul X Y).mono_cost (by omega)
  | succ r ih =>
    intro X Y hPB h
    by_cases hd : (patterns X Y).card ≤ 3
    · exact (solvable_two_mul X Y).mono_cost (by omega)
    · have := phase X Y B (5 * B * r + 6) (by omega) hPB (fun X' Y' h' => by
        refine ih X' Y' (by omega) ?_
        have h1 : 8 * ((patterns X' Y').card * 7 ^ r) ≤ (patterns X Y).card * 7 ^ (r + 1) := by
          calc 8 * ((patterns X' Y').card * 7 ^ r)
              = (8 * (patterns X' Y').card) * 7 ^ r := by ring
            _ ≤ (7 * (patterns X Y).card) * 7 ^ r := Nat.mul_le_mul_right _ h'
            _ = (patterns X Y).card * 7 ^ (r + 1) := by ring
        have h2 : (4 : ℕ) * 8 ^ (r + 1) = 8 * (4 * 8 ^ r) := by ring
        omega)
      exact this.mono_cost (by ring_nf; omega)

/-- **Main theorem.** Both players can learn `x ∩ y` with at most `30 b² + 6` bits, where
`b = ⌈log₂ d⌉` and `d` is the number of possible answers. -/
theorem main (X Y : Finset (Finset α)) :
    Solvable (30 * (Nat.clog 2 (patterns X Y).card) ^ 2 + 6) X Y := by
  set B := Nat.clog 2 (patterns X Y).card with hBdef
  have hB : (patterns X Y).card ≤ 2 ^ B := Nat.le_pow_clog one_lt_two _
  have h : (patterns X Y).card * 7 ^ (6 * B) < 4 * 8 ^ (6 * B) := by
    calc (patterns X Y).card * 7 ^ (6 * B) ≤ 2 ^ B * 7 ^ (6 * B) := Nat.mul_le_mul_right _ hB
      _ = (2 * 7 ^ 6) ^ B := by rw [mul_pow, pow_mul]
      _ ≤ (8 ^ 6) ^ B := Nat.pow_le_pow_left (by norm_num) B
      _ < 4 * 8 ^ (6 * B) := by
          rw [pow_mul]
          have := pow_pos (show 0 < 8 ^ 6 by norm_num) B
          omega
  have := phase_count B (6 * B) X Y hB h
  exact this.mono_cost (le_of_eq (by ring))

/-- The main theorem for protocol trees. -/
theorem main_protocol (X Y : Finset (Finset α)) :
    ∃ t : Protocol α, t.depth ≤ 30 * (Nat.clog 2 (patterns X Y).card) ^ 2 + 6 ∧
      ∀ x ∈ X, ∀ y ∈ Y, t.eval x y = x ∩ y :=
  (solvable_iff_protocol _ X Y).1 (main X Y)

/-- The trivial lower bound: every protocol tree computing `x ∩ y` has depth at least `log₂ d`. -/
theorem lower (X Y : Finset (Finset α)) (t : Protocol α)
    (ht : ∀ x ∈ X, ∀ y ∈ Y, t.eval x y = x ∩ y) :
    (patterns X Y).card ≤ 2 ^ t.depth :=
  ((solvable_iff_protocol t.depth X Y).2 ⟨t, le_rfl, ht⟩).card_le_pow

end IntersectionProtocol

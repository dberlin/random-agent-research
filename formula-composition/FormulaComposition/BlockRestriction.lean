module

public import FormulaComposition.XorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Blocks

open Finset

variable {k s m u : ℕ}

/-- A group of input blocks to retain, in their new order. -/
abbrev Group (s k : ℕ) := Fin s ↪ Fin k

noncomputable def fill {X : Type} (e : Group s k) (y : Fin k → X) (x : Fin s → X)
    (p : Fin k) : X := by
  classical
  exact if h : ∃ j, e j = p then x h.choose else y p

@[simp] theorem fill_in {X : Type} (e : Group s k) (y : Fin k → X) (x : Fin s → X)
    (j : Fin s) : fill e y x (e j) = x j := by
  have h : ∃ i, e i = e j := ⟨j, rfl⟩
  rw [fill, dite_eq_left h, e.injective h.choose_spec]

theorem fill_out {X : Type} (e : Group s k) (y : Fin k → X) (x : Fin s → X)
    (p : Fin k) (h : ¬∃ j, e j = p) : fill e y x p = y p := by rw [fill, dite_eq_right h]

/-- Substitution never charges a variable outside the retained group. -/
noncomputable def restrict (e : Group s k) (y : Fin k → Bits u) :
    RawFormula (Coord k u) → RawFormula (Coord s u)
  | .const b => .const b
  | .var p => by
    classical
    exact if h : ∃ j, e j = p.1 then .var (h.choose, p.2) else .const (y p.1 p.2)
  | .not f => .not (restrict e y f)
  | .and f g => .and (restrict e y f) (restrict e y g)
  | .or f g => .or (restrict e y f) (restrict e y g)

theorem restrict_eval (e : Group s k) (y : Fin k → Bits u) (f : RawFormula (Coord k u))
    (x : Fin s → Bits u) : (restrict e y f).eval (flatten x) = f.eval (flatten (fill e y x)) := by
  induction f with
  | const => rfl
  | var p =>
    simp only [restrict, RawFormula.eval, flatten, fill]
    split <;> rfl
  | not f ih => simp only [restrict, RawFormula.eval, ih]
  | and f g ih jh | or f g ih jh => simp only [restrict, RawFormula.eval, ih, jh]

def part (E : Fin m × Fin s ↪ Fin k) (i : Fin m) : Group s k :=
  ⟨fun j => E (i, j), fun _ _ h => (Prod.mk.inj (E.injective h)).2⟩

theorem sum_restrict (E : Fin m × Fin s ↪ Fin k) (y : Fin m → Fin k → Bits u)
    (f : RawFormula (Coord k u)) :
    ∑ i, (restrict (part E i) (y i) f).leaves ≤ f.leaves := by
  classical
  induction f with
  | const => simp [restrict, RawFormula.leaves]
  | var p =>
    by_cases h : ∃ i j, E (i, j) = p.1
    · obtain ⟨i, j, hij⟩ := h
      rw [sum_eq_single i]
      · have hm : ∃ j, part E i j = p.1 := ⟨j, hij⟩
        simp [restrict, hm, RawFormula.leaves]
      · intro a _ ha
        have hn : ¬∃ b, part E a b = p.1 := by
          rintro ⟨b, hb⟩
          exact ha (Prod.mk.inj (E.injective ((show E (a, b) = p.1 from hb).trans hij.symm))).1
        simp [restrict, hn, RawFormula.leaves]
      · simp
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      intro i _
      have hn : ¬∃ j, part E i j = p.1 := fun ⟨j, hj⟩ => h ⟨i, j, hj⟩
      simp [restrict, hn, RawFormula.leaves]
  | not f ih => simpa only [restrict, RawFormula.leaves] using ih
  | and f g ih jh | or f g ih jh =>
    simp only [restrict, RawFormula.leaves, sum_add_distrib]
    exact Nat.add_le_add ih jh

/-- Exact hardness, with a real threshold and free output complementation. -/
def Easy (R : Tables k (Bits u)) (L : ℝ) : Prop :=
  ∃ f : RawFormula (Coord k u), f.leaves ≤ L ∧ ∀ x, f.eval (flatten x) = xorValue R x

def Face (R : Tables k (Bits u)) (h : Bits k → Bool) (e : Group s k) : Prop :=
  ∃ (y : Fin k → Bits u) (b : Bool), ∀ x : Fin s → Bits u,
    h (fun p => R p (fill e y x p)) = xor b (xorValue (R ∘ e) x)

theorem easy_of_face {R : Tables k (Bits u)} {h : Bits k → Bool} {e : Group s k}
    (hf : Face R h e) (f : RawFormula (Coord k u))
    (he : ∀ x, f.eval (flatten x) = h (fun p => R p (x p))) :
    ∃ y, Easy (R ∘ e) (restrict e y f).leaves := by
  obtain ⟨y, b, hb⟩ := hf
  cases b with
  | false =>
    refine ⟨y, restrict e y f, le_rfl, fun x => ?_⟩
    simp only [restrict_eval, he, hb, Bool.false_xor]
  | true =>
    refine ⟨y, .not (restrict e y f), le_rfl, fun x => ?_⟩
    simp [RawFormula.eval, restrict_eval, he, hb]

/-- Simultaneous hardness on `I` disjoint parity restrictions charges their
sum, even when each restriction fixes the other variables differently. -/
theorem charge (E : Fin m × Fin s ↪ Fin k) {R : Tables k (Bits u)} {h : Bits k → Bool}
    (f : RawFormula (Coord k u)) (he : ∀ x, f.eval (flatten x) = h (fun p => R p (x p)))
    (I : Finset (Fin m)) {L : ℝ} (hI : I.Nonempty)
    (hh : ∀ i ∈ I, Face R h (part E i) ∧ ¬Easy (R ∘ part E i) L) :
    I.card * L < (f.leaves : ℝ) := by
  classical
  have h (i : Fin m) : ∃ y, i ∈ I → L < ((restrict (part E i) y f).leaves : ℝ) := by
    by_cases hi : i ∈ I
    · obtain ⟨y, g, hg, eg⟩ := easy_of_face (hh i hi).1 f he
      exact ⟨y, fun _ => lt_of_not_ge fun hle => (hh i hi).2 ⟨g, hg.trans hle, eg⟩⟩
    · exact ⟨fun _ _ => false, fun hm => (hi hm).elim⟩
  choose y hy using h
  calc
    _ = ∑ _i ∈ I, L := by simp
    _ < ∑ i ∈ I, ((restrict (part E i) (y i) f).leaves : ℝ) := sum_lt_sum_of_nonempty hI hy
    _ ≤ ∑ i, ((restrict (part E i) (y i) f).leaves : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast sum_restrict E y f

end FormulaComposition.Blocks

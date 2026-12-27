module
public import Ruler
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn

/-! The two-track language of Theorem 2 and its fooling family at one cut. -/

@[expose] public section
namespace QuantumSpaceGap

instance : Fintype Ruler.Symbol :=
  ⟨{.digit true, .digit false, .sep, .pad}, by
    intro x
    cases x with
    | digit b => cases b <;> simp
    | sep => simp
    | pad => simp⟩

namespace TwoTrack

/-- Upper track: a ruler symbol. Lower track: a bit, or `none` for padding. -/
abbrev Sym := Ruler.Symbol × Option Bool

/-- The logarithm of the palindrome length at input length `n`. -/
def ell (s : ℕ → ℕ) (C n : ℕ) : ℕ := min (Nat.log 2 n) (C * s n)

/-- The upper track is a valid ruler word; the lower track is a binary
palindrome of length `2 ^ ell` followed by padding only. -/
def Lang (s : ℕ → ℕ) (C : ℕ) : Set (List Sym) :=
  {w | Ruler.Valid (w.map Prod.fst) ∧ ∃ x : List Bool, x.length = 2 ^ ell s C w.length ∧
    x.reverse = x ∧ w.map Prod.snd = x.map some ++ List.replicate (w.length - x.length) none}

variable (u : List Ruler.Symbol) (h : ℕ)

/-- Lower track carrying `x`, then the reversal of `y`, then padding. -/
def lower (x y : Fin h → Bool) : List (Option Bool) :=
  (List.ofFn x).map some ++
    ((List.ofFn y).reverse.map some ++ List.replicate (u.length - 2 * h) none)

/-- The prefix carrying `x`. -/
def pre (x : Fin h → Bool) : List Sym := (u.take h).zip ((List.ofFn x).map some)

/-- The suffix carrying the reversal of `y` and the padding. -/
def suf (y : Fin h → Bool) : List Sym :=
  (u.drop h).zip ((List.ofFn y).reverse.map some ++ List.replicate (u.length - 2 * h) none)

variable {u h}

theorem pre_suf (le : 2 * h ≤ u.length) (x y : Fin h → Bool) :
    pre u h x ++ suf u h y = u.zip (lower u h x y) := by
  unfold pre suf lower
  rw [← List.zip_append (by simp; omega), List.take_append_drop]

theorem lower_length (le : 2 * h ≤ u.length) (x y : Fin h → Bool) :
    (lower u h x y).length = u.length := by
  simp [lower]
  omega

theorem word_length (le : 2 * h ≤ u.length) (x y : Fin h → Bool) :
    (pre u h x ++ suf u h y).length = u.length := by
  rw [pre_suf le, List.length_zip, lower_length le, min_self]

theorem word_fst (le : 2 * h ≤ u.length) (x y : Fin h → Bool) :
    (pre u h x ++ suf u h y).map Prod.fst = u := by
  rw [pre_suf le]
  exact List.map_fst_zip (by rw [lower_length le])

theorem word_snd (le : 2 * h ≤ u.length) (x y : Fin h → Bool) :
    (pre u h x ++ suf u h y).map Prod.snd = lower u h x y := by
  rw [pre_suf le]
  exact List.map_snd_zip (by rw [lower_length le])

/-- **Fooling family.** Over a valid upper track, the word with prefix `x`
and suffix `y` is in the language exactly when `x = y`. -/
theorem mem_iff (s : ℕ → ℕ) (C : ℕ) (valid : Ruler.Valid u) (le : 2 * h ≤ u.length)
    (hh : 2 * h = 2 ^ ell s C u.length) (x y : Fin h → Bool) :
    pre u h x ++ suf u h y ∈ Lang s C ↔ x = y := by
  change (Ruler.Valid _ ∧ ∃ x' : List Bool, _) ↔ _
  rw [word_fst le, word_snd le, word_length le]
  constructor
  · rintro ⟨_, x', len, pal, eq⟩
    rw [lower, ← List.append_assoc, ← List.map_append] at eq
    have e1 := (List.append_inj eq (by simp; omega)).1
    have e2 : List.ofFn x ++ (List.ofFn y).reverse = x' :=
      List.map_injective_iff.mpr (Option.some_injective _) e1
    rw [← e2, List.reverse_append, List.reverse_reverse] at pal
    have := (List.append_inj pal (by simp)).1
    exact (List.ofFn_injective this).symm
  · rintro rfl
    refine ⟨valid, List.ofFn x ++ (List.ofFn x).reverse, by simp; omega, by simp, ?_⟩
    rw [lower, ← List.append_assoc, ← List.map_append]
    congr 2
    simp
    omega

end TwoTrack
end QuantumSpaceGap

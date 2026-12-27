module

public import FormulaComposition.CountTrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Finset Function
open scoped Classical
noncomputable section

variable {k u d L n m : ℕ} {R : Tables k (Bits u)} {A B C : Piece k u} {δ p q v e : ℝ}

def ExceptRows (d : ℕ) (R : Tables k (Bits u)) (P : Piece k u) (J : Finset (Fin k)) :=
  ∀ i ∉ J, Pins d R P i

def joint (f : Option Rule) (A B : Piece k u) := f.elim A (fun g => bind g A B)

def Good (d L : ℕ) (v e : ℝ) (R : Tables k (Bits u)) :=
  ∀ n ≤ L, ∀ m ≤ L, ∀ (J K : Finset (Fin k)) (A B : Piece k u) (f : Option Rule),
    Can n A → Can m B → ExceptRows d R A J → ExceptRows d R B J →
    ExceptRows d R (joint f A B) K →
    2 * (k : ℝ) - J.card - K.card - 2 * e ≤ n * v + m * v

theorem Good.single (h : Good d L v e R) (hn : n ≤ L) (ha : Can n A)
    {J : Finset (Fin k)} (hp : ExceptRows d R A J) :
    (k : ℝ) - J.card - e ≤ n * v := by
  have hi := h n hn n hn J J A A none ha ha hp hp hp
  linarith

theorem Good.full (h : Good d L v e R) (hn : n ≤ L) (ha : Can n A)
    (hp : ∀ i, Pins d R A i) : (k : ℝ) - e ≤ n * v := by
  simpa using h.single hn ha (J := ∅) (fun i _ => hp i)

theorem Scale.mono (s : Scale u d δ p q) : δ ≤ p ∧ p ≤ q := by
  have h (a b : ℝ) (ha : 0 ≤ a) (m : Margin u d a b) : a ≤ b := by
    have hd : (1 : ℝ) ≤ d := by exact_mod_cast m.1
    have hm := (le_div_iff₀ (show 0 < (d : ℝ) by linarith)).mp m.2.2
    calc
      a ≤ (d : ℝ) / 2 ^ u + a := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hd).trans hm
  exact ⟨h _ _ s.nonneg s.first, h _ _ s.first.2.1 s.second⟩

theorem Scale.pin (s : Scale u d δ p q) {r : ℝ} (hr : r ≤ q) : Margin u d r (1 / 2) :=
  ⟨s.last.1, s.last.2.1, (add_le_add_right hr _).trans s.last.2.2⟩

theorem Fits.pins (h : Fits R δ A) (s : Scale u d δ p q) (i : Fin k) : Pins d R A i :=
  (h {i} (by simp)).pin (mem_singleton_self i) (s.pin (s.mono.1.trans s.mono.2))

theorem Fits.one {f : Rule} (h : Fits R δ (bind f A B)) (s : Scale u d δ p q)
    {i j : Fin k} (hm : ¬Pins d R A i) (hne : j ≠ i) : Pins d R B j := by
  have hi := h {i,j} (by have := card_insert_le i {j}; simp at this; omega)
  have hn : Near R p {j} B := hi.pass (by simp : i ∈ _) (by simp [hne]) s.first hm f (fun _ => rfl)
  exact hn.pin (mem_singleton_self j) (s.pin s.mono.2)

theorem Fits.two {f g : Rule} (h : Fits R δ (bind f C (bind g A B))) (s : Scale u d δ p q)
    {i j l : Fin k} (hc : ¬Pins d R C i) (ha : ¬Pins d R A j)
    (hji : j ≠ i) (hli : l ≠ i) (hlj : l ≠ j) : Pins d R B l := by
  have hi := h {i,j,l} (by have := card_insert_le i {j,l}; have := card_insert_le j {l};
                            simp only [card_singleton] at *; omega)
  have hn : Near R p {j,l} (bind g A B) := hi.pass (show i ∈ _ by simp)
    (by simp [hji, hli]) s.first hc f (fun _ => rfl)
  have ht : Near R q {l} B := hn.pass (show j ∈ _ by simp) (by simp [hlj]) s.second ha g (fun _ => rfl)
  exact ht.pin (mem_singleton_self l) s.last

/-- Across any cut with one short side, the other side must nearly pay
for the whole table, unless the sum already reaches `2k - 1`. -/
theorem Good.cut (h : Good d L v e R) (s : Scale u d δ p q) (hn : n ≤ L) (hm : m ≤ L)
    (ha : Can n A) (hb : Can m B) (f : Rule) (hf : Fits R δ (bind f A B))
    (hsize : n * v + m * v < 2 * (k : ℝ) - 1 - 2 * e)
    (hsmall : m * v < (k : ℝ) - e) :
    (k : ℝ) - e ≤ n * v := by
  by_cases hpa : ∀ i, Pins d R A i
  · exact h.full hn ha hpa
  push Not at hpa
  obtain ⟨i, hi⟩ := hpa
  have hpb : ¬ ∀ j, Pins d R B j := fun h' => (not_le.mpr hsmall) (h.full hm hb h')
  push Not at hpb
  obtain ⟨j, hj⟩ := hpb
  have xa : ExceptRows d R A {j} := by
    intro l hl
    by_contra h'
    exact hj (hf.one s h' (Ne.symm (by simpa using hl)))
  have xb : ExceptRows d R B {j} := by
    have hij : j = i := by by_contra h'; exact hj (hf.one s hi h')
    subst j; exact fun l hl => hf.one s hi (by simpa using hl)
  have hh := h n hn m hm {j} ∅ A B (some f) ha hb xa xb (fun l _ => hf.pins s l)
  simp at hh; linarith

end
end FormulaComposition.Count

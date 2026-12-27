module

public import FormulaComposition.CountDecode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Finset Blocks Function
open scoped Classical
noncomputable section

variable {k u d : ℕ} {R : Tables k (Bits u)} {A B C : Piece k u} {δ p q : ℝ}

/-- The comparisons only need parity on faces containing at most three
coordinates. Other coordinates may be fixed differently for each face. -/
def Near (R : Tables k (Bits u)) (δ : ℝ) (I : Finset (Fin k)) (P : Piece k u) :=
  ∃ F T, (∀ i ∈ I, Live R F T i) ∧ prob (fun x => P (F x) false ≠ T x) ≤ δ

def Fits (R : Tables k (Bits u)) (δ : ℝ) (P : Piece k u) :=
  ∀ I : Finset (Fin k), I.card ≤ 3 → Near R δ I P

structure Scale (u d : ℕ) (δ p q : ℝ) : Prop where
  first : Margin u d δ p
  second : Margin u d p q
  last : Margin u d q (1 / 2)
  nonneg : 0 ≤ δ

theorem Near.pin {I : Finset (Fin k)} {i : Fin k} (h : Near R δ I A) (hi : i ∈ I)
    (m : Margin u d δ (1 / 2)) : Pins d R A i := by
  by_contra hm
  obtain ⟨F, T, live, he⟩ := h
  obtain ⟨z, hz⟩ := thin (live i hi) m hm _ he (fun t => some (t false))
    (by intro x hx b hb; exact (Option.some.inj hb).symm.trans (not_ne_iff.mp hx))
  have ht : prob (fun _ : Input k u => True) ≤ 1 / 2 :=
    (prob_mono (fun _ _ => Or.inl (by simp))).trans hz
  norm_num [prob, expUnif_const] at ht

/-- A masked context either determines row `i` itself or passes an
approximation to the next piece on a slice fixing `i`. -/
theorem Near.pass {I J : Finset (Fin k)} {i : Fin k} (h : Near R δ I C) (hi : i ∈ I)
    (hj : ∀ j ∈ J, j ∈ I ∧ j ≠ i) (m : Margin u d δ p) (hm : ¬ Pins d R A i)
    (f : Rule) (hf : ∀ x, (f (A x)).getD (B x false) = C x false) :
    Near R p J B := by
  obtain ⟨F, T, live, he⟩ := h
  let E (x : Input k u) := f (A (F x)) ≠ none ∨ C (F x) false ≠ T x
  have hh (x) : ¬ E x → C (F x) false = T x := fun hx => not_ne_iff.mp fun hn => hx (.inr hn)
  have hforce (x) (hx : ¬ C (F x) false ≠ T x) (b) (hb : f (A (F x)) = some b) : b = T x := by
    rw [← not_ne_iff.mp hx, ← hf, hb]; rfl
  obtain ⟨z, hz⟩ := thin (live i hi) m hm _ he f hforce
  refine ⟨fun x => F (update x i z), fun x => T (update x i z),
    fun j hj' => (live j (hj j hj').1).fix (hj j hj').2 z, (prob_mono ?_).trans hz⟩
  intro x hbad
  by_contra hn
  apply hbad
  change B (F (update x i z)) false = T (update x i z)
  rw [← hh _ hn, ← hf, show f (A (F (update x i z))) = none from
    not_ne_iff.mp fun h' => hn (.inl h')]
  rfl

end
end FormulaComposition.Count

module

public import FormulaComposition.Subcube
public import FormulaComposition.Johnson
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Finset

variable {q t : ℕ} {F : Type} [Field F]

/-- Evaluation in the odd-power basis, with the linear coefficient first. -/
def oddEval (a : Fin t → F) (x : F) : F := ∑ j, a j * x ^ (2 * j.val + 1)

theorem oddEval_add (a b : Fin t → F) (x : F) :
    oddEval (a + b) x = oddEval a x + oddEval b x := by
  simp only [oddEval, Pi.add_apply, add_mul, sum_add_distrib]

/-- Carlitz and Uchiyama, *Bounds for exponential sums*, Duke Math. J. 24
(1957), 37–41. Odd-degree form of the Weil bound in characteristic two.
The highest nonzero coefficient has degree at most `2*t-1`, and such a
polynomial cannot be Artin–Schreier equivalent to a constant. -/
def CarlitzUchiyama : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (χ : F → ℝ),
    χ 0 = 1 → (∀ x y, χ (x + y) = χ x * χ y) → (∃ x, χ x ≠ 1) →
    ∀ (t : ℕ) (a : Fin t → F), a ≠ 0 →
      |expUnif (fun x => χ (oddEval a x))| ≤ (2 * (t : ℝ) - 2) / Real.sqrt (Fintype.card F)

/-- A binary field presentation with a choice of nontrivial additive character
and dual coordinate functionals. The trace character gives the usual BCH code. -/
structure BinaryChart (q : ℕ) (F : Type) [Field F] where
  encode : (Fin q → Bool) ≃ F
  bit : F → Bool
  zero : bit 0 = false
  additive : ∀ x y, boolSign (bit (x + y)) = boolSign (bit x) * boolSign (bit y)
  nontrivial : ∃ x, bit x = true
  dual : Fin q → F
  recover : ∀ i x, bit (dual i * encode x) = x i

namespace BinaryChart

variable (e : BinaryChart q F)

def code (a : Fin t → F) (y : Fin q → Bool) := e.bit (oddEval a (e.encode y))

def phase (a : Fin t → F) (y : Fin q → Bool) := boolSign (e.code a y)

@[simp] theorem abs_phase (a : Fin t → F) (y : Fin q → Bool) : |e.phase a y| = 1 :=
  abs_boolSign _

theorem phase_add (a b : Fin t → F) (y : Fin q → Bool) :
    e.phase (a + b) y = e.phase a y * e.phase b y := by
  rw [phase, code, oddEval_add, e.additive]; rfl

theorem char_sum {ι : Type} (T : Finset ι) (z : ι → F) :
    boolSign (e.bit (∑ i ∈ T, z i)) = ∏ i ∈ T, boolSign (e.bit (z i)) := by
  induction T using Finset.cons_induction with
  | empty => simp [e.zero, boolSign]
  | cons i T hi ih => rw [sum_cons, prod_cons, e.additive, ih]

variable [NeZero t]

/-- Key shift representing a Walsh character. -/
def shift (T : Finset (Fin q)) : Fin t → F :=
  fun j => if j = 0 then ∑ i ∈ T, e.dual i else 0

theorem phase_shift (T : Finset (Fin q)) (y : Fin q → Bool) :
    e.phase (e.shift (t := t) T) y = cubeChar T y := by
  have he : oddEval (e.shift (t := t) T) (e.encode y) = ∑ i ∈ T, e.dual i * e.encode y := by
    simp [oddEval, shift, ite_mul, sum_mul]
  rw [phase, code, he, e.char_sum]
  simp only [e.recover, cubeChar]

variable [Fintype F] [CharP F 2]

omit [NeZero t] in
theorem full_bias (cu : CarlitzUchiyama) (a : Fin t → F) (ha : a ≠ 0) :
    |expUnif (e.phase a)| ≤ (2 * (t : ℝ) - 2) / Real.sqrt (Fintype.card F) := by
  let χ := fun x => boolSign (e.bit x)
  have hn : ∃ x, χ x ≠ 1 := by
    obtain ⟨x, hx⟩ := e.nontrivial
    exact ⟨x, by norm_num [χ, hx, boolSign]⟩
  have h := cu F χ (by simp [χ, e.zero, boolSign]) e.additive hn t a ha
  have he : expUnif (e.phase a) = expUnif (fun x => χ (oddEval a x)) := by
    unfold expUnif
    rw [Fintype.card_congr e.encode]
    congr 1
    exact Fintype.sum_equiv e.encode _ _ fun _ => rfl
  rw [he]; exact h

/-- Lemma 10.1(1) before substituting numerical parameters. There are only
`2^|A|` possible cancellations of the linear coefficient. -/
theorem pinned_bias (cu : CarlitzUchiyama) (A : Finset (Fin q)) (c : Fin q → Bool)
    (a : Fin t → F) (ha : ∀ T ⊆ A, a + e.shift T ≠ 0) :
    |cubeMean A c (e.phase a)| ≤
      (2 : ℝ) ^ A.card * ((2 * (t : ℝ) - 2) / Real.sqrt (Fintype.card F)) := by
  apply subcube_bias
  intro T hT
  have h := e.full_bias cu _ (ha T hT)
  simpa only [show e.phase (a + e.shift T) = fun y => e.phase a y * cubeChar T y by
    funext y; rw [phase_add, phase_shift]] using h

/-- Lemma 10.1(2), signed version with a single list. The estimate is uniform
in the restriction and in the testing character, with the precise parameters
kept separate so that small and large codimensions can share the same proof. -/
theorem pinned_list (cu : CarlitzUchiyama) (A : Finset (Fin q)) (c : Fin q → Bool)
    (χ : (Fin q → Bool) → ℝ) (hχ : ∀ x, |χ x| = 1) {δ τ : ℝ}
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hgap : δ < τ ^ 2)
    (hb : (2 : ℝ) ^ A.card * ((2 * (t : ℝ) - 2) / Real.sqrt (Fintype.card F)) ≤ δ) :
    ((univ.filter (fun a : Fin t → F =>
      τ ≤ |overlap χ (fun x => e.phase a (pin A c x))|)).card : ℝ) ≤
        (2 : ℝ) ^ A.card / (τ ^ 2 - δ) := by
  classical
  let bad (a : Fin t → F) := A.powerset.image fun T => -(a + e.shift T)
  apply johnson_exceptions (fun a x => e.phase a (pin A c x)) χ hχ hτ hδ hgap
    (by positivity) bad
  · intro a
    have hc : (bad a).card ≤ 2 ^ A.card := card_image_le.trans (le_of_eq (card_powerset _))
    exact_mod_cast hc
  · intro a b h
    have ha (T : Finset (Fin q)) (hT : T ⊆ A) : a + b + e.shift T ≠ 0 := by
      intro he
      apply h
      refine mem_image.mpr ⟨T, mem_powerset.mpr hT, ?_⟩
      apply neg_eq_iff_add_eq_zero.mpr
      rw [add_right_comm]; exact he
    have hh := (e.pinned_bias cu A c (a + b) ha).trans hb
    simpa only [cubeMean, overlap, phase_add] using hh
  · intro a b
    unfold overlap expUnif
    have hcn : |(Fintype.card (Fin q → Bool) : ℝ)| = Fintype.card (Fin q → Bool) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, hcn,
      div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_mul]

end BinaryChart

end FormulaComposition

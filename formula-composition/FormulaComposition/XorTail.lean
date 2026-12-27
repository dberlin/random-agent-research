module

public import FormulaComposition.XorMoment
public import FormulaComposition.ForestCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Real Finset

variable {X ι : Type} [Fintype X]

/-- Uniform probability. In particular the quantified event may range over
an infinite set of formulas, even though the sample space is finite. -/
noncomputable def prob (P : X → Prop) : ℝ := by
  classical
  exact expUnif fun x => if P x then 1 else 0

theorem prob_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  classical
  apply expUnif_mono
  intro x
  by_cases hp : P x
  · simp [hp, h x hp]
  · simp [hp]; split <;> norm_num

theorem prob_union (I : Finset ι) (P : ι → X → Prop) (b : ℝ)
    (hb : ∀ i ∈ I, prob (P i) ≤ b) :
    prob (fun x => ∃ i ∈ I, P i x) ≤ (I.card : ℝ) * b := by
  classical
  let f (i : ι) (x : X) : ℝ := if P i x then 1 else 0
  have hf (i x) : 0 ≤ f i x := by unfold f; split <;> norm_num
  calc
    _ ≤ expUnif (fun x => ∑ i ∈ I, f i x) := by
      apply expUnif_mono
      intro x
      split
      · next h =>
        obtain ⟨i, hi, hix⟩ := h
        simpa [f, hix] using single_le_sum (f := fun j => f j x) (fun j _ => hf j x) hi
      · exact sum_nonneg fun i _ => hf i x
    _ = ∑ i ∈ I, prob (P i) := by
      unfold prob expUnif
      rw [sum_comm, sum_div]
    _ ≤ ∑ _i ∈ I, b := sum_le_sum hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Finite Markov bound, with no independence assumption on the test. -/
theorem prob_moment (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    prob (fun x => t < f x) ≤ expUnif (fun x => f x ^ m) / t ^ m := by
  classical
  rw [le_div_iff₀ (pow_pos ht _), mul_comm, prob, ← expUnif_mul]
  apply expUnif_mono
  intro x
  split
  · next h => rw [mul_one]; exact pow_le_pow_left₀ ht.le h.le _
  · rw [mul_zero]; exact pow_nonneg (hf x) _

variable {k u : ℕ} [DecidableEq X] [Nonempty X]

omit [Nonempty X] in
private theorem tail_of_moment (f : Tables k X → ℝ) (hf : ∀ R, 0 ≤ f R)
    (hm : expUnif (fun R => f R ^ (2 * Fintype.card X)) ≤ exp (-(k : ℝ) * Fintype.card X / 8)) :
    prob (fun R => exp (-(k : ℝ) / 32) < f R) ≤ exp (-(k : ℝ) * Fintype.card X / 16) := by
  refine (prob_moment f hf (2 * Fintype.card X) _ (exp_pos _)).trans ?_
  rw [div_le_iff₀ (by positivity), ← exp_nat_mul, ← exp_add]
  refine hm.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

theorem xor_tail (hN : 16 ≤ Fintype.card X) (g : (Fin k → X) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    prob (fun R : Tables k X => exp (-(k : ℝ) / 32) <
      |expUnif (fun x => g x * xorSign R x)|) ≤ exp (-(k : ℝ) * Fintype.card X / 16) :=
  tail_of_moment _ (fun _ => abs_nonneg _) (xor_moment hN g hg)

theorem envelope_tail (hN : 16 ≤ Fintype.card X) :
    prob (fun R : Tables k X => exp (-(k : ℝ) / 32) < envelope R) ≤
      exp (-(k : ℝ) * Fintype.card X / 16) :=
  tail_of_moment _ (fun _ => prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_right _ _))
    (envelope_moment hN)

abbrev Bits (u : ℕ) := Fin u → Bool
abbrev Coord (k u : ℕ) := Fin k × Fin u

def flatten (x : Fin k → Bits u) (p : Coord k u) := x p.1 p.2

private def localChar (T : Finset (Coord k u)) (j : Fin k) (x : Bits u) : ℝ :=
  ∏ i ∈ T, if i.1 = j then boolSign (x i.2) else 1

private def localCost (T : Finset (Coord k u)) (j : Fin k) : ℝ :=
  ∏ i ∈ T, if i.1 = j then (2 : ℝ) else 1

private theorem localCost_ge_one (T : Finset (Coord k u)) (j : Fin k) : 1 ≤ localCost T j :=
  one_le_prod₀ fun _ _ => by split <;> norm_num

private theorem local_bound (T : Finset (Coord k u)) (j : Fin k) (r : Bits u → Bool) :
    |expUnif (fun x => localChar T j x * boolSign (r x))| ≤ localCost T j * clipped r := by
  by_cases h : ∃ i ∈ T, i.1 = j
  · obtain ⟨i, hi, e⟩ := h
    have hc : 2 ≤ localCost T j := by
      unfold localCost
      rw [← mul_prod_erase _ _ hi, ite_eq_left e]
      exact le_mul_of_one_le_right (by norm_num) (localCost_ge_one (T.erase i) j)
    have hp : 1 ≤ localCost T j * clipped r := by
      have hh := mul_le_mul hc (show 1 / 2 ≤ clipped r from le_max_left _ _) (by norm_num)
        (by linarith)
      linarith
    refine le_trans ?_ hp
    unfold expUnif
    have hcn : |(Fintype.card (Bits u) : ℝ)| = Fintype.card (Bits u) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, hcn,
      div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hv (x : Bits u) : |localChar T j x * boolSign (r x)| = 1 := by
      rw [abs_mul, abs_boolSign, mul_one, localChar, abs_prod]
      exact prod_eq_one fun _ _ => by split <;> simp
    simp [hv]
  · push Not at h
    have hc : ∀ x, localChar T j x = 1 := fun _ => prod_eq_one fun i hi => ite_eq_right (h i hi)
    have hp : localCost T j = 1 := prod_eq_one fun i hi => ite_eq_right (h i hi)
    simp only [hc, hp, one_mul]
    exact le_max_right (1 / 2) |bias r|

/-- Each touched block loses at most a factor two against the clipped envelope.
Repeated coordinates in a block are harmless. -/
theorem raw_character_bound (T : Finset (Coord k u)) (R : Tables k (Bits u)) :
    |expUnif (fun x => (∏ i ∈ T, boolSign (flatten x i)) * xorSign R x)| ≤
      (2 : ℝ) ^ T.card * envelope R := by
  have hpoint (x : Fin k → Bits u) : (∏ i ∈ T, boolSign (flatten x i)) * xorSign R x =
      ∏ j, localChar T j (x j) * boolSign (R j (x j)) := by
    rw [prod_mul_distrib]
    unfold localChar xorSign
    rw [prod_comm (s := univ) (t := T)]
    simp [flatten]
  have hcost : (∏ j, localCost T j) = 2 ^ T.card := by
    unfold localCost
    rw [prod_comm]
    simp
  simp_rw [hpoint]
  rw [expUnif_pi (fun j x => localChar T j x * boolSign (R j x)), abs_prod,
    ← hcost, envelope, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => local_bound T j (R j))

theorem raw_character_small (T : Finset (Coord k u)) (R : Tables k (Bits u))
    (hT : (T.card : ℝ) ≤ (k : ℝ) / 256) (hR : envelope R ≤ exp (-(k : ℝ) / 32)) :
    |expUnif (fun x => (∏ i ∈ T, boolSign (flatten x i)) * boolSign (xorValue R x))| ≤
      exp (-(k : ℝ) / 64) := by
  simp_rw [sign_xorValue]
  refine (raw_character_bound T R).trans ?_
  have hh : (2 : ℝ) ^ T.card ≤ exp (T.card * (1 : ℝ)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
  refine (mul_le_mul hh hR (prod_nonneg fun _ _ => (abs_nonneg _).trans (le_max_right _ _))
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

end FormulaComposition

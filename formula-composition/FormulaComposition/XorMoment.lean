module

public import FormulaComposition.Atoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-! An even-moment proof of the elementary exponential tail needed for Theorem 1.
Products of signs have nonnegative expectations over the tables. Consequently
the all-ones test maximizes every even moment, and its moment factors exactly.
Clipping each block bias from below gives the separate uniform raw-bit estimate
without any union bound on the number of raw monomials. -/

namespace FormulaComposition

open Real

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem expUnif_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : expUnif f ≤ expUnif g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem expUnif_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ expUnif f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem expUnif_add (f g : X → ℝ) :
    expUnif (fun x => f x + g x) = expUnif f + expUnif g := by
  rw [expUnif, Finset.sum_add_distrib, add_div]; rfl

theorem expUnif_mul (a : ℝ) (f : X → ℝ) :
    expUnif (fun x => a * f x) = a * expUnif f := by
  rw [expUnif, ← Finset.mul_sum, mul_div_assoc]; rfl

theorem expUnif_const [Nonempty X] (a : ℝ) : expUnif (fun _ : X => a) = a := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [expUnif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ hc]

theorem expUnif_swap (f : X → Y → ℝ) :
    expUnif (fun x => expUnif (f x)) = expUnif (fun y => expUnif (fun x => f x y)) := by
  unfold expUnif
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

theorem expUnif_pi [DecidableEq X] (f : X → Y → ℝ) :
    expUnif (fun y : X → Y => ∏ i, f i (y i)) = ∏ i, expUnif (f i) := by
  unfold expUnif
  rw [← Fintype.prod_sum f, Finset.prod_div_distrib]
  simp

theorem expUnif_iid (m : ℕ) (f : X → ℝ) :
    expUnif (fun y : Fin m → X => ∏ i, f (y i)) = (expUnif f) ^ m := by
  rw [expUnif_pi (fun _ : Fin m => f)]
  simp

abbrev Tables (k : ℕ) (X : Type) := Fin k → X → Bool

variable {k : ℕ}

def xorSign (R : Tables k X) (x : Fin k → X) : ℝ := ∏ j, boolSign (R j (x j))

theorem sign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

noncomputable def xorValue (R : Tables k X) (x : Fin k → X) : Bool :=
  decide (xorSign R x = -1)

omit [Fintype X] in
@[simp] theorem sign_xorValue (R : Tables k X) (x : Fin k → X) :
    boolSign (xorValue R x) = xorSign R x := by
  have h : |xorSign R x| = 1 := by simp [xorSign, Finset.abs_prod]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h <;>
    norm_num [xorValue, h, boolSign]

variable [DecidableEq X]

private theorem kernel_nonneg {m : ℕ} (w : Fin m → Fin k → X) :
    0 ≤ expUnif (fun R : Tables k X => ∏ i, xorSign R (w i)) := by
  let f : Tables k X → ℝ := fun R => ∏ i, xorSign R (w i)
  change 0 ≤ expUnif f
  by_cases h : ∀ R, 0 ≤ f R
  · exact expUnif_nonneg h
  push Not at h
  obtain ⟨S, hS⟩ := h
  let e : Equiv.Perm (Tables k X) :=
    { toFun := fun R j x => xor (S j x) (R j x)
      invFun := fun R j x => xor (S j x) (R j x)
      left_inv := by
        intro R; funext j x
        change xor (S j x) (xor (S j x) (R j x)) = R j x
        cases S j x <;> cases R j x <;> rfl
      right_inv := by
        intro R; funext j x
        change xor (S j x) (xor (S j x) (R j x)) = R j x
        cases S j x <;> cases R j x <;> rfl }
  have hm : ∀ R, f (e R) = f S * f R := by
    intro R
    simp only [f, xorSign, e, Equiv.coe_fn_mk, sign_xor, Finset.prod_mul_distrib]
  have he : expUnif f = f S * expUnif f := by
    rw [← expUnif_mul]
    unfold expUnif
    congr 1
    exact (Fintype.sum_equiv e _ _ fun R => (hm R).symm).symm
  by_contra! hn
  exact (ne_of_lt (lt_trans hn (mul_pos_of_neg_of_neg hS hn))) he

/-- A contraction inequality for every integral moment, before Markov's inequality. -/
theorem xor_moment_contraction (m : ℕ) (g : (Fin k → X) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    expUnif (fun R : Tables k X => (expUnif (fun x => g x * xorSign R x)) ^ m) ≤
      expUnif (fun R : Tables k X => (expUnif (xorSign R)) ^ m) := by
  simp_rw [← expUnif_iid]
  rw [expUnif_swap, expUnif_swap (fun R : Tables k X => fun w : Fin m → Fin k → X =>
    ∏ i, xorSign R (w i))]
  apply expUnif_mono
  intro w
  simp_rw [Finset.prod_mul_distrib, expUnif_mul]
  apply mul_le_of_le_one_left (kernel_nonneg w)
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hg (w i))

noncomputable def bias (r : X → Bool) : ℝ := expUnif (fun x => boolSign (r x))

noncomputable def clipped (r : X → Bool) : ℝ := max (1 / 2) |bias r|

private theorem tilted (a : ℝ) (ha : a = 1 ∨ a = -1) :
    expUnif (fun r : X → Bool => exp (∑ x, (a * boolSign (r x) - 1))) ≤
      (3 / 4 : ℝ) ^ Fintype.card X := by
  have he : exp (-2) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (2 : ℝ)])
  have hb : expUnif (fun b => exp (a * boolSign b - 1)) ≤ 3 / 4 := by
    rcases ha with rfl | rfl <;> norm_num [expUnif, Fintype.sum_bool, boolSign] <;> linarith
  simp_rw [exp_sum]
  rw [expUnif_pi (fun _ : X => fun b => exp (a * boolSign b - 1)), Finset.prod_const,
    Finset.card_univ]
  exact pow_le_pow_left₀ (expUnif_nonneg fun _ => (exp_pos _).le) hb _

omit [DecidableEq X] in
private theorem bias_tilt [Nonempty X] (r : X → Bool) :
    |bias r| ^ (2 * Fintype.card X) ≤
      exp (∑ x, ((1 : ℝ) * boolSign (r x) - 1)) +
      exp (∑ x, ((-1 : ℝ) * boolSign (r x) - 1)) := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hb : |bias r| ≤ 1 := by
    unfold bias expUnif
    have hcn : |(Fintype.card X : ℝ)| = Fintype.card X := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, hcn,
      div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    simpa using Finset.abs_sum_le_sum_abs (fun x => boolSign (r x)) Finset.univ
  have key (a : ℝ) (ha : |bias r| = a * bias r) :
      |bias r| ^ (2 * Fintype.card X) ≤ exp (∑ x, (a * boolSign (r x) - 1)) := by
    calc
      _ ≤ |bias r| ^ Fintype.card X :=
        pow_le_pow_of_le_one (abs_nonneg _) hb (by omega)
      _ ≤ (exp (|bias r| - 1)) ^ Fintype.card X := pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [add_one_le_exp (|bias r| - 1)]) _
      _ = _ := by
        rw [← exp_nat_mul, ha, bias, expUnif, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        field_simp
  rcases le_total 0 (bias r) with h | h
  · exact (key 1 (by rw [abs_of_nonneg h, one_mul])).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (key (-1) (by rw [abs_of_nonpos h, neg_one_mul])).trans
      (le_add_of_nonneg_left (exp_pos _).le)

/-- A single random truth table. The lower cutoff is paid for inside the moment. -/
theorem clipped_moment [Nonempty X] (hN : 16 ≤ Fintype.card X) :
    expUnif (fun r : X → Bool => clipped r ^ (2 * Fintype.card X)) ≤
      exp (-(Fintype.card X : ℝ) / 8) := by
  let n := Fintype.card X
  have point (r : X → Bool) : clipped r ^ (2 * n) ≤
      (3 / 4 : ℝ) ^ n + (exp (∑ x, ((1 : ℝ) * boolSign (r x) - 1)) +
        exp (∑ x, ((-1 : ℝ) * boolSign (r x) - 1))) := by
    unfold clipped
    rcases le_total (1 / 2 : ℝ) |bias r| with h | h
    · rw [max_eq_right h]
      exact (bias_tilt r).trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left h, pow_mul]
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 2 : ℝ)^2 ≤ 3 / 4) n).trans
        (le_add_of_nonneg_right (by positivity))
  refine (expUnif_mono point).trans ?_
  rw [expUnif_add, expUnif_add, expUnif_const]
  have hbase : (3 / 4 : ℝ) ≤ exp (-1 / 4) := by linarith [add_one_le_exp (-1 / 4 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num) hbase n
  rw [← exp_nat_mul] at hp
  have ht := (tilted (X := X) 1 (.inl rfl)).trans hp
  have ht' := (tilted (X := X) (-1) (.inr rfl)).trans hp
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hN
  calc
    _ ≤ 3 * exp (n * (-1 / 4)) := by linarith
    _ ≤ exp (n / 8) * exp (n * (-1 / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((n : ℝ) / 8)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; dsimp only [n]; ring

noncomputable def envelope (R : Tables k X) : ℝ := ∏ j, clipped (R j)

theorem envelope_moment [Nonempty X] (hN : 16 ≤ Fintype.card X) :
    expUnif (fun R : Tables k X => envelope R ^ (2 * Fintype.card X)) ≤
      exp (-(k : ℝ) * Fintype.card X / 8) := by
  unfold envelope
  simp_rw [← Finset.prod_pow]
  rw [expUnif_iid k (fun r : X → Bool => clipped r ^ (2 * Fintype.card X))]
  have h := pow_le_pow_left₀ (expUnif_nonneg fun _ => pow_nonneg
    (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _)) _) (clipped_moment hN) k
  rw [← exp_nat_mul] at h
  exact h.trans (exp_le_exp.mpr (le_of_eq (by ring)))

theorem xor_moment [Nonempty X] (hN : 16 ≤ Fintype.card X)
    (g : (Fin k → X) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    expUnif (fun R : Tables k X => |expUnif (fun x => g x * xorSign R x)| ^
      (2 * Fintype.card X)) ≤ exp (-(k : ℝ) * Fintype.card X / 8) := by
  have he : Even (2 * Fintype.card X) := even_two_mul _
  simp_rw [he.pow_abs]
  refine (xor_moment_contraction _ g hg).trans ((expUnif_mono ?_).trans (envelope_moment hN))
  intro R
  rw [← he.pow_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  change |expUnif (fun x : Fin k → X => ∏ j, boolSign (R j (x j)))| ≤ _
  rw [expUnif_pi (fun j x => boolSign (R j x)), Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => le_max_right _ _)

end FormulaComposition

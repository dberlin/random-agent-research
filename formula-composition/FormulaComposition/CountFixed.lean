module

public import FormulaComposition.CountRates
public import FormulaComposition.CountFaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real Finset Blocks Function
open scoped Classical
noncomputable section

variable {k u : ℕ} {a ε r : ℝ}

def size (c : ℝ) (u : ℕ) := c * (2 : ℝ) ^ u / logb 2 u

theorem size_mono (hu : 2 ≤ u) {c c' : ℝ} (h : c ≤ c') : size c u ≤ size c' u := by
  have hu' : 1 < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (div_nonneg (log_pos hu').le (log_pos (by norm_num)).le)

theorem under_cap {n : ℕ} (hu : 2 ≤ u) (hn : n ≤ size (2 * k) u) : n ≤ cap k u := by
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hl : 1 ≤ logb 2 u := by
    rw [logb, le_div_iff₀ (log_pos (by norm_num)), one_mul]
    exact log_le_log (by norm_num) hu'
  have hh := hn.trans (div_le_self (by positivity) hl)
  unfold cap; exact_mod_cast hh

theorem price_small (k : ℕ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, price k u < r := by
  filter_upwards [log_alpha_small k (show 0 < r / 2 by positivity)] with u hu
  rw [price, div_lt_iff₀ (info_pos u)]
  exact hu.trans_lt (mul_lt_mul_of_pos_right (by linarith) (info_pos u))

theorem size_convert (hk : 1 ≤ k) (c : ℝ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop,
    size c u * price k u < c + r := by
  let B := 16 * (k + 1 : ℝ)
  filter_upwards [eventually_cast 2, eventually_log ((|c| * log B + 1) / r)] with u hu hl
  have hp : 0 < log (u : ℝ) := log_pos (by linarith)
  have ht : 0 < (u : ℝ) := by linarith
  have hb : 1 < B := by unfold B; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have hx := log_le_log (zero_lt_one.trans (alpha_pos k u)) (alpha_bound k (by linarith : 1 ≤ (u : ℝ)))
  change log (alpha k u) ≤ log (B * u) at hx
  rw [log_mul (by linarith) ht.ne'] at hx
  have h0 : log (u : ℝ) ≤ log (alpha k u) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact log_le_log ht (by unfold alpha; nlinarith)
  have hi : size c u * price k u = c * log (alpha k u) / log u := by
    have h2 : 0 < log 2 := log_pos (by norm_num)
    unfold size price info logb
    field_simp
  rw [hi, div_lt_iff₀ hp]
  have hm := (div_le_iff₀ hr).mp hl
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc] at hm
    linarith [mul_le_mul_of_nonneg_left hx hc]
  · linarith [mul_le_mul_of_nonpos_left h0 hc, mul_pos hr hp]

/-- The exceptional event does not depend on the chosen parity faces. -/
theorem small_fits (hk : 2 ≤ k) (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 ≤ a) (ha' : a < 1) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) =>
      ∃ t : Tree k u, (t.leaves : ℝ) ≤ size (2 * k - 1 - ε) u ∧ Fits R (noise a u) (sub t)) ≤
      exp (-(ε / 4) * info u) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  filter_upwards [good_eventually k (show ε / 4 < 3 * ε / 8 by linarith), scale_eventually ha ha',
    price_small k (show 0 < (k : ℝ) - 3 * ε / 8 by linarith), eventually_ge_atTop 2,
    size_convert (by omega : 1 ≤ k) (2 * k - 1 - ε) (show 0 < ε / 4 by positivity)] with u hg hs hv hu ht
  refine (prob_mono ?_).trans hg
  rintro R ⟨t, hl, hf⟩ h
  have hn := under_cap hu (hl.trans (size_mono hu (by linarith : 2 * (k : ℝ) - 1 - ε ≤ 2 * k)))
  have hh := h.structure_bound hs (price_pos k u) hv t hn hf
  linarith [mul_le_mul_of_nonneg_right hl (price_pos k u).le]

/-- Includes the error range of Lemma 7.1; `δ` is the fraction of inputs. -/
theorem noisy_base (hk : 2 ≤ k) (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 ≤ a) (ha' : a < 1) :
    ∀ᶠ u : ℕ in atTop, prob (Noisy (k := k) (u := u) (noise a u) (size (2 * k - 1 - ε) u)) ≤
      exp (-(ε / 4) * info u) := by
  filter_upwards [small_fits hk he he' ha ha'] with u hu
  refine (prob_mono ?_).trans hu
  rintro R ⟨f,b,hl,hf⟩
  exact ⟨f.toNNF, by rwa [RawFormula.leaves_toNNF], fits_xor b (by simpa only
    [sub, RawFormula.eval_toNNF] using hf)⟩

theorem theorem5_fixed (hk : 2 ≤ k) (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) => Easy R (size (2 * k - 1 - ε) u)) ≤
      exp (-(min ε 1 / 4) * info u) := by
  filter_upwards [noisy_base hk (lt_min he zero_lt_one) (min_le_right ε 1) (le_refl 0)
    zero_lt_one, eventually_ge_atTop 2] with u hh hu
  refine (prob_mono ?_).trans hh
  rintro R ⟨f, hl, hf⟩
  exact easy_noisy (by unfold noise; positivity)
    ⟨f, hl.trans (size_mono hu (by linarith [min_le_left ε (1 : ℝ)])), hf⟩

theorem theorem6_fixed (hk : 3 ≤ k) (he : 0 < ε) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => ∃ h, Complete 3 h ∧ Computes R h (size (2 * k - 1 - ε) u)) ≤
      exp (-(min ε 1 / 8) * info u) := by
  let a := min ε 1 / 4 * log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < a := by unfold a; positivity
  have ha : a ≤ log 2 := by
    unfold a; exact mul_le_of_le_one_left h2.le (by linarith [min_le_right ε (1 : ℝ)])
  filter_upwards [small_fits (by omega : 2 ≤ k) (lt_min he zero_lt_one) (min_le_right ε 1)
    (le_refl 0) zero_lt_one, eventually_ge_atTop 2,
    poly_pow ((2 * (k : ℝ) + 1) / (min a (log 2) / 2)) 0] with u hh hu hN
  let L := size (2 * k - 1 - min ε 1) u
  let P (R : Tables k (Bits u)) := ∃ t : Tree k u, (t.leaves : ℝ) ≤ L ∧ Fits R (noise 0 u) (sub t)
  have hp' : prob P ≤ exp (-a * 2 ^ u) := by convert hh using 2; unfold info a; ring
  have hs : prob (fun R : Tables k (Bits u) => ¬∀ i, Surjective (R i)) ≤
      (k : ℝ) * (2 * exp (-(log 2) * 2 ^ u)) := by
    have ht := prob_union univ (fun i : Fin k => fun R : Tables k (Bits u) => ¬Surjective (R i))
      _ (fun i _ => (Smooth.prob_coord i (fun r => ¬Surjective r)).trans_le (missing_bit u))
    rw [card_univ, Fintype.card_fin] at ht
    exact (prob_mono (by intro R hn; push Not at hn; exact ⟨hn.choose, mem_univ _, hn.choose_spec⟩)).trans ht
  refine (Smooth.prob_split (P := P) (Q := fun R => ¬∀ i, Surjective (R i)) ?_).trans
    ((add_le_add hp' hs).trans ?_)
  · rintro R ⟨h, hc, f, hl, hf⟩
    by_cases hs' : ∀ i, Surjective (R i)
    · left
      refine ⟨f.toNNF, ?_, fits_complete hk hc hs' ?_ (by unfold noise; positivity)⟩
      · rw [RawFormula.leaves_toNNF]
        exact hl.trans (size_mono hu (by linarith [min_le_left ε (1 : ℝ)]))
      · simpa only [sub, RawFormula.eval_toNNF] using hf
    · exact .inr hs'
  · rw [min_eq_left ha, pow_zero, mul_one, div_le_iff₀ (by positivity)] at hN
    have hb : 2 * k + (1 : ℝ) ≤ exp (a / 2 * 2 ^ u) := by linarith [add_one_le_exp (a / 2 * 2 ^ u)]
    have ht := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (by positivity : 0 ≤ (2 : ℝ)^u))
    have hw := mul_le_mul_of_nonneg_right hb (exp_pos (-a * 2 ^ u)).le
    rw [← exp_add] at hw
    have hz : a / 2 * 2 ^ u + -a * 2 ^ u = -(min ε 1 / 8) * info u := by unfold a info; ring
    rw [hz] at hw
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)]

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.theorem5_fixed
#print axioms FormulaComposition.Count.theorem6_fixed
#print axioms FormulaComposition.Count.noisy_base

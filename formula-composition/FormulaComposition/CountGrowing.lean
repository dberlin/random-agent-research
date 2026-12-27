module

public import FormulaComposition.CountWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real Finset Blocks Function
open scoped Classical
noncomputable section

variable {k u : ℕ} {r ε : ℝ}

/-- The elementary variable-width parity bound holds without any growth
condition. The broad count handles all `k ≤ u`; beyond that range use the
fixed elementary moment bound and disjoint blocks. -/
theorem theorem5_growing : ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℕ in atTop, ∀ k, 2 ≤ k →
    prob (fun R : Tables k (Bits u) => Easy R (variableSize k u ε)) ≤
      (2 : ℝ)^(-(b*ε) * k * 2^u) := by
  obtain ⟨a,ha,k₀,u₀,h⟩ := (theorem4_growing (1/5) (by norm_num)).1
  let b := min a (1/8)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,fun ε he => ?_⟩
  by_cases hε : ε ≤ 1
  · filter_upwards [broad_fits he hε, eventually_ge_atTop k₀, eventually_ge_atTop u₀,
      eventually_ge_atTop 2] with u hf hk₀ hu₀ hu
    intro k hk
    have hbm := mul_le_of_le_one_right hb.le hε
    have hkp : 0 ≤ (k : ℝ) := by positivity
    rcases le_total k u with hku | huk
    · refine (prob_mono ?_).trans ((hf k hk hku).trans ?_)
      · rintro R ⟨t,hl,ht⟩
        exact ⟨t.toNNF, by rwa [RawFormula.leaves_toNNF], fits_xor false
          (by simp [sub,RawFormula.eval_toNNF,ht,prob,expUnif]; unfold noise; positivity)⟩
      · rw [failure_pow]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [mul_le_mul_of_nonneg_right (show b ≤ 1/8 from min_le_right _ _) (mul_nonneg he.le hkp)]
    · refine (prob_mono ?_).trans ((h k (hk₀.trans huk) u hu₀).trans ?_)
      · rintro R ⟨f,hf,heq⟩
        rw [show (11/5-1/5 : ℝ) = 2 by norm_num]
        exact ⟨f,hf.trans (variable_le hk hu he.le),heq⟩
      · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (neg_le_neg (hbm.trans (min_le_left _ _))) hkp) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with u hu
    intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hn : variableSize k u ε < 0 := by
      unfold variableSize
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith) (by linarith)) (by positivity)) (div_pos (log_pos (by nlinarith)) (log_pos (by norm_num)))
    have hh : (fun R : Tables k (Bits u) => Easy R (variableSize k u ε)) = fun _ => False := by
      funext R; apply propext; refine iff_false_intro ?_
      rintro ⟨f,hl,_⟩; exact (not_lt.mpr (Nat.cast_nonneg _)) (hl.trans_lt hn)
    rw [hh]; simp [prob,expUnif]; positivity

/-- Joint event, uniform in the choice of the complete-triple predicate.
In particular this includes the full range `3^k k^3 u^2 = o(2^u)`. -/
theorem theorem6_growing (he : 0 < ε) : ∀ᶠ u : ℕ in atTop, ∀ k, 3 ≤ k → k ≤ u →
    prob (fun R : Tables k (Bits u) => ∃ h, Complete 3 h ∧ Computes R h (variableSize k u ε)) ≤
      (2 : ℝ)^(-(min ε 1/8) * 2^u) := by
  let η := min ε 1
  have hη : 0 < η := lt_min he zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [broad_fits hη hη', linear_info 3 (show 0 < η/8 by positivity),
    eventually_ge_atTop 2] with u hh hN hu
  intro k hk hku
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let P (R : Tables k (Bits u)) := ∃ t : Tree k u, (t.leaves : ℝ) ≤ variableSize k u η ∧ Fits R (noise 0 u) (sub t)
  have hp : prob P ≤ exp (-(η/4) * info u) := by
    refine (hh k (by omega) hku).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (info_pos u).le))
    linarith [mul_le_mul_of_nonneg_left hk' hη.le]
  have hs : prob (fun R : Tables k (Bits u) => ¬∀ i, Surjective (R i)) ≤
      (k : ℝ) * (2 * exp (-(η/4) * info u)) := by
    have ht := prob_union univ (fun i : Fin k => fun R : Tables k (Bits u) => ¬Surjective (R i))
      _ (fun i _ => (Smooth.prob_coord i (fun r => ¬Surjective r)).trans_le (missing_bit u))
    rw [card_univ, Fintype.card_fin] at ht
    refine (prob_mono (by intro R hn; push Not at hn; exact ⟨hn.choose, mem_univ _, hn.choose_spec⟩)).trans
      (ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)) (by positivity)))
    rw [neg_mul, ← info, neg_mul, neg_le_neg_iff]
    exact mul_le_of_le_one_left (info_pos u).le (by linarith)
  rw [← failure_pow]
  refine (Smooth.prob_split (P := P) (Q := fun R => ¬∀ i, Surjective (R i)) ?_).trans
    ((add_le_add hp hs).trans ?_)
  · rintro R ⟨h, hc, f, hl, hf⟩
    by_cases hs' : ∀ i, Surjective (R i)
    · left
      refine ⟨f.toNNF, ?_, fits_complete hk hc hs' ?_ (by unfold noise; positivity)⟩
      · rw [RawFormula.leaves_toNNF]
        exact hl.trans (variable_mono (by omega) hu (min_le_left _ _))
      · simpa only [sub, RawFormula.eval_toNNF] using hf
    · exact .inr hs'
  · have hku' : (k : ℝ) ≤ u := by exact_mod_cast hku
    have hb : 1 + 2 * (k : ℝ) ≤ exp (η / 8 * info u) := by linarith [add_one_le_exp (η / 8 * info u)]
    have hw := mul_le_mul_of_nonneg_right hb (exp_pos (-(η/4) * info u)).le
    rw [← exp_add, show η/8 * info u + -(η/4) * info u = -(min ε 1/8) * info u by unfold η; ring] at hw
    linarith

theorem theorem6_range (he : 0 < ε) : ∀ᶠ u : ℕ in atTop, ∀ k, 3 ≤ k → 3^k * k^3 * u^2 ≤ 2^u →
    prob (fun R : Tables k (Bits u) => ∃ h, Complete 3 h ∧ Computes R h (variableSize k u ε)) ≤
      (2 : ℝ)^(-(min ε 1/8) * 2^u) := by
  filter_upwards [theorem6_growing he, eventually_ge_atTop 1] with u hh hu
  intro k hk hk'
  refine hh k hk (le_of_not_gt fun hn => ?_)
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
  have hs := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  exact (not_le.mpr (hlt.trans_le hs)) ((Nat.le_mul_of_pos_right _ (by positivity : 0 < k^3)).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < u^2)).trans hk'))

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.theorem5_growing
#print axioms FormulaComposition.Count.theorem6_growing
#print axioms FormulaComposition.Count.theorem6_range

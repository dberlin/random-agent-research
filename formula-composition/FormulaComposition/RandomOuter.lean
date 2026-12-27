module

public import FormulaComposition.OuterJoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.RandomOuter

open Real Finset
open scoped Classical

variable {k D u : ℕ}

private theorem near_loss (hd : 1 ≤ D) (hk : 2 ≤ k)
    (hku : (k : ℝ) ≤ (2 : ℝ) ^ (cutoff 6 ratio * (2 : ℝ) ^ u)) :
    prob (fun R : Tables k (Bits u) => ¬ Near R) + exp (-(tilt 6 ^ 2 * D) * 2 ^ u / 64) ≤
      exp (-cutoff 6 ratio * 2 ^ u) := by
  let N := (2 : ℝ) ^ u
  let b := cutoff 6 ratio
  let a := ratio / 8
  have ha : 0 < a := by unfold a; exact div_pos ratio_pos (by norm_num)
  have hN : 0 ≤ N := by unfold N; positivity
  have h1 : 1 ≤ b * N := by
    by_contra! hh
    have hh' := rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hh
    rw [rpow_one] at hh'
    exact (not_lt.mpr (show (2 : ℝ) ≤ k by exact_mod_cast hk)) (hku.trans_lt hh')
  have h2 : b * N ≤ a ^ 2 / 4 * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN
  have h3 : b * N ≤ rate 6 / 2 * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN
  have hc : (Fintype.card (Bits u) : ℝ) = N := by simp [N, Bits]
  have ht := bias_tail (X := Bits u) ha (by rw [hc]; linarith)
  rw [hc] at ht
  let P (r : Bits u → Bool) := 4 * a < |bias r|
  have hu := prob_union univ (fun i : Fin k => fun R : Tables k (Bits u) => P (R i))
    _ (fun i _ => (prob_coord i P).trans_le ht)
  have hnear : prob (fun R : Tables k (Bits u) => ¬ Near R) ≤ exp (-2 * b * N) := by
    refine le_trans (prob_mono ?_) (hu.trans ?_)
    · intro R hbad
      by_contra hgood
      apply hbad
      intro i
      have hh : ¬ P (R i) := fun hi => hgood ⟨i, mem_univ _, hi⟩
      unfold P a at hh; linarith
    · rw [card_univ, Fintype.card_fin]
      refine (mul_le_mul_of_nonneg_right (hku.trans (two_pow_real_le_exp (show 0 ≤ b * N by linarith)))
        (exp_pos _).le).trans ?_
      change exp (b * N) * _ ≤ _
      rw [← exp_add, exp_le_exp]; linarith
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have h4 : exp (-(tilt 6 ^ 2 * D) * 2 ^ u / 64) ≤ exp (-2 * b * N) := by
    apply exp_le_exp.mpr
    change -(tilt 6 ^ 2 * D) * N / 64 ≤ _
    unfold rate at h3
    linarith [mul_le_mul_of_nonneg_right hD (mul_nonneg (sq_nonneg (tilt 6)) hN)]
  refine (add_le_add hnear h4).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp (b * N) by linarith [add_one_le_exp (b * N)])
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  change _ ≤ -b * N; linarith

/-- Corollary 3.2. A thinner low-degree truncation permits scalar
concentration and gives the exponent 0.98 for *both* table laws. -/
theorem random_outer (wang : Wang) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ u₀ : ℕ, ∀ k ≥ k₀, ∀ u ≥ u₀,
      (prob (fun p : (Bits k → Bool) × (Fin k → Fair (Bits u)) =>
        ¬ Hard p.1 γ (leafBudget c k u) (draw Subtype.val p.2)) ≤
          exceptional k + exp (-(rate 6 * ratio) * k * 2 ^ u)) ∧
      ((k : ℝ) ≤ (2 : ℝ) ^ (cutoff 6 ratio * (2 : ℝ) ^ u) →
        prob (fun p : (Bits k → Bool) × Tables k (Bits u) =>
          ¬ Hard p.1 γ (leafBudget c k u) p.2) ≤ exceptional k + exp (-cutoff 6 ratio * 2 ^ u)) := by
  obtain ⟨K, hK, hw⟩ := wang (γ / 4) (by positivity) (by linarith)
  have hK0 : 0 < K := by linarith
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max (4096 * K) (8 / γ))
  obtain ⟨k₀, hk₀⟩ := linear_degree_range ratio_pos ratio_le D₀
  obtain ⟨u₀, hu₀⟩ := scale_threshold 6
  have htilt := tilt_pos 6
  have hr := ratio_pos
  refine ⟨tilt 6 ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * ratio ^ 2, by positivity,
    max 10000 k₀, u₀, ?_⟩
  intro k hk u hu
  let D := 2 * ⌊ratio * k⌋₊
  obtain ⟨hm, hd, hlo, hm', _⟩ := hk₀ k ((le_max_right _ _).trans hk)
  have hd1 : 1 ≤ D := by unfold D; omega
  have hhi : (D : ℝ) ≤ 2 * (ratio * k) := by unfold D; push_cast; linarith
  have hh := hD₀.trans_le (Nat.cast_le.mpr hd)
  have hdK : K ≤ D / 4096 := by unfold D; linarith [(le_max_left _ _).trans hh.le]
  have hdγ : 8 / γ ≤ D := (le_max_right _ _).trans hh.le
  have hkg : exp (-(k : ℝ) / 2000) ≤ γ := by
    rw [neg_div, exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hγ.le)
    unfold ratio at hhi
    nlinarith [(div_le_iff₀ hγ).mp hdγ, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨hu1, hn4, hn⟩ := hu₀ u hu
  have hcard : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  have hk' := (le_max_left _ _).trans hk
  constructor
  · have hev := even_bits hu1
    let _ := fair_nonempty hev
    have hb := fair_rowBound hev htilt (by rwa [hcard])
    refine (joint_bound hw hK hγ hb hd1 hk' hu1 hdK hdγ hn hlo hhi hkg).trans
      (add_le_add le_rfl ?_)
    have hs (w : Fin k → Fair (Bits u)) : Near (draw Subtype.val w) := by
      intro i
      simp only [draw, (w i).property, abs_zero]
      exact div_nonneg hr.le (by norm_num)
    simp only [hs, not_true_eq_false, prob, ite_false, expUnif_const, zero_add]
    apply exp_le_exp.mpr
    unfold rate
    linarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ tilt 6 ^ 2 * (2 : ℝ) ^ u by positivity)]
  · intro hku
    have hb := uniform_rowBound (X := Bits u) (a := tilt 6) (by rw [hcard]; linarith)
    exact (joint_bound hw hK hγ hb hd1 hk' hu1 hdK hdγ hn hlo hhi hkg).trans
      (add_le_add le_rfl (near_loss hd1 (by omega) hku))

end FormulaComposition.Smooth.RandomOuter

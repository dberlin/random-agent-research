import Scale

namespace WiredThresholds
open Finset Filter Real
open scoped BigOperators
noncomputable section

private lemma exponent_mono {m n U P c a : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hl : n ≤ 2 * m) (hu : m ≤ n) (hp : 0 ≤ P) (hP : P ≤ U) (hc : 0 < c) (ha : 0 ≤ a) :
    c / 4 * exp (-a * rootLog n) * n ^ 2 / (n + U) ≤
      c * exp (-a * rootLog m) * m ^ 2 / (m + P) := by
  have hs : rootLog m ≤ rootLog n := sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
  have he : exp (-a * rootLog n) ≤ exp (-a * rootLog m) := by
    rw [exp_le_exp]; nlinarith
  calc
    _ = c * exp (-a * rootLog n) * (n / 2) ^ 2 / (n + U) := by ring
    _ ≤ _ := by gcongr; linarith

namespace Wiring
variable {X : Type} [Fintype X] {d : ℕ} (W : Wiring X d)

/-- Arithmetic conclusion for the actual representation. The cut, charged
ports, light laws, residue decoder and joint character are all constructed. -/
theorem quartic_of_fifth {C c a n U : ℝ} (hw : W.Computes) (hd : 1 ≤ (d : ℝ))
    (hnX : (Fintype.card X : ℝ) = n) (hUw : (W.cost : ℝ) = U)
    (hc : 0 < c) (ha : 0 ≤ a) (hC : 0 < C) (estimate : FifthEstimate d C c a)
    (hn : 1 ≤ n) (hU : U ≤ n ^ 2)
    (hsize : 2 ≤ n ^ 2 / (100 * d * (n + U)))
    (hbudget : 2 ≤ fraction * cutSize n U d) (hlog : 2 * log n ≤ fraction * cutSize n U d)
    (absorb : 2 * log C * (n + U) ≤ c / 4 * exp (-a * rootLog n) * n ^ 2) :
    fraction * (c / 4 * exp (-a * rootLog n)) * n ^ 4 ≤
      800 * log 6 * d ^ 2 * U * (n + U) ^ 2 := by
  classical
  have hn' : 0 < n := by linarith
  have hu : 0 ≤ U := by rw [← hUw]; positivity
  let k := ⌊n ^ 2 / (100 * d * (n + U))⌋₊
  let b := ⌊fraction * cutSize n U d⌋₊
  have hkr : (k : ℝ) = cutSize n U d := rfl
  have hbr : (b : ℝ) = lightBudget n U d fraction := rfl
  have hk : 100 * (k : ℝ) ≤ n := (cut_rank (L := 0) hn' hu hd (by
    rw [zero_mul, ← hkr]; positivity)).1
  have hkn : k ≤ Fintype.card X := by
    exact_mod_cast (show (k : ℝ) ≤ Fintype.card X by rw [hnX]; linarith)
  obtain ⟨s, hs, hport⟩ := W.charged_cut k hkn
  have hport' : (Fintype.card (W.Touched s × Fin d) : ℝ) * n ≤ d * U * cutSize n U d := by
    rw [← hkr, ← hnX, ← hUw]; exact_mod_cast hport
  have hcol : (Fintype.card (Col s) : ℝ) = n - k := by
    rw [← hnX, ← Nat.cast_sub hkn]
    unfold Col
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hs]
  have hm : 0 < (Fintype.card (Col s) : ℝ) := by rw [hcol]; linarith
  have hL : 4 * (Fintype.card (W.Touched s × Fin d) : ℝ) ≤ Fintype.card (Col s) := by
    rw [hcol, hkr]
    linarith [(cut_rank hn' hu hd hport').2]
  have hF : (W.tests : ℝ) ≤ n ^ 2 := by
    refine le_trans ?_ hU
    rw [← hUw]; exact_mod_cast (show W.tests ≤ W.cost by unfold cost; omega)
  obtain ⟨hJ, hmode⟩ := layout_budget (k := k) (b := b) hn hF hbudget hlog
    (Nat.floor_le (mul_nonneg fraction_pos.le (Nat.cast_nonneg k)))
  have hcount := W.count s b hw hJ (by rw [hs]; omega) hmode (by exact_mod_cast hm)
    (by exact_mod_cast hL)
    estimate
  have hinc : (Fintype.card (W.Heavy b) : ℝ) * lightBudget n U d fraction ≤ d * U := by
    rw [← hbr, ← hUw]; exact_mod_cast W.heavy_charge b
  have hheavy := cut_heavy hn' hu hd fraction_pos (by positivity) hsize hbudget hinc
  refine charge_quartic hn' hu fraction_pos hC hheavy (hcount.trans ?_) absorb
  have hP : (portRead (W.restricted s) : ℝ) ≤ U := by
    rw [← hUw]; exact_mod_cast W.restricted_read s
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp, neg_le_neg_iff]
  exact exponent_mono hm hn' (by rw [hcol]; linarith) (by rw [hcol]; simp)
    (by positivity) hP hc ha

end Wiring

/-- Uniform four-thirds theorem reduced solely to the analytic estimate
for products of bounded-arity sixth-root tables on a sketched binary cube. -/
theorem wired_four_thirds_of_fifth {d : ℕ} (hd : 1 ≤ d) {C c a : ℝ}
    (hC : 0 < C) (hc : 0 < c) (ha : 0 ≤ a) (estimate : FifthEstimate d C c a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ W : Wiring (Fin n) d, W.Computes →
      (n : ℝ) ^ ((4 : ℝ) / 3) * exp (-B * rootLog n) ≤ W.cost := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hf := fraction_pos
  have hl := log_pos (show (1:ℝ) < 6 by norm_num)
  have hd0 : 0 < (d : ℝ) := by linarith
  refine ⟨a + 1, by linarith, ?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (2 : ℝ)), ht.eventually (eventually_cut hd'),
    ht.eventually (eventually_survive (K := 2 * |log C| + 1) (by positivity)
      (show 0 < c / 4 by positivity) a),
    ht.eventually (eventually_survive (K := 3200 * log 6 * (d : ℝ) ^ 2) (by positivity)
      (show 0 < fraction * (c / 4) by positivity) a),
    ht.eventually (eventually_scale (d := d) (show 0 < c / 4 by positivity) ha)]
    with n hn hcut hsurv hbig hscale W hw
  have hn' : 1 ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hu : (0:ℝ) ≤ W.cost := by positivity
  by_cases hp : (W.cost : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 3)
  · obtain ⟨hsize, hbudget, hlog⟩ := hcut _ hu hp
    have hU : (W.cost : ℝ) ≤ (n : ℝ) ^ 2 := by
      refine hp.trans ?_
      rw [← Real.rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hn' (by norm_num)
    have absorb := hsurv _ hu hp
    have ha' : 2 * log C * (n + (W.cost : ℝ)) ≤
        c / 4 * exp (-a * rootLog n) * (n : ℝ) ^ 2 := by
      refine le_trans ?_ absorb.le
      gcongr; linarith [le_abs_self (log C)]
    have hq := W.quartic_of_fifth hw hd' (by simp : (Fintype.card (Fin n) : ℝ) = n)
      rfl hc ha hC estimate hn' hU hsize hbudget hlog ha'
    refine four_thirds hn0 hu hd' hq ?_ hscale
    have hbig' := hbig _ hu hp
    apply lt_of_mul_lt_mul_right _ hn0.le
    linarith only [hbig', show 0 ≤ 3200 * log 6 * (d : ℝ) ^ 2 * W.cost by positivity]
  · exact le_trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))))
      (le_of_not_ge hp)

end
end WiredThresholds

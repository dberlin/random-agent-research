import Strong
import ListBound

/-!
# Theorem 4′: one logarithm of the count ratio

The interface in `ratio_bound` is the numerical output of Lemma 16 and the first
(strict, rounded) inequality of Theorem 5 on the same final domain. It does not
assume an already simplified bound on `L`, `P` or the exit width.
-/

namespace AffineCoverRank

open Real
noncomputable section

/-- Section 7: use `D₀` for the actual width, and `Dδ` to bound it. -/
def ratioWidth (D s L : ℝ) : ℝ := ⌈2 ^ 18 * logb 2 (2 + D * s / L)⌉₊

def ratioB (D : ℝ) : ℝ := 2 ^ 18 * (1 + logb 2 D) + 1

def ratioC (γ c B : ℝ) : ℝ := 2 ^ 18 * B / γ * (c + 10 + logb 2 (1 / γ) + 2 * B)

def ratioF (d C : ℝ) : ℝ := max (max 8 d) (max ((338 * C) ^ 2) (339 * C))

/-- Bound the rounded width by `Bδ g`, with `g = log₂(2+s/L)`. -/
theorem ratio_width_bound {D₀ D s L : ℝ} (hD₀ : 1 ≤ D₀) (hD : D₀ ≤ D)
    (hs : 1 ≤ s) (hL : 1 ≤ L) :
    1 ≤ ratioWidth D₀ s L ∧ ratioWidth D₀ s L ≤ ratioB D * logb 2 (2 + s / L) := by
  have hD1 := hD₀.trans hD
  have hL0 : 0 < L := by linarith
  have two : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
  have hg : 1 ≤ logb 2 (2 + s / L) := by
    rw [← two]; exact logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hJ : 1 ≤ logb 2 (2 + D₀ * s / L) := by
    rw [← two]; exact logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_right (by positivity))
  have harg : 2 + D₀ * s / L ≤ D * (2 + s / L) := by
    rw [mul_add, ← mul_div_assoc]
    exact add_le_add (by linarith) (by gcongr)
  have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg
  rw [logb_mul (by positivity) (by positivity)] at hlog
  have hprod := mul_le_mul_of_nonneg_left hg (logb_nonneg (by norm_num : (1 : ℝ) < 2) hD1)
  unfold ratioWidth ratioB
  constructor
  · exact le_trans (by linarith) (Nat.le_ceil _)
  · have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 ^ 18 * logb 2 (2 + D₀ * s / L) by positivity)
    linarith

/-- Lemma 16 and the strict list estimate with its actual ceiling imply the
single-width inequality, including the `+ b` for labels that may have zeros. -/
theorem ratio_list_input {L R g γ c B b K M : ℝ} (hR : 1 ≤ R) (hg : 1 ≤ g)
    (hgR : g ≤ 2 * R) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hb : 1 ≤ b) (hbg : b ≤ B * g) (hM : 1 ≤ M)
    (hK : L / 2 ≤ logb 2 K) (hbudget : logb 2 M ≤ c * R + 6 * logb 2 (2 * L) ^ 2)
    (hlist : logb 2 K < 1024 * b * (⌈64 * (10 + logb 2 (M / γ) + b) / γ⌉₊ : ℝ)) :
    L ≤ ratioC γ c B * g * (R + logb 2 (2 * L) ^ 2) := by
  let P := 10 + logb 2 (M / γ) + b
  have hP : γ ≤ P := by
    have hm : 1 ≤ M / γ := (le_div_iff₀ hγ).mpr (by linarith)
    unfold P
    linarith [logb_nonneg (by norm_num : (1 : ℝ) < 2) hm]
  have hfinal := final_bound hγ hP (show 0 ≤ b by linarith) hlist
  have hlog : 0 ≤ logb 2 (1 / γ) :=
    logb_nonneg (by norm_num) ((le_div_iff₀ hγ).mpr (by linarith))
  have hsplit : logb 2 (M / γ) = logb 2 M + logb 2 (1 / γ) := by
    rw [← logb_mul (by positivity) (by positivity), mul_one_div]
  have hbR : b ≤ 2 * B * R := by
    linarith [mul_le_mul_of_nonneg_left hgR hB]
  have hupper : P ≤ (c + 10 + logb 2 (1 / γ) + 2 * B) * (R + logb 2 (2 * L) ^ 2) := by
    unfold P
    rw [hsplit]
    linarith [mul_le_mul_of_nonneg_left hR (show 0 ≤ 10 + logb 2 (1 / γ) by positivity),
      mul_nonneg (show 0 ≤ c + 4 + logb 2 (1 / γ) + 2 * B by positivity)
        (sq_nonneg (logb 2 (2 * L)))]
  have hP0 := hγ.le.trans hP
  calc L ≤ 2 * (2 ^ 17 * (b / γ) * P) := by linarith
    _ ≤ 2 * (2 ^ 17 * (B * g / γ) * ((c + 10 + logb 2 (1 / γ) + 2 * B) *
        (R + logb 2 (2 * L) ^ 2))) := by gcongr
    _ = _ := by unfold ratioC; ring

/-- Absorb the overhead `g log₂²(2L)` by splitting at `g = L^(1/4)`. -/
theorem ratio_absorb {L R g C : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (hg : 1 ≤ g)
    (hgR : g ≤ 2 * R) (hC : 0 ≤ C)
    (hmain : L ≤ C * g * (R + logb 2 (2 * L) ^ 2)) :
    L ≤ max ((338 * C) ^ 2) (339 * C) * (g * R) := by
  set q := L ^ ((1 : ℝ) / 8) with hq
  have hq8 : q ^ 8 = L := by
    rw [hq, ← rpow_natCast, ← rpow_mul (by linarith : 0 ≤ L)]; norm_num
  set p := logb 2 (2 * L)
  have hp0 : 0 ≤ p := logb_nonneg (by norm_num) (by linarith)
  have hp : p ≤ 13 * q := logb_two_mul_le hL
  have hp2 : p ^ 2 ≤ 169 * q ^ 2 := by nlinarith
  have hgr : 1 ≤ g * R := one_le_mul_of_one_le_of_one_le hg hR
  have hgr0 : 0 ≤ g * R := by positivity
  rcases le_or_gt g (q ^ 2) with hsmall | hlarge
  · rcases le_or_gt (338 * C) (q ^ 4) with hbig | htiny
    · have herr : C * g * p ^ 2 ≤ L / 2 := by
        calc C * g * p ^ 2 ≤ C * q ^ 2 * (169 * q ^ 2) := by gcongr
          _ = (338 * C) * q ^ 4 / 2 := by ring
          _ ≤ q ^ 4 * q ^ 4 / 2 := by gcongr
          _ = L / 2 := by rw [← hq8]; ring
      have hlin : L ≤ 2 * C * (g * R) := by linarith
      exact hlin.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (by linarith)) hgr0)
    · have hthr : L ≤ (338 * C) ^ 2 := by
        calc L = (q ^ 4) ^ 2 := by rw [← hq8]; ring
          _ ≤ (338 * C) ^ 2 := by gcongr
      exact hthr.trans ((le_mul_of_one_le_right (sq_nonneg _) hgr).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hgr0))
  · have hpR : p ^ 2 ≤ 338 * R := by linarith
    calc L ≤ C * g * (R + 338 * R) := hmain.trans (by gcongr)
      _ = 339 * C * (g * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hgr0

/-- **Theorem 4′, final arithmetic.** For the nontrivial range only, supply the
exit data: `1 ≤ D₀ ≤ Dδ`, Lemma 16's two budgets and Theorem 5's strict bound
for the same `K, M`, at the rounded width `b` and gap `δ/2`. -/
theorem ratio_bound {L s r δ : ℝ} (hL : 1 ≤ L) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := logb 2 (2 * s * r)
    let g := logb 2 (2 + s / L)
    let γ := δ / 2
    let ℓ := logb 2 (1 / δ)
    let d := 4 + ℓ
    let c := 3 * d + 7 + 2 * ℓ
    let D := 10240 * (1 + ℓ) / δ ^ 2
    (8 ≤ L → (⌈logb 2 (8 * s / δ)⌉₊ : ℝ) ≤ L →
      ∃ D₀ K M : ℝ, 1 ≤ D₀ ∧ D₀ ≤ D ∧ 1 ≤ M ∧ L / 2 ≤ logb 2 K ∧
        logb 2 M ≤ c * R + 6 * logb 2 (2 * L) ^ 2 ∧
        let b := ratioWidth D₀ s L
        logb 2 K < 1024 * b * (⌈64 * (10 + logb 2 (M / γ) + b) / γ⌉₊ : ℝ)) →
    L ≤ ratioF d (ratioC γ c (ratioB D)) * (g * R) := by
  intro R g γ ℓ d c D hexit
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hℓ : 0 ≤ ℓ := logb_nonneg (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ1 : γ ≤ 1 := by unfold γ; linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hsr : 2 * s ≤ 2 * s * r := le_mul_of_one_le_right (by positivity) hr
  have hR : 1 ≤ R := by
    rw [← logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hg : 1 ≤ g := by
    rw [← logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hgR : g ≤ 2 * R := by
    have ha : 2 + s / L ≤ 2 * (2 * s * r) := by
      linarith [div_le_self hs0.le hL]
    have h := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) ha
    rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num)] at h
    exact h.trans (show 1 + R ≤ 2 * R by linarith)
  have hgr : 1 ≤ g * R := one_le_mul_of_one_le_of_one_le hg hR
  have hgr0 : 0 ≤ g * R := by positivity
  unfold ratioF
  by_cases h8 : 8 ≤ L
  · by_cases hw : (⌈logb 2 (8 * s / δ)⌉₊ : ℝ) ≤ L
    · obtain ⟨D₀, K, M, hD₀, hD, hM, hK, hbudget, hlist⟩ := hexit h8 hw
      obtain ⟨hb, hbg⟩ := ratio_width_bound hD₀ hD hs hL
      have hB : 0 ≤ ratioB D := by
        have := logb_nonneg (by norm_num : (1 : ℝ) < 2) (hD₀.trans hD)
        unfold ratioB; positivity
      have hc : 0 ≤ c := by unfold c; positivity
      have hC : 0 ≤ ratioC γ c (ratioB D) := by
        have : 0 ≤ logb 2 (1 / γ) := logb_nonneg (by norm_num) ((le_div_iff₀ hγ).mpr (by linarith))
        unfold ratioC; positivity
      have hmain := ratio_list_input hR hg hgR hγ hγ1 hc hB hb hbg hM hK hbudget hlist
      exact (ratio_absorb hL hR hg hgR hC hmain).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hgr0)
    · have harg : 8 * s / δ ≤ 4 * (2 * s * r) * (1 / δ) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have hlog := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg
      have hfour : logb 2 4 = 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, logb_mul (by norm_num) (by norm_num),
          logb_self_eq_one (by norm_num)]; norm_num
      rw [logb_mul (by positivity) (by positivity), logb_mul (by norm_num) (by positivity), hfour] at hlog
      have hpos : 0 ≤ logb 2 (8 * s / δ) :=
        logb_nonneg (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
      have hwR : L ≤ d * R := by
        change logb 2 (8 * s / δ) ≤ 2 + R + ℓ at hlog
        unfold d
        linarith [Nat.ceil_lt_add_one hpos, mul_le_mul_of_nonneg_left hR hℓ]
      exact hwR.trans ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hg) hd).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hgr0))
  · have hsmall : L ≤ 8 * (g * R) := by linarith
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) hgr0)

end
end AffineCoverRank

module

public import Thm12_Scales

/-! # Theorem 12: a scale-local codimension estimate -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Real
noncomputable section

lemma ws_two {L M : ℝ} (hL : 16 ≤ L) (h : 2 * L ^ (1.3 : ℝ) ≤ M) : 2 ≤ WS M L := by
  have h0 : 0 < L := by linarith
  have he : (2 : ℝ) ≤ WS M L := ((le_div_iff₀ (by positivity)).mpr h).trans (WS_ge _ _)
  exact_mod_cast he

private lemma log_ratio {C L M : ℝ} {n w : ℕ} (hC : 0 ≤ C) (hL : 16 ≤ L)
    (hn : (n : ℝ) ≤ C * M) (hw : 1 ≤ w) (hm : M ≤ 2 * w * L ^ (1.3 : ℝ)) :
    log (((n : ℝ) + w) / w) ≤ (2*C + 160) * L ^ (1/80 : ℝ) := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hpow : L ^ (1.3 : ℝ) ≤ L ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hnm := hn.trans (mul_le_mul_of_nonneg_left (hm.trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))) hC)
  have hu : ((n : ℝ) + w) / w ≤ (2*C + 1) * L ^ 2 := by
    rw [div_le_iff₀ hw']
    nlinarith only [hnm, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h1) hw'.le]
  have hx := Real.one_le_rpow h1 (show (0 : ℝ) ≤ 1/80 by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < L ^ (1/80 : ℝ))
  rw [Real.log_rpow h0] at hlog
  refine (log_le_log (by positivity) hu).trans ?_
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  nlinarith only [hlog, hx, mul_le_mul_of_nonneg_left hx hC,
    log_le_sub_one_of_pos (by positivity : 0 < 2*C + 1)]

lemma dir_budget {L C M ε : ℝ} {m n : ℕ} (hL : 16 ≤ L) (hC : 0 ≤ C) (he : 0 < ε)
    (hn : (n : ℝ) ≤ C * M) (h : 2 * L ^ (1.3 : ℝ) ≤ M)
    (hm : M ≤ 2 * m * L ^ (5/4 : ℝ))
    (hlarge : 2 * (4*C + 324) / ε ≤ L ^ (1/80 : ℝ)) :
    (rOf n (WS M L - 1) : ℝ) * L ^ (1/40 : ℝ) ≤ ε * m := by
  let w := WS M L - 1
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h
  have hw : 1 ≤ w := by have := ws_two hL h; unfold w; omega
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hws : (WS M L : ℝ) = w + (1 : ℝ) := by
    exact_mod_cast (show WS M L = w + 1 by unfold w; have := ws_two hL h; omega)
  have hwlo : M ≤ 2 * w * L ^ (1.3 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mp
    exact (WS_ge M L).trans (by linarith)
  have hwhi : (w : ℝ) * L ^ (1.3 : ℝ) ≤ M := by
    apply (le_div_iff₀ (by positivity)).mp
    linarith [WS_lt M L (by positivity)]
  have hw2 : (w : ℝ) * L ^ (1/20 : ℝ) ≤ 2 * m := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < L ^ (5/4 : ℝ)), mul_assoc,
      ← Real.rpow_add h0, show (1 / 20 : ℝ) + 5/4 = 1.3 by norm_num]
    exact hwhi.trans hm
  have hu := log_ratio hC hL hn hw hwlo
  have hx := Real.one_le_rpow h1 (show (0 : ℝ) ≤ 1/80 by norm_num)
  have hbudget : (rOf n w : ℝ) ≤ (4*C + 324) * w * L ^ (1/80 : ℝ) := by
    refine (rOf_le n w hw).trans ?_
    nlinarith only [hw', mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w),
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg w)]
  have hc := (div_le_iff₀ he).mp hlarge
  calc (rOf n w : ℝ) * L ^ (1/40 : ℝ)
      ≤ ((L ^ (1/80 : ℝ) * ε / 2) * w * L ^ (1/80 : ℝ)) * L ^ (1/40 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (hbudget.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by positivity)
    _ = ε / 2 * (w * L ^ (1/20 : ℝ)) := by
        rw [show L ^ (1/20 : ℝ) = L ^ (1/80 : ℝ) * L ^ (1/80 : ℝ) * L ^ (1/40 : ℝ) by
          rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num]
        ring
    _ ≤ ε * m := by nlinarith only [mul_le_mul_of_nonneg_left hw2 he.le]

lemma probe_tau {lam Δ A C : ℝ} {b n a h : ℕ} (hl : 0 < lam) (ha : lam ≤ A)
    (hΔ : 0 < Δ) (hC : 0 ≤ C) (hb : 1 ≤ (b : ℝ)) (hn : (n : ℝ) ≤ C * 2^b)
    (hlarge : 2 * (4*C + 324) / epsOf Δ ≤ (b : ℝ) ^ (lam/80))
    (hfree : (2 : ℝ)^b / (b : ℝ)^A ≤ a) (hok : ProbeOK lam Δ b a h)
    (hs : ∀ i < numScales lam A, 16 ≤ Lsc lam b i ∧ 2 * Lsc lam b i ^ (1.3 : ℝ) ≤ 2^b) :
    TauOK Δ b (rOf n (WS (2^b) (Lsc lam b (iSc lam b (numScales lam A) (mOf lam b a))) - 1))
      (mOf lam b a) (2*h) := by
  let m := mOf lam b a
  let i := iSc lam b (numScales lam A) m
  let L := Lsc lam b i
  have hi : i < numScales lam A := iSc_lt _ _ _ _ (by unfold numScales; omega)
  have he : 0 < epsOf Δ := by unfold epsOf; positivity
  have h0 : 0 < (b : ℝ) := by linarith
  have hm := m_ge lam A hl ha b a (by exact_mod_cast hb) hfree
  obtain ⟨h1,h2⟩ := max_le_iff.mp hok
  unfold pStar at h1 h2
  have hp : (1 : ℝ) ≤ m := by
    have hu : 1 ≤ Real.sqrt ((2 : ℝ)^b) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ one_le_two)
    have hx := one_le_mul_of_one_le_of_one_le (by linarith [sqrt2_pos] : 1 ≤ Real.sqrt 2 + Δ) hu
    unfold m; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hlo := window_lower hl ha hb hm hp
  have hL : (b : ℝ)^lam ≤ L := Real.rpow_le_rpow_of_exponent_le hb (sig_ge hl i)
  have hl' := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1/80)
  rw [← Real.rpow_mul h0.le, show lam * (1/80) = lam/80 by ring] at hl'
  have hr := dir_budget (hs i hi).1 hC he hn (hs i hi).2 hlo (hlarge.trans hl')
  unfold TauOK
  push_cast
  refine ⟨h2, le_trans ?_ (mul_le_mul_of_nonneg_left h1 he.le)⟩
  rw [Real.rpow_neg h0.le, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hl'' := Real.rpow_le_rpow (by positivity) hL (by norm_num : (0 : ℝ) ≤ 1/40)
  rw [← Real.rpow_mul h0.le, show lam * (1/40) = lam/40 by ring] at hl''
  exact (mul_le_mul_of_nonneg_left hl'' (by positivity)).trans hr

end
end SelectiveLookup.Thm12

module

public import Thm12_Tau
public import Thm12_Regime

/-! # Theorem 12: uniform scale windows and direction budgets -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Real
open scoped Classical
noncomputable section

lemma scale_index {lam A : ℝ} (hl : 0 < lam) (ha : lam ≤ A) :
    sig lam (numScales lam A - 1) ≤ A ∧ A ≤ sig lam (numScales lam A) := by
  have h : 1 ≤ A / lam := (one_le_div hl).mpr ha
  have hp : 0 < A / lam := by linarith
  have h5 : 0 < log (5 / 4) := log_pos (by norm_num)
  let u := log (A / lam) / log (5 / 4)
  have h0 : 0 ≤ u := div_nonneg (log_nonneg h) h5.le
  have h1 := (le_div_iff₀ h5).mp (Nat.floor_le h0)
  have h2 := (div_lt_iff₀ h5).mp (Nat.lt_floor_add_one u)
  change ((⌊u⌋₊ : ℝ) * log (5/4) ≤ log (A / lam)) at h1
  change log (A / lam) < ((⌊u⌋₊ : ℝ) + 1) * log (5/4) at h2
  change lam * (5 / 4 : ℝ) ^ (1 + ⌊u⌋₊ - 1) ≤ A ∧ A ≤ lam * (5 / 4 : ℝ) ^ (1 + ⌊u⌋₊)
  rw [Nat.add_comm, Nat.add_sub_cancel, ← le_div_iff₀' hl, ← div_le_iff₀' hl,
    ← log_le_log_iff (by positivity) hp, ← log_le_log_iff hp (by positivity), log_pow, log_pow]
  push_cast
  exact ⟨h1, h2.le⟩

lemma sig_mono {lam : ℝ} (hl : 0 < lam) : Monotone (sig lam) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hl.le

lemma sig_ge {lam : ℝ} (hl : 0 < lam) (i : ℕ) : lam ≤ sig lam i := by
  simpa [sig] using sig_mono hl (Nat.zero_le i)

lemma sig_succ (lam : ℝ) (i : ℕ) : sig lam (i+1) = sig lam i * (5/4) := by
  unfold sig; rw [pow_succ, mul_assoc]

lemma lsc_succ {b : ℕ} (hb : 0 < (b : ℝ)) (lam : ℝ) (i : ℕ) :
    Lsc lam b (i+1) = Lsc lam b i ^ (5/4 : ℝ) := by
  unfold Lsc; rw [sig_succ, Real.rpow_mul hb.le]

lemma scales_count {b : ℕ} {lam A : ℝ} (hl : 0 < lam) (ha : lam ≤ A)
    (hb : 2 ≤ (b : ℝ)) (hu : A ≤ b / (2 * logb 2 b)) :
    (numScales lam A : ℝ) ≤ (4 / lam) * b := by
  have hlog : 1 ≤ logb 2 b := by
    rw [Real.logb, one_le_div (log_pos one_lt_two)]
    exact log_le_log two_pos hb
  have he : A ≤ (b : ℝ) := hu.trans (div_le_self (by positivity) (by linarith))
  have h := (scale_index hl ha).1.trans he
  have hbound : ∀ i : ℕ, (i : ℝ) + 1 ≤ 4 * (5 / 4 : ℝ) ^ i := by
    intro i
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [one_le_pow₀ (n := i) (by norm_num : (1 : ℝ) ≤ 5/4)]
  have hJ : 1 ≤ numScales lam A := by unfold numScales; omega
  have h' := mul_le_mul_of_nonneg_left (hbound (numScales lam A - 1)) hl.le
  rw [Nat.cast_sub hJ, Nat.cast_one] at h'
  unfold sig at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

lemma scale_upper {b : ℕ} {A s : ℝ} (hb : 2 ≤ (b : ℝ)) (hu : A ≤ b / (2 * logb 2 b))
    (hs : s ≤ A) : ((b : ℝ) ^ s) ^ (2 : ℕ) ≤ (2 : ℝ) ^ b := by
  have h0 : 0 < (b : ℝ) := by linarith
  have l2 := log_pos one_lt_two
  have lb := log_pos (show 1 < (b : ℝ) by linarith)
  have h := hs.trans hu
  rw [Real.logb, le_div_iff₀ (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ l2] at h
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, log_rpow h0]
  push_cast
  linarith

lemma scale_size {b : ℕ} {L : ℝ} (hL : 16 ≤ L) (hu : L ^ 2 ≤ (2 : ℝ) ^ b) :
    2 * L ^ (1.3 : ℝ) ≤ (2 : ℝ) ^ b := by
  have h1 : 1 ≤ L := by linarith
  have h2 : 2 ≤ L ^ (0.7 : ℝ) := by
    have ht : 2 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    rw [Real.sqrt_eq_rpow] at ht
    exact ht.trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith) _)).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < L), show (0.7 : ℝ) + 1.3 = (↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact hu

lemma scale_address {lam A : ℝ} {b i : ℕ} (hl : 0 < lam) (ha : lam ≤ A)
    (hb : 2 ≤ (b : ℝ)) (hu : A ≤ b / (2 * logb 2 b)) (hbig : 16 ≤ (b : ℝ) ^ lam)
    (hi : i < numScales lam A) :
    16 ≤ Lsc lam b i ∧ (Lsc lam b i)^2 ≤ (2 : ℝ)^b ∧
      Lsc lam b i ^ (-(1/16 : ℝ)) ≤ (b : ℝ)^(-(lam/16)) := by
  have h1 : 1 ≤ (b : ℝ) := by linarith
  have hs := sig_ge hl i
  refine ⟨hbig.trans (Real.rpow_le_rpow_of_exponent_le h1 hs),
    scale_upper hb hu ((sig_mono hl (show i ≤ numScales lam A - 1 by omega)).trans (scale_index hl ha).1), ?_⟩
  rw [Lsc, ← Real.rpow_mul (by positivity : 0 ≤ (b : ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

lemma scale_table {lam P : ℝ} {b i : ℕ} (hl : 0 < lam) (hb : 2 ≤ (b : ℝ))
    (hu : muT lam (JT0 lam P) ≤ b / (2 * logb 2 b)) (hbig : 16 ≤ (b : ℝ) ^ (lam / 32))
    (hi : i < JT0 lam P) :
    16 ≤ Ltb lam b i ∧ (Ltb lam b i)^2 ≤ (2 : ℝ)^b ∧
      Ltb lam b i ^ (-(1/16 : ℝ)) ≤ 1/3 := by
  have h1 : 1 ≤ (b : ℝ) := by linarith
  have h0 : 0 < (b : ℝ) := by linarith
  have hs : lam / 2 ≤ muT lam i := sig_ge (by positivity) i
  refine ⟨hbig.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : lam / 32 ≤ muT lam i)),
    scale_upper hb hu (sig_mono (by positivity : 0 < lam/2) hi.le), ?_⟩
  rw [Ltb, ← Real.rpow_mul h0.le]
  refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : muT lam i * (-(1/16)) ≤ -(lam / 32))).trans ?_
  rw [Real.rpow_neg h0.le, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma window_lower {lam A : ℝ} {b m : ℕ} (hl : 0 < lam) (ha : lam ≤ A)
    (hb : 1 ≤ (b : ℝ)) (hm : (2 : ℝ)^b / (b : ℝ)^A - 1 ≤ m) (hp : 1 ≤ (m : ℝ)) :
    (2 : ℝ)^b ≤ 2 * m * Lsc lam b (iSc lam b (numScales lam A) m) ^ (5/4 : ℝ) := by
  have h0 : 0 < (b : ℝ) := by linarith
  rw [← lsc_succ h0]
  by_cases h : iSc lam b (numScales lam A) m + 1 < numScales lam A
  · exact (iSc_next _ _ _ _ h).le.trans (mul_le_mul_of_nonneg_right (by linarith)
      (by unfold Lsc; positivity))
  have he : A ≤ sig lam (iSc lam b (numScales lam A) m + 1) :=
    (scale_index hl ha).2.trans (sig_mono hl (not_lt.mp h))
  exact (div_le_iff₀ (by positivity : 0 < (b : ℝ)^A)).mp (by linarith : (2 : ℝ)^b / (b : ℝ)^A ≤ 2*m)
    |>.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb he) (by positivity))

lemma window_upper {lam : ℝ} {b J m : ℕ} (hb : 0 < (b : ℝ)) (hm : m ≤ capH lam b) :
    m ≤ TS (2^b) (Lsc lam b (iSc lam b J m)) := by
  have h0 : (m : ℝ) ≤ (2 : ℝ)^b / (b : ℝ)^lam :=
    (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  have h := iSc_le lam b J m (by simpa [Lsc, sig] using (le_div_iff₀ (by positivity)).mp h0)
  exact Nat.cast_le.mp (((le_div_iff₀ (by unfold Lsc; positivity)).mpr h).trans (TS_ge _ _))

lemma table_window {lam P : ℝ} {b m : ℕ} (hl : 0 < lam) (hb : 1 ≤ (b : ℝ))
    (hlo : tZero P b ≤ m) (hhi : m ≤ capH (lam/2) b) :
    ∃ j < JT0 lam P, WS (2^b) (Ltb lam b j) ≤ m ∧ m ≤ TS (2^b) (Ltb lam b j) := by
  have h0 : 0 < (b : ℝ) := by linarith
  let j := iSc (lam/2) b (JT0 lam P) m
  have hJ : 1 ≤ JT0 lam P := by unfold JT0; simp [hl]
  have hj : j < JT0 lam P := iSc_lt _ _ _ _ hJ
  refine ⟨j, hj, Nat.ceil_le.mpr ?_, window_upper h0 hhi⟩
  have hs : 1 ≤ Ltb lam b j := Real.one_le_rpow hb (by unfold muT; positivity)
  rw [div_le_iff₀ (by positivity)]
  by_cases h : j+1 < JT0 lam P
  · have hn := iSc_next (lam/2) b (JT0 lam P) m h
    change (2 : ℝ)^b < m * Lsc (lam/2) b (j+1) at hn
    rw [lsc_succ h0] at hn
    exact hn.le.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs
      (by norm_num : (5 / 4 : ℝ) ≤ 1.3)) (by positivity))
  have ht : P ≤ muT lam j := by rw [show j = JT0 lam P - 1 by omega]; exact JT0_top _ _ hl
  have hu := (Nat.ceil_le.mp (show ⌈(2 : ℝ)^b / (b : ℝ)^P⌉₊ ≤ m from hlo))
  refine ((div_le_iff₀ (by positivity)).mp hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le hb ht).trans (Real.self_le_rpow_of_one_le hs (by norm_num))

end
end SelectiveLookup.Thm12

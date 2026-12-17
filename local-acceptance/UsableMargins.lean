import UsableDensity
import EntropySizes

/-! Translate the finite variation margins to the integer row and column
thresholds of local acceptance. No estimate on a program is used here. -/
namespace LocalAcceptance.Sparse
open Real GrowingBudget.Entropy
open GrowingBudget (side cap unitCost)
noncomputable section
variable {k : ℝ} {M a b u v z : ℕ}

private theorem side_power (a : ℕ) : side a ^ 256 = (2:ℝ)^(255*a) := by
  unfold side
  rw [← exp_nat_mul, ← exp_log (by positivity : 0 < (2:ℝ)^(255*a)), log_pow]
  push_cast
  congr 1; ring

theorem rows_large (a : ℕ) : 2^(255*a) ≤ ⌈side a⌉₊^256 := by
  have h := pow_le_pow_left₀ (show 0 ≤ side a from (exp_pos _).le) (Nat.le_ceil _) 256
  rw [side_power] at h
  exact_mod_cast h

theorem rows_fit (h : GrowingBudget.Margins M a b u v z) :
    M.choose b * ⌈side a⌉₊ + ((M-u).choose b/4) * v < v * (M-u).choose b := by
  have hs : 1 ≤ side a := one_le_exp (by positivity)
  have hc : (⌈side a⌉₊:ℝ) ≤ 2 * side a := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ side a)]
  have hr : 3 * (M.choose b * ⌈side a⌉₊) ≤ 2 * (v * (M-u).choose b) := by
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (M.choose b))
    exact_mod_cast (show 3 * ((M.choose b:ℝ) * ⌈side a⌉₊) ≤ 2 * ((v:ℝ) * (M-u).choose b) by
      linarith only [hm,h.red])
  have hz : 4 * ((M-u).choose b/4 * v) ≤ v * (M-u).choose b := by
    rw [← mul_assoc, mul_comm v]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  have hp : 0 < v * (M-u).choose b := by
    have hh := h.pos
    rw [mul_assoc] at hh
    exact Nat.pos_of_mul_pos_left hh
  omega

private theorem side_factor (hb : 256 ∣ b) : (2:ℝ)^b = 2^(b/256) * side b := by
  have he := Nat.mul_div_cancel' hb
  have h : (b:ℝ) = 256 * ((b/256:ℕ):ℝ) := by exact_mod_cast he.symm
  unfold side
  rw [← exp_log (by positivity : 0 < (2:ℝ)^b), ← exp_log (by positivity : 0 < (2:ℝ)^(b/256)),
    ← exp_add, log_pow, log_pow]
  congr 1
  linarith only [congrArg (fun t : ℝ => t * log 2) h]

/-- All row supports can be charged at rate `2^(b/256)` relative to the
avoiding columns; the factor `2^M` cancels before rounding. -/
theorem supports_fit (h : GrowingBudget.Margins M a b u v z) (hz : z ≤ 2^M)
    (hb : b ≤ M) (hb' : 256 ∣ b) :
    M.choose b * M.choose a ≤ 2^(b/256) * (M-u).choose b := by
  have hs : 0 < side b := exp_pos _
  have hz' : (z:ℝ) ≤ 2^M := by exact_mod_cast hz
  have he : (2:ℝ)^M = 2^(M-b) * (2^(b/256) * side b) := by
    rw [← side_factor hb', ← pow_add, Nat.sub_add_cancel hb]
  have hreal : (M.choose b:ℝ) * M.choose a ≤ 2^(b/256) * ((M-u).choose b:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(M-b)*side b by positivity)
    have ht := h.white.trans (mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg _))
    rw [he] at ht
    linarith only [ht,show 0 ≤ (M.choose b:ℝ) * M.choose a * 2^(M-b) * side b by positivity]
  exact_mod_cast hreal

/-- When the ambient law is the whole cube the profile has a nonempty
reserve of columns, even after one fourth is set aside for exceptions. -/
theorem reserve (hk : 1 ≤ k) (P : Sizes k M (2^M)) : 4 ≤ (M-P.c).choose P.b := by
  have hq := q_min hk
  have hH : (1:ℝ) ≤ cap k := by exact_mod_cast GrowingBudget.cap_pos hk
  have hq' := le_self_pow₀ (q_one hk) (by decide : (2:ℕ) ≠ 0)
  have ha : 4 ≤ P.a := by
    exact_mod_cast (show (4:ℝ) ≤ P.a by linarith only [hq,hq',P.big])
  have hpa : 16*q k^2*P.a ≤ (M:ℝ) := by
    have h : (P.a:ℝ) ≤ M/(16*q k^2) := by rw [P.a_eq]; exact Nat.floor_le (by positivity)
    have hq₀ := q_pos k
    field_simp at h
    linarith only [h]
  have hsmall : (2:ℝ)^30 * cap k * P.a ≤ M := by
    linarith only [hpa,mul_le_mul_of_nonneg_right (q_large hk) (Nat.cast_nonneg (α := ℝ) P.a),
      mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) P.a),
      show 0 ≤ (cap k:ℝ)*P.a by positivity]
  have hb : 4*P.b ≤ M := by
    rw [P.b_eq]
    exact_mod_cast (show 4*(2^15*(cap k:ℝ)*P.a) ≤ M by
      linarith only [hsmall,show 0 ≤ (cap k:ℝ)*P.a by positivity])
  have hc : 4*P.c ≤ M := by
    have h : (P.c:ℝ) ≤ P.a + (GrowingBudget.D k:ℝ)*(8*unitCost k M) := by
      rw [P.c_eq, Nat.cast_add]
      exact add_le_add_right (Nat.floor_le (by unfold unitCost; positivity)) _
    have hu : (2:ℝ)^30 * cap k * P.c ≤ 2*M := by
      linarith only [hsmall, GrowingBudget.red_budget hk M,
        mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^30 * cap k by positivity)]
    exact_mod_cast (show (4:ℝ)*P.c ≤ M by
      linarith only [hu, mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) P.c),
        Nat.cast_nonneg (α := ℝ) P.c])
  have ho := P.order
  calc
    _ ≤ P.b+1 := by omega
    _ = (P.b+1).choose P.b := by simp
    _ ≤ _ := Nat.choose_le_choose _ (by omega)

theorem full_sizes (hk : 1 ≤ k) (hM : q k^32 ≤ 2*(M:ℝ)) : Nonempty (Sizes k M (2^M)) := by
  apply size_choices hk hM (Nat.two_pow_pos _)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_div_cancel_right₀ _ (by positivity : log 2 ≠ 0),
    sub_self]
  unfold GrowingBudget.smallRate; positivity

theorem sizes_low (P : Sizes k M (2^M)) : M ≤ 32 * (2^cap k)^2 * P.a := by
  have h := P.low
  unfold q at h
  exact_mod_cast h

theorem sizes_white (hk : 1 ≤ k) (P : Sizes k M (2^M)) :
    M.choose P.b * M.choose P.a ≤ 2^(P.b/256) * (M-P.c).choose P.b := by
  refine supports_fit P.margins ?_ P.upper ?_
  · have hz : (P.z:ℝ) ≤ P.y := by
      have hq := q_pos k
      linarith only [P.gap, show 0 ≤ ((2^M:ℕ):ℝ) / (32*q k) by positivity]
    have hy : (P.y:ℝ) ≤ ((2^M:ℕ):ℝ) := by
      linarith only [P.small, mul_le_mul_of_nonneg_right (q_one hk) (Nat.cast_nonneg (α := ℝ) P.y),
        Nat.cast_nonneg (α := ℝ) P.y]
    exact_mod_cast hz.trans hy
  · rw [P.b_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) _) _

end
end LocalAcceptance.Sparse

import RatioHeadline
import RatioComparison

/-! Count-ratio consequences for a real label. Comparing the constants lets
us use the one-logarithm theorem, without the weighted power argument. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

/-- The constant `F_δ` of Theorem 4, not the primed constant. -/
def countFactor (δ : ℝ) :=
  let ℓ := logb 2 (1 / δ)
  let d := 4 + ℓ
  let B := ratioB (10240 * (1 + ℓ) / δ^2)
  strongF d (strongH (δ/2) (3*d + 7 + 2*ℓ) B) B

/-- The exponent in Corollary 2(a). -/
def pieceExponent (δ C : ℝ) :=
  let T := countFactor δ * logb 2 (2 + C)^2
  2*T*(2 + logb 2 (max 1 C)) + 36*T^2

lemma countFactor_pos (δ : ℝ) : 0 < countFactor δ := by
  unfold countFactor strongF
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) ((le_max_left _ _).trans (le_max_left _ _))

lemma log_two_plus {x : ℝ} (h : 0 ≤ x) : 1 ≤ logb 2 (2+x) := by
  have t := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_right h : (2:ℝ) ≤ 2+x)
  rwa [logb_self_eq_one (by norm_num)] at t

lemma length_eq {n : ℕ} {f : Cube n → ℝ} (hf : f ≠ 0) :
    logb 2 (2 * (sp f : ℝ)) = 1 + logb 2 (sp f) ∧ 1 ≤ logb 2 (2 * (sp f : ℝ)) := by
  have kp : 0 < sp f := Nat.pos_of_ne_zero fun he => hf (zero_of_sp he)
  rw [logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)]
  exact ⟨rfl,le_add_of_nonneg_right (logb_nonneg (by norm_num) (by exact_mod_cast kp))⟩

variable {n s : ℕ} {δ : ℝ} (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
include hf hs pieces hδ h1 floor

/-- **Theorem 4**, including its stated maximum of five constants. -/
theorem strong_rank :
    let L := logb 2 (2 * (sp f : ℝ))
    L ≤ countFactor δ * (logb 2 (2+s/L)^2 * logb 2 (2*s*(tbl f X Y).rank)) := by
  intro L
  let r : ℝ := (tbl f X Y).rank
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have ss : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have ell := logb_inv_nonneg hδ h1
  have hd : 1 ≤ 10240 * (1 + logb 2 (1/δ)) / δ^2 := by
    apply (le_div_iff₀ (by positivity)).mpr; nlinarith
  have hb : 1 ≤ ratioB (10240 * (1 + logb 2 (1/δ)) / δ^2) := by
    unfold ratioB; linarith [logb_nonneg (by norm_num : (1:ℝ) < 2) hd]
  have hh := compare_ratio (d := 4 + logb 2 (1/δ)) (by positivity : 0 < δ/2)
    (by linarith) (by linarith : 0 ≤ 3*(4+logb 2 (1/δ)) + 7 + 2*logb 2 (1/δ)) hb
  have hl : 1 ≤ L := (length_eq hf).2
  have lp : 0 < L := by linarith
  have gl := log_two_plus (show 0 ≤ (s:ℝ)/L by positivity)
  have rr := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 2*s*r by nlinarith)
  refine (ratio_rank f hf X Y D a hs pieces hδ h1 floor).trans ?_
  exact mul_le_mul hh (mul_le_mul_of_nonneg_right (show logb 2 (2+s/L) ≤ logb 2 (2+s/L)^2
    by nlinarith) rr) (mul_nonneg (by linarith) rr) (countFactor_pos δ).le

/-- **Corollary 2(a)**, with the polynomial bound as well as the log estimate. -/
theorem linear_pieces {C : ℝ} (hc : 0 < C) (cap : (s:ℝ) ≤ C * logb 2 (2*(sp f:ℝ))) :
    let r : ℝ := (tbl f X Y).rank
    let E := pieceExponent δ C
    logb 2 (2*(sp f:ℝ)) ≤ E * logb 2 (2+r) ∧ (sp f:ℝ) ≤ (2+r)^E := by
  intro r E
  let L := logb 2 (2*(sp f:ℝ))
  have hl : 1 ≤ L := (length_eq hf).2
  have lp : 0 < L := by linarith
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have ss : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hr' : 0 < r := by linarith
  have hg := log_two_plus (show 0 ≤ (s:ℝ)/L by positivity)
  have gg := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < 2+(s:ℝ)/L)
    (add_le_add le_rfl ((div_le_iff₀ lp).mpr cap))
  have fp := countFactor_pos δ
  have price := piece_price ss hr hc hl cap
  have rr := logb_nonneg (by norm_num : (1:ℝ)<2) (show 1 ≤ 2*s*r by nlinarith)
  have bound : L ≤ E * logb 2 (2+r) := by
    unfold E pieceExponent
    have ln := logb_nonneg (by norm_num : (1:ℝ)<2) (le_max_left 1 C)
    apply strong_poly hl (by positivity) (by linarith) (log_two_plus hr'.le)
    rw [mul_assoc]
    refine (strong_rank f hf X Y D a hs pieces hδ h1 floor).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by linarith) gg 2) price rr
      (sq_nonneg _)) fp.le
  refine ⟨bound,?_⟩
  have kp : 0 < sp f := Nat.pos_of_ne_zero fun he => hf (zero_of_sp he)
  have mono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) bound
  unfold L at mono
  rw [rpow_logb (by norm_num) (by norm_num) (by positivity),mul_comm E,
    rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_logb (by norm_num) (by norm_num) (by positivity)] at mono
  exact (show (sp f:ℝ) ≤ 2*(sp f:ℝ) by linarith).trans mono

end
end AffineCoverRank.Flats

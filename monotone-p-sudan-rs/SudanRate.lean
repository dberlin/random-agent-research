module
public import SudanLower
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
open Real Filter
namespace Sudan
variable {C N : ℕ} {δ : ℝ}

/-- Uniform over δ ≥ 1/(4ℓ). No fixed-δ limit or replacement of the floor. -/
theorem advantage_rate (h : Large C N) (lo : 1/(4*width C N) ≤ δ) (hi : δ ≤ 1/2) :
    exp (δ * log (1/δ) * rate N / (2 * factor C)) ≤ threshold (width C N) δ := by
  let ℓ := width C N
  let B := tuning δ
  let k := trunc ℓ B
  have w : 16 ≤ ℓ := h.wide
  have dp : 0 < δ := lt_of_lt_of_le (by have := h.wide; positivity) lo
  obtain ⟨b,c,d⟩ := tuning_bounds dp hi
  change 16 ≤ B at b
  change 2/δ ≤ B at c
  change B ≤ 8/δ at d
  have bp : 0 < B := by linarith
  have upper : B ≤ 8*(ℓ:ℝ) := by
    have a : 2/δ ≤ ((8*ℓ:ℕ):ℝ) := by
      rw [div_le_iff₀ dp]; push_cast
      change 1/(4*(ℓ:ℝ)) ≤ δ at lo
      rw [div_le_iff₀ (by positivity)] at lo
      linarith
    exact_mod_cast tune_at (by omega) a
  have flo : (2:ℝ) ≤ 16*ℓ/B := by rw [le_div_iff₀ bp]; linarith
  have kk : 2 ≤ k := Nat.le_floor (by simpa using flo)
  have rk : (2:ℝ) ≤ k := by exact_mod_cast kk
  have next : 16*(ℓ:ℝ)/B < k+1 := Nat.lt_floor_add_one _
  have a : δ/2*ℓ ≤ (k:ℝ)-1 := by
    have i : δ/2 ≤ 4/B := by
      rw [le_div_iff₀ bp]; rw [le_div_iff₀ dp] at d; linarith
    have j := mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α := ℝ) ℓ)
    rw [show 4/B*ℓ = (16*(ℓ:ℝ)/B)/4 by ring] at j
    linarith
  have fp : 0 < factor C := by have := h.c; unfold factor; positivity
  have nl : 0 ≤ log (1/δ) := log_nonneg ((one_le_div dp).mpr (by linarith))
  have lb : log (1/δ) ≤ log B := log_le_log (by positivity) ((by gcongr; norm_num : 1/δ ≤ 2/δ).trans c)
  have ac : δ * log (1/δ) * rate N / (2 * factor C) ≤ ((k:ℝ)-1)*log B := by
    calc
      _ = δ/2 * (rate N / factor C) * log (1/δ) := by ring
      _ ≤ δ/2 * (ℓ:ℝ) * log (1/δ) := by
        have hs : rate N / factor C ≤ ℓ := (div_le_iff₀ fp).mpr (by rw [mul_comm]; exact h.rate_le)
        gcongr
      _ ≤ _ := mul_le_mul a lb nl (by linarith)
  change _ ≤ δ / 2 * B^k
  have inv : 1/B ≤ δ/2 := by
    rw [div_le_div_iff₀ bp (by norm_num : (0:ℝ)<2)]
    rw [div_le_iff₀ dp] at c; linarith
  refine (exp_le_exp.mpr ac).trans (le_trans ?_ (mul_le_mul_of_nonneg_right inv (pow_nonneg bp.le k)))
  rw [sub_mul, one_mul,exp_sub,exp_nat_mul,exp_log bp,div_eq_inv_mul,one_div]

/-- The remainder in Theorem 2(1) vanishes along *all* natural input lengths. -/
theorem tail_vanishes (hc : 1 < C) : Tendsto (fun N => tail (order N)) atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans (by unfold tail; positivity)
  · intro a ha
    obtain ⟨m,hm⟩ := exists_nat_gt (1/a)
    filter_upwards [eventually_ge_atTop (max (start C) (4^m))] with N hn
    obtain ⟨h1,h2⟩ := max_le_iff.mp hn
    have h := eventually_large hc h1
    have mb : m ≤ bits N := (Nat.le_log_iff_pow_le (by decide : 1 < 4)
      (show N ≠ 0 by have := h.n; omega)).mpr h2
    have r : (m:ℝ) ≤ width C N := by exact_mod_cast mb.trans h.lb
    have w := h.wide
    refine lt_of_le_of_lt h.rare_le ?_
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ ha] at hm
    nlinarith [mul_le_mul_of_nonneg_right r ha.le]

end Sudan

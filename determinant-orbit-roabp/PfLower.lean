module

public import Mathlib
public import PfCountStmt
public import PfRim
public import Scan
public import PfUpper

@[expose] public section

/-!
# The Pfaffian: lower and upper bounds of Theorem `th:pf` (A), (B), (C)

Subsections "Orders and the lower bounds", "Upper bounds" and "Width, border and small n" of the
paper.  `N = |Edge n| = n(n-1)/2`, `h = ⌊N/2⌋`, `q = ⌊(1 - b_*²) N⌋` (`pfQ`), `J₃ = {q, h, N - q}`
(`pfJ3`), `W_n = φⁿ/√n`.

The three counting bounds `MixedBound`, `SparseBound`, `DenseBound` of `PfCountStmt.lean`
(proved in `PfCount.lean`) are explicit hypotheses of the main theorems; they are discharged in
`Headline.lean`.  All constants are absolute: they depend only on the constants `K₀, n₀` of these
three statements, never on `n`, the field or the padding.

* Numerics: `mixed_choose_lower` (Stirling and the Lipschitz bound for `G(x,y) = x H(y/x)`:
  `binom(c + r, c) ≥ 2^{-4K₀-12} 2^{E(b) n}/(4√n)`), `sparse_lower` (exponent `≈ 0.7008`),
  `dense_lower` (exponent `0.70`), `betaN_le_phi`.
* `same_type_bound`, `mixed_bound`: the three cases for shifted pairs with explicit constants.
* (A) `pf_half_cut_lower`, `pf_half_cut_lower_dims`, `pf_max_cut_lower`: `R_{Pf}(U, V) ≥ c β_n`
  for `dim U, dim V ≥ h`, over every infinite field.
* (B) `pf_three_cuts_lower` (`λ(J₃)`), `pf_all_cuts_lower` (`λ({0..N})`): `≥ c φⁿ/√n`; upper bound
  `pf_nested_upper` (a coordinate nested system on all indices, over every field).
* Top homogeneous component: `cutLE_of_top` (the `s`-degeneration `f^{(s)} = s^d f(X/s)`),
  `pf_three_cuts_lower_top`, `pf_all_cuts_lower_top`, `pf_width_lower_top`.
* (C) `pf_width_lower` (every field `F`, every padding `p`, every order, every invertible affine
  change of variables), `pf_roabp_upper` (the padded row-order program), and the packaged
  `Θ` statement `pf_width_theta`.
* Small `n`: `one_le_of_cutLE_coord` (every cut rank of `Pf_n` is at least one).
-/

namespace DetOrbit

open MvPolynomial Module Finset

section Numerics

/-- `log 0.673 ≤ -0.3960`. -/
lemma log0673_upper : Real.log 0.673 ≤ -0.3960 := by
  have h := (log_one_sub_bounds (x := 0.327) (by norm_num) (by norm_num) 16).2
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- `log 0.328 ≤ -1.1147`. -/
lemma log0328_upper : Real.log 0.328 ≤ -1.1147 := by
  have h := (log_one_sub_bounds (x := 0.344) (by norm_num) (by norm_num) 16).2
  have e : Real.log 0.328 = Real.log 0.656 - Real.log 2 := by
    rw [show (0.328 : ℝ) = 0.656 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hl := Real.log_two_gt_d9
  rw [e]
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- `φⁿ = 2^{(log₂ φ) n}`. -/
lemma phi_pow_eq (n : ℕ) : phi ^ n = (2 : ℝ) ^ (Real.logb 2 phi * n) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) phi_pos,
    Real.rpow_natCast]

/-- `log φ < 0.4813`. -/
lemma log_phi_lt : Real.log phi < 0.4813 := by
  have h1 := logb_phi_bounds.2
  have h2 := Real.log_two_lt_d9
  have h3 : Real.log phi = Real.logb 2 phi * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have h4 : 0 < Real.logb 2 phi := by linarith [logb_phi_bounds.1]
  rw [h3]; nlinarith

/-- `φⁿ = exp((log φ) n)`. -/
lemma phi_pow_exp (n : ℕ) : phi ^ n = Real.exp (Real.log phi * n) := by
  rw [Real.exp_mul, Real.exp_log phi_pos, Real.rpow_natCast]

lemma one_le_phi : 1 ≤ phi := by linarith [phi_gt]

/-- `2^{E(b₀) n} ≤ φⁿ`. -/
lemma two_rpow_Ef_b0_le (n : ℕ) : (2 : ℝ) ^ (Ef b0 * n) ≤ phi ^ n := by
  rw [phi_pow_eq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  exact mul_le_mul_of_nonneg_right Ef_b0_lt_logb_phi.le (Nat.cast_nonneg n)

/-- `β_n ≤ 24 φⁿ/√n` for `n ≥ 20`. -/
lemma betaN_le_phi {n : ℕ} (hn : 20 ≤ n) : (betaN n : ℝ) ≤ 24 * (phi ^ n / √n) := by
  have h := (betaN_bounds hn).2
  have h2 := two_rpow_Ef_b0_le n
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by
    have : (20 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  calc (betaN n : ℝ) ≤ 24 * (2 : ℝ) ^ (Ef b0 * n) / √n := h
    _ ≤ 24 * phi ^ n / √n := by gcongr
    _ = _ := by ring

/-- Floor bounds for `2 ⌊t/2⌋`. -/
lemma two_floor_half_bounds (t : ℝ) : t - 2 < ((2 * ⌊t / 2⌋₊ : ℕ) : ℝ) ∧
    (0 ≤ t → ((2 * ⌊t / 2⌋₊ : ℕ) : ℝ) ≤ t) := by
  push_cast
  refine ⟨by linarith [Nat.sub_one_lt_floor (t / 2)], fun ht => ?_⟩
  linarith [Nat.floor_le (show 0 ≤ t / 2 by linarith)]


/-- **Stirling estimate for the mixed bound.**  For `(a, b) = (a₀, b₀)` or `(a_*, b_*)`, with
`c = cntC a K₀ n`, `r = cntR a b n` and `n ≥ 100 (K₀ + 10)`:
`binom(c + r, c) ≥ 2^{E(b) n} / (2^{4K₀+12} · 4√n)`. -/
lemma mixed_choose_lower {a b : ℝ} (hab : (a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar))
    (K0 n : ℕ) (hn : 100 * (K0 + 10) ≤ n) :
    (2 : ℝ) ^ (Ef b * n) / ((2 : ℝ) ^ (4 * (K0 : ℝ) + 12) * (4 * √n)) ≤
      (((cntC a K0 n + cntR a b n).choose (cntC a K0 n) : ℕ) : ℝ) := by
  have hea : a = 1 - b := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hb : 0.7 ≤ b ∧ b ≤ 0.73 ∧ 0.12 ≤ a - 0.2 * b ∧ 0.06 ≤ 0.51 * b - a ∧ 0.27 ≤ a := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := b0_gt; have := b0_lt; have := a0_bounds
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have := bstar_gt; have := bstar_lt; have := astar_bounds
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hb1, hb2, hb3, hb4, ha1⟩ := hb
  have hN : (100 : ℝ) * (K0 + 10) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg K0
  set N : ℝ := (n : ℝ) with hNdef
  have hNpos : 0 < N := by linarith
  obtain ⟨hc1, hc2⟩ := two_floor_half_bounds (a * N - K0)
  have hc2 := hc2 (by nlinarith)
  obtain ⟨hr1, hr2⟩ := two_floor_half_bounds ((b - a) * N)
  have hr2 := hr2 (by nlinarith)
  have ec : cntC a K0 n = 2 * ⌊(a * N - K0) / 2⌋₊ := rfl
  have er : cntR a b n = 2 * ⌊(b - a) * N / 2⌋₊ := by rw [cntR, mul_div_assoc]
  rw [← ec] at hc1 hc2
  rw [show (b - a) * N / 2 = ((b - a) * N) / 2 by ring, ← er] at hr1 hr2
  set c := cntC a K0 n
  set r := cntR a b n
  have hx : ((c + r : ℕ) : ℝ) = c + r := by push_cast; ring
  have hcpos : 0 < (c : ℝ) := by nlinarith
  have hx0 : 0 < c + r := by
    have : (0 : ℝ) < ((c + r : ℕ) : ℝ) := by rw [hx]; positivity
    exact_mod_cast this
  have hxn : c + r ≤ n := by
    have : ((c + r : ℕ) : ℝ) ≤ n := by rw [hx]; nlinarith
    exact_mod_cast this
  have hnx : n ≤ 4 * (c + r) := by
    have : (n : ℝ) ≤ ((4 * (c + r) : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hy1 : 0.1 * ((c + r : ℕ) : ℝ) ≤ c := by rw [hx]; nlinarith
  have hy2 : (c : ℝ) ≤ 0.51 * ((c + r : ℕ) : ℝ) := by rw [hx]; nlinarith
  have hchoose := (choose_bounds_paper hx0 hxn hnx hy1 hy2).1
  have hlip := Gent_lipschitz_two (x := ((c + r : ℕ) : ℝ)) (y := c) (x' := b * N) (y' := a * N)
    (by rw [hx]; positivity) (by rw [hx]; nlinarith) (by rw [hx]; nlinarith) (by positivity)
    (by nlinarith) (by nlinarith)
  rw [Gent_smul hNpos] at hlip
  have hEf : b * Hb (a / b) = Ef b := by rw [Ef, hea]
  rw [hEf] at hlip
  have hd1 : |((c + r : ℕ) : ℝ) - b * N| ≤ K0 + 4 := by
    rw [hx, abs_le]; constructor <;> linarith
  have hd2 : |(c : ℝ) - a * N| ≤ K0 + 2 := by
    rw [abs_le]; constructor <;> linarith
  have hG : Ef b * N - (4 * K0 + 12) ≤ Gent ((c + r : ℕ) : ℝ) c := by
    have := (abs_le.mp hlip).1
    linarith
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  have h2 : (2 : ℝ) ^ (Ef b * N) / (2 : ℝ) ^ (4 * (K0 : ℝ) + 12) ≤
      (2 : ℝ) ^ Gent ((c + r : ℕ) : ℝ) c := by
    rw [← Real.rpow_sub two_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hG
  calc (2 : ℝ) ^ (Ef b * N) / ((2 : ℝ) ^ (4 * (K0 : ℝ) + 12) * (4 * √N))
      = (2 : ℝ) ^ (Ef b * N) / (2 : ℝ) ^ (4 * (K0 : ℝ) + 12) / (4 * √N) := by
        rw [div_div]
    _ ≤ (2 : ℝ) ^ Gent ((c + r : ℕ) : ℝ) c / (4 * √N) := by gcongr
    _ ≤ _ := hchoose

/-- **Estimate for the dense bound.**  `φⁿ/√n ≤ 2^{K₀+4} · 2^m / 4` for `m = cntD K₀ n`. -/
lemma dense_lower (K0 n : ℕ) (hn : 1 ≤ n) :
    phi ^ n / √n / (2 : ℝ) ^ (K0 + 4) ≤ (2 : ℝ) ^ cntD K0 n / 4 := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsN : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hN
  obtain ⟨hm1, -⟩ := two_floor_half_bounds ((0.70 : ℝ) * n - K0)
  have em : cntD K0 n = 2 * ⌊((0.70 : ℝ) * n - K0) / 2⌋₊ := rfl
  rw [← em] at hm1
  have hL := logb_phi_bounds.2
  have h1 : phi ^ n / √n ≤ phi ^ n := div_le_self (pow_nonneg phi_pos.le n) hsN
  have h2 : phi ^ n ≤ (2 : ℝ) ^ ((cntD K0 n : ℝ) + (K0 + 2)) := by
    rw [phi_pow_eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  rw [Real.rpow_add two_pos, Real.rpow_natCast,
    show ((K0 : ℝ) + 2) = ((K0 + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add]
  rw [pow_add] at h2
  have : (0 : ℝ) < 2 ^ cntD K0 n := by positivity
  nlinarith [pow_pos (two_pos : (0:ℝ) < 2) K0]

set_option maxHeartbeats 4000000 in
/-- **Estimate for the both-sparse bound.**  With `c = cntC a₀ K₀ n`, `r = cntR a₀ 0.74 n` and
`n ≥ 10⁴ (K₀ + 2)`: `binom(c, c/2) binom(r, c/2) ≥ e^{-(2K₀+3)}/3000 · φⁿ/√n`.  The exponent of
the left side is about `0.7008 n > (log₂ φ) n`; we use `C(2k, k) ≥ 4^k/(2k+1)`, the Stirling lower
bound for `C(r, k)` and `0.327 r ≤ k ≤ 0.328 r`. -/
lemma sparse_lower (K0 n : ℕ) (hn : 10000 * (K0 + 2) ≤ n) :
    Real.exp (-(2 * K0 + 3)) / 3000 * (phi ^ n / √n) ≤
      (((cntC a0 K0 n).choose (cntC a0 K0 n / 2) *
        (cntR a0 0.74 n).choose (cntC a0 K0 n / 2) : ℕ) : ℝ) := by
  obtain ⟨ha1, ha2⟩ := a0_bounds
  have hN : (10000 : ℝ) * (K0 + 2) ≤ n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg K0
  set N : ℝ := (n : ℝ) with hNdef
  have hNpos : 0 < N := by linarith
  have hA1 : 0.2928 * N ≤ a0 * N := by nlinarith
  have hA2 : a0 * N ≤ 0.2929 * N := by nlinarith
  set k := ⌊(a0 * N - K0) / 2⌋₊ with hkdef
  have ec : cntC a0 K0 n = 2 * k := rfl
  have ek : cntC a0 K0 n / 2 = k := by rw [ec]; omega
  rw [ek, ec]
  have hk1 : (a0 * N - K0) / 2 - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk2 : (k : ℝ) ≤ (a0 * N - K0) / 2 := Nat.floor_le (by linarith)
  obtain ⟨hr1, hr2⟩ := two_floor_half_bounds (((0.74 : ℝ) - a0) * N)
  have hr2 := hr2 (by nlinarith)
  have er : cntR a0 0.74 n = 2 * ⌊((0.74 : ℝ) - a0) * N / 2⌋₊ := by rw [cntR]
  rw [← er] at hr1 hr2
  set r := cntR a0 0.74 n
  have hrat1 : 0.327 * (r : ℝ) ≤ k := by nlinarith
  have hrat2 : (k : ℝ) ≤ 0.328 * r := by nlinarith
  have hkpos' : (0 : ℝ) < k := by linarith
  have hkpos : 0 < k := by exact_mod_cast hkpos'
  have hrpos' : (0 : ℝ) < r := by linarith
  have hkr' : (k : ℝ) < r := by linarith
  have hkr : k < r := by exact_mod_cast hkr'
  -- the central binomial coefficient
  have hC1 : (4 : ℝ) ^ k / (2 * k + 1) ≤ (((2 * k).choose k : ℕ) : ℝ) := by
    have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((4 ^ k : ℕ) : ℝ) ≤ (((2 * k + 1) * (2 * k).choose k : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the Stirling lower bound for `C(r, k)`
  have hS : 1 / √N ≤ √((r : ℝ) / (k * ((r : ℝ) - k))) := by
    rw [← sqrt_div_eq (by norm_num : (0:ℝ) ≤ 1)]
    apply Real.sqrt_le_sqrt
    have hYZ : 0 < (k : ℝ) * ((r : ℝ) - k) := by nlinarith
    rw [div_le_div_iff₀ hNpos hYZ]
    nlinarith [mul_le_mul (by linarith : (k : ℝ) ≤ N) (by linarith : (r : ℝ) - k ≤ r)
      (by linarith) (by linarith)]
  have hC2 : 0.3 * (1 / √N) * Real.exp (Gn r k) ≤ ((r.choose k : ℕ) : ℝ) := by
    refine le_trans ?_ (choose_bounds_num hkpos hkr).1
    rw [two_rpow_Gent hkpos' hkr']
    gcongr
  -- the entropy exponent
  have hG : (k : ℝ) * 1.1147 + ((r : ℝ) - k) * 0.3960 ≤ Gn r k := by
    have h1 : Real.log k ≤ Real.log 0.328 + Real.log r := by
      rw [← Real.log_mul (by norm_num) hrpos'.ne']
      exact Real.log_le_log hkpos' hrat2
    have h2 : Real.log ((r : ℝ) - k) ≤ Real.log 0.673 + Real.log r := by
      rw [← Real.log_mul (by norm_num) hrpos'.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have e : Gn r k = k * (Real.log r - Real.log k) +
        ((r : ℝ) - k) * (Real.log r - Real.log ((r : ℝ) - k)) := by unfold Gn; ring
    rw [e]
    have h3 := log0328_upper
    have h4 := log0673_upper
    have h5 : (k : ℝ) * 1.1147 ≤ k * (Real.log r - Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos'.le
    have h6 : ((r : ℝ) - k) * 0.3960 ≤ ((r : ℝ) - k) * (Real.log r - Real.log ((r : ℝ) - k)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have h4k : (4 : ℝ) ^ k = Real.exp (k * (2 * Real.log 2)) := by
    rw [Real.exp_nat_mul, show 2 * Real.log 2 = Real.log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
  have hl2 := Real.log_two_gt_d9
  have hE : 0.4843 * N - (2 * K0 + 3) ≤ k * (2 * Real.log 2) + Gn r k := by
    have : (k : ℝ) * (2 * 0.6931471803) ≤ k * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos'.le
    linarith
  have hlp := log_phi_lt
  have hexp : phi ^ n * (0.003 * N) * Real.exp (-(2 * K0 + 3)) ≤
      Real.exp (0.4843 * N - (2 * K0 + 3)) := by
    rw [phi_pow_exp, show 0.4843 * N - (2 * K0 + 3) =
      Real.log phi * N + (0.4843 - Real.log phi) * N + (-(2 * K0 + 3)) by ring,
      Real.exp_add, Real.exp_add]
    gcongr
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  have hsN : 0 < √N := Real.sqrt_pos.2 hNpos
  have h2k : (2 * k + 1 : ℝ) ≤ 2 * N := by linarith
  push_cast
  calc Real.exp (-(2 * K0 + 3)) / 3000 * (phi ^ n / √N)
      ≤ 0.3 / (2 * N * √N) * (phi ^ n * (0.003 * N) * Real.exp (-(2 * K0 + 3))) := by
        have e1 : 0.3 / (2 * N * √N) * (phi ^ n * (0.003 * N) * Real.exp (-(2 * K0 + 3))) =
            0.00045 * (Real.exp (-(2 * K0 + 3)) * (phi ^ n / √N)) := by
          field_simp; ring
        have hW : 0 ≤ Real.exp (-(2 * K0 + 3)) * (phi ^ n / √N) := by
          have := pow_pos phi_pos n; positivity
        rw [e1]
        linarith
    _ ≤ 0.3 / ((2 * k + 1) * √N) * Real.exp (k * (2 * Real.log 2) + Gn r k) := by
        refine mul_le_mul ?_ (hexp.trans (Real.exp_le_exp.mpr hE)) (by
          have := pow_pos phi_pos n; positivity) (by positivity)
        gcongr
    _ = (4 : ℝ) ^ k / (2 * k + 1) * (0.3 * (1 / √N) * Real.exp (Gn r k)) := by
        rw [h4k, Real.exp_add]; field_simp
    _ ≤ _ := by
        refine mul_le_mul hC1 hC2 (by positivity) (by positivity)

end Numerics

/-! ### Basic facts on the edge space and the Pfaffian polynomial -/

section Basics

variable {n : ℕ}

/-- `2 N + n = n²` for `N = |Edge n|`. -/
theorem two_mul_card_edge_add (n : ℕ) : 2 * Fintype.card (Edge n) + n = n * n := by
  classical
  have e1 : Fintype.card (Edge n) = (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card :=
    Fintype.card_subtype _
  have e2 : (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
    refine card_bij (fun p _ => p.swap) (by simp) (fun a _ b _ h => by simpa using h) ?_
    intro b hb
    exact ⟨b.swap, by simpa using hb, by simp⟩
  have e3 : (univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    rw [show (univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        univ.map ⟨fun i => (i, i), fun a b h => by simpa using h⟩ by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨i, h⟩
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        rw [← h1, ← h2]
        rfl]
    simp
  have e4 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (fun p => p.1 < p.2)
  have e5 := card_filter_add_card_filter_not
    (s := (univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2)) (fun p => p.2 < p.1)
  rw [filter_filter, filter_filter] at e5
  have e6 : (univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2 ∧ p.2 < p.1) =
      univ.filter fun p : Fin n × Fin n => p.2 < p.1 := by
    ext p; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
  have e7 : (univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2 ∧ ¬ p.2 < p.1) =
      univ.filter fun p : Fin n × Fin n => p.1 = p.2 := by
    ext p; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => le_antisymm (not_lt.mp h.2) (not_lt.mp h.1), fun h => by simp [h]⟩
  rw [e6, e7, e2, e3] at e5
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at e4
  omega

/-- `N = n(n-1)/2` as a real number: `|Edge n| = pfNr n`. -/
theorem card_edge_eq_pfNr (n : ℕ) : (Fintype.card (Edge n) : ℝ) = pfNr n := by
  have h := two_mul_card_edge_add n
  have h' : ((2 * Fintype.card (Edge n) + n : ℕ) : ℝ) = ((n * n : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  unfold pfNr
  linarith

/-- `Pf_n` is homogeneous of degree `n/2`: every monomial has total degree `n/2`. -/
theorem pfPoly_degree (K : Type*) [CommRing K] (n : ℕ) :
    ∀ μ ∈ (pfPoly K n).support, ∑ x, μ x = n / 2 := by
  have hw : IsWeightedHomogeneous (fun _ : Edge n => (1 : ℕ)) (pfPoly K n) (n / 2) := by
    unfold pfPoly pfaff
    refine IsWeightedHomogeneous.sum _ _ _ fun M hM => ?_
    rw [mem_pms] at hM
    have hdeg : n / 2 = 0 + ∑ e ∈ M, 1 := by
      have := card_eq_two_mul hM
      rw [card_univ, Fintype.card_fin] at this
      rw [zero_add, sum_const, smul_eq_mul, mul_one]
      omega
    rw [hdeg]
    refine IsWeightedHomogeneous.mul ?_ ?_
    · have := (isWeightedHomogeneous_one (R := K) (fun _ : Edge n => (1 : ℕ))).neg.pow
        (crossings M)
      simpa using this
    · refine IsWeightedHomogeneous.prod _ _ _ fun e he => ?_
      have hlt := hM.lt he
      simp only [altMat, hlt, dite_true]
      exact isWeightedHomogeneous_X K _ _
  intro μ hμ
  have := hw (mem_support_iff.mp hμ)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simpa [smul_eq_mul] using this

/-- `Pf_n` is defined over the integers: mapping the coefficients gives `Pf_n` again. -/
theorem map_pfPoly {F K : Type*} [CommRing F] [CommRing K] (φ : F →+* K) (n : ℕ) :
    MvPolynomial.map φ (pfPoly F n) = pfPoly K n := by
  unfold pfPoly
  rw [map_pfaff]
  refine pfaff_congr fun a _ b _ hab => ?_
  simp [altMat, hab]

/-- **Every cut rank of `Pf_n` is at least one** (paper, "Small n"): a bound
`R_{Pf}(K^G, K^H) ≤ w` on coordinate spaces forces `w ≥ 1` (Lemma `le:rim` with `c = r = 0`:
the empty index is admissible). -/
theorem one_le_of_cutLE_coord {K : Type*} [Field K] (hn : Even n) {G H : Finset (Edge n)}
    {w : ℕ} (h : CutLE (pfPoly K n) (coordSpace G) (coordSpace H) w) : 1 ≤ w := by
  classical
  have hpm : ∀ G' : Finset (Edge n), HasPM G' ∅ := fun G' =>
    ⟨∅, mem_pms.mpr ⟨by simp, by simp, by simp⟩, by simp⟩
  have := card_le_of_admissible (K := K) (c := 0) (r := 0) (by simp) (by simp) (by simp)
    (by simpa using hn) {(∅, ∅)} (fun p hp => by
      rw [mem_singleton] at hp
      subst hp
      refine ⟨empty_subset _, empty_subset _, fun P hP _ => ?_⟩
      rw [subset_empty] at hP
      subst hP
      have hc : ctr n 0 = ∅ := by ext v; simp [ctr]
      simp only [image_empty, union_empty, sdiff_empty, hc]
      exact ⟨hpm _, hpm _⟩) h
  simpa using this

end Basics

/-! ### The top homogeneous component (paper, "Width, border and small n") -/

section Top

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma restr_C_mul (c : K) (f : MvPolynomial ι K) (Z : ι → K) {m m' : ℕ} (A : Fin m → ι → K)
    (B : Fin m' → ι → K) : restr (C c * f) Z A B = C c * restr f Z A B := by
  rw [restr, restr, map_mul, aeval_C, algebraMap_eq]

omit [Fintype ι] in
lemma restr_aeval_smul (t : K) (f : MvPolynomial ι K) (Z : ι → K) {m m' : ℕ}
    (A : Fin m → ι → K) (B : Fin m' → ι → K) :
    restr (aeval (fun x => C t * X x) f) Z A B =
      restr f (t • Z) (fun i => t • A i) (fun j => t • B j) := by
  rw [restr, restr, aeval_aeval']
  refine congrArg (fun g => aeval g f) (funext fun x => ?_)
  simp only [map_mul, aeval_C, aeval_X, algebraMap_eq, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_assoc]

omit [Fintype ι] in
lemma map_eval_aeval_lift (s : K) (F : MvPolynomial ι (Polynomial K)) (Z : ι → K) {m m' : ℕ}
    (A : Fin m → ι → K) (B : Fin m' → ι → K) :
    MvPolynomial.map (Polynomial.evalRingHom s)
      (aeval (fun x => C (Polynomial.C (Z x)) + ∑ i, C (Polynomial.C (A i x)) * X (Sum.inl i) +
        ∑ j, C (Polynomial.C (B j x)) * X (Sum.inr j)) F) =
      restr (MvPolynomial.map (Polynomial.evalRingHom s) F) Z A B := by
  rw [restr, map_aeval, coe_eval₂Hom, aeval_def, eval₂_map]
  congr 1
  · exact RingHom.ext fun p => by simp [MvPolynomial.algebraMap_eq]
  · funext x
    simp [map_add, map_sum, map_mul]

/-- **Degeneration to the top homogeneous component.**  Let `g` be homogeneous of degree `d`
and let every monomial of `f - g` have degree `< d`.  If `R_f(U, V) ≤ w`, then `R_g(U, V) ≤ w`.
As in the paper: `f^{(s)}(X) = s^d f(X/s)` satisfies the same bound for `s ≠ 0` (replace `Z`,
`A`, `B` by `Z/s`, `A/s`, `B/s`), its coefficients are polynomials in `s`, and `f^{(0)} = g`;
conclude with `sep_map_eval_zero`. -/
theorem cutLE_of_top [Infinite K] {f g : MvPolynomial ι K} {d : ℕ}
    (hg : ∀ μ ∈ g.support, ∑ x, μ x = d) (hfg : ∀ μ ∈ (f - g).support, ∑ x, μ x < d)
    {U V : Submodule K (ι → K)} {w : ℕ} (h : CutLE f U V w) : CutLE g U V w := by
  classical
  intro Z m m' A B hA hB
  have hdeg : ∀ μ ∈ f.support, ∑ x, μ x ≤ d := by
    intro μ hμ
    by_cases hgμ : μ ∈ g.support
    · exact (hg μ hgμ).le
    · refine (hfg μ ?_).le
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hgμ, sub_zero]
      exact MvPolynomial.mem_support_iff.mp hμ
  let Ft : MvPolynomial ι (Polynomial K) := ∑ μ ∈ f.support,
    monomial μ (Polynomial.C (f.coeff μ) * Polynomial.X ^ (d - ∑ x, μ x))
  have hev : ∀ s : K, MvPolynomial.map (Polynomial.evalRingHom s) Ft =
      ∑ μ ∈ f.support, monomial μ (f.coeff μ * s ^ (d - ∑ x, μ x)) := by
    intro s
    simp [Ft, map_sum, map_monomial]
  have h0 : MvPolynomial.map (Polynomial.evalRingHom 0) Ft = g := by
    rw [hev]
    ext ν
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_ite_eq']
    by_cases hν : ν ∈ f.support
    · simp only [hν, ↓reduceIte]
      rcases (hdeg ν hν).lt_or_eq with hlt | heq
      · rw [zero_pow (by omega), mul_zero]
        by_contra hne
        exact absurd (hg ν (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))) hlt.ne
      · rw [heq, Nat.sub_self, pow_zero, mul_one]
        by_contra hne
        have : ν ∈ (f - g).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub]; exact sub_ne_zero.mpr hne
        exact absurd (hfg ν this) (by omega)
    · simp only [hν, ↓reduceIte]
      by_contra hne
      have hgν := hg ν (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
      have : ν ∈ (f - g).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hν, zero_sub, neg_ne_zero]
        exact Ne.symm hne
      exact absurd (hfg ν this) (by omega)
  have hs : ∀ s : K, s ≠ 0 → MvPolynomial.map (Polynomial.evalRingHom s) Ft =
      C (s ^ d) * aeval (fun x => C s⁻¹ * X x) f := by
    intro s hs
    rw [hev]
    conv_rhs => rw [f.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun μ hμ => ?_
    have ht := aeval_torus (wt := fun _ : ι => 1) (f := monomial μ (f.coeff μ))
      (e := ∑ x, μ x) (fun ν hν => by
        have := support_monomial_subset hν
        rw [mem_singleton] at this
        subst this
        simp) s⁻¹
    simp only [pow_one] at ht
    rw [ht, ← mul_assoc, ← C_mul, C_mul_monomial, inv_pow,
      ← pow_sub₀ s hs (hdeg μ hμ), mul_comm]
  have := sep_map_eval_zero (S := Set.range Sum.inl) (w := w)
    (g := aeval (fun x => C (Polynomial.C (Z x)) + ∑ i, C (Polynomial.C (A i x)) * X (Sum.inl i) +
        ∑ j, C (Polynomial.C (B j x)) * X (Sum.inr j)) Ft) (fun s hs0 => by
      rw [map_eval_aeval_lift, hs s hs0, restr_C_mul, restr_aeval_smul]
      exact (h _ _ _ _ _ (fun i => U.smul_mem _ (hA i)) (fun j => V.smul_mem _ (hB j))).C_mul _)
  rwa [map_eval_aeval_lift, h0] at this

end Top

/-! ### Constants, sizes and the three indices -/

section Sizes

/-- `b₀² = 1/2`. -/
lemma b0_sq : b0 ^ 2 = 1 / 2 := by
  rw [b0_eq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `2a₀ - a₀² = 1/2`. -/
lemma two_a0_sub : 2 * a0 - a0 ^ 2 = 1 / 2 := by
  have h := b0_sq
  unfold a0; linear_combination (-1 : ℝ) * h

/-- `2a_* - a_*² = 1 - b_*²`. -/
lemma two_astar_sub : 2 * astar - astar ^ 2 = 1 - bstar ^ 2 := by unfold astar; ring

lemma bstar_sq_bounds : 0.5236 < bstar ^ 2 ∧ bstar ^ 2 < 0.5238 := by
  have := bstar_gt; have := bstar_lt; have := bstar_root
  constructor <;> nlinarith

lemma pfNr_nonneg (n : ℕ) : 0 ≤ pfNr n := by rw [← card_edge_eq_pfNr]; positivity

/-- `q = ⌊(1 - b_*²) N⌋`, `N = |Edge n|`. -/
noncomputable def pfQ (n : ℕ) : ℕ := ⌊(1 - bstar ^ 2) * (Fintype.card (Edge n) : ℝ)⌋₊

/-- The three indices `J₃ = {q, h, N - q}` with `h = ⌊N/2⌋`. -/
noncomputable def pfJ3 (n : ℕ) : Finset ℕ :=
  {pfQ n, Fintype.card (Edge n) / 2, Fintype.card (Edge n) - pfQ n}

lemma half_ge (n : ℕ) : (1 / 2) * pfNr n - 1 ≤ ((Fintype.card (Edge n) / 2 : ℕ) : ℝ) := by
  rw [← card_edge_eq_pfNr]
  have h : Fintype.card (Edge n) ≤ 2 * (Fintype.card (Edge n) / 2) + 1 := by omega
  have h' : (Fintype.card (Edge n) : ℝ) ≤ 2 * ((Fintype.card (Edge n) / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast h
  linarith

lemma two_pfQ_le (n : ℕ) : 2 * pfQ n ≤ Fintype.card (Edge n) := by
  have h1 := bstar_sq_bounds
  have h2 : (pfQ n : ℝ) ≤ (1 - bstar ^ 2) * (Fintype.card (Edge n) : ℝ) :=
    Nat.floor_le (by nlinarith [(Nat.cast_nonneg (Fintype.card (Edge n)) : (0:ℝ) ≤ _)])
  have h3 : ((2 * pfQ n : ℕ) : ℝ) ≤ (Fintype.card (Edge n) : ℝ) := by
    push_cast; nlinarith [(Nat.cast_nonneg (Fintype.card (Edge n)) : (0:ℝ) ≤ _)]
  exact_mod_cast h3

lemma pfQ_ge (n : ℕ) : (1 - bstar ^ 2) * pfNr n - 1 ≤ (pfQ n : ℝ) := by
  rw [← card_edge_eq_pfNr]
  exact (Nat.sub_one_lt_floor _).le

lemma card_sub_pfQ_ge (n : ℕ) :
    bstar ^ 2 * pfNr n - 1 ≤ ((Fintype.card (Edge n) - pfQ n : ℕ) : ℝ) := by
  have h1 := bstar_sq_bounds
  have hle : pfQ n ≤ Fintype.card (Edge n) := by have := two_pfQ_le n; omega
  rw [Nat.cast_sub hle, ← card_edge_eq_pfNr]
  have h2 : (pfQ n : ℝ) ≤ (1 - bstar ^ 2) * (Fintype.card (Edge n) : ℝ) :=
    Nat.floor_le (by nlinarith [(Nat.cast_nonneg (Fintype.card (Edge n)) : (0:ℝ) ≤ _)])
  linarith

end Sizes

/-! ### The three counting cases with explicit constants -/

section Cases

universe u

/-- **Same type** (both dense or both sparse): if `|G|, |H| ≥ N/2 - 1`, then
`R_{Pf}(K^G, K^H) ≥ c φⁿ/√n` for `n ≥ n₁`, from `DenseBound` (`2^m/4`, `m ≈ 0.70 n`) or
`SparseBound` (exponent `≈ 0.7008 > log₂ φ`). -/
theorem same_type_bound (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∃ n1 : ℕ, ∀ n : ℕ, n1 ≤ n → Even n → ∀ (K : Type u) [Field K]
      (G H : Finset (Edge n)) (w : ℕ), IsShiftedE G → IsShiftedE H →
      (IsDenseE G ↔ IsDenseE H) →
      (1 / 2) * pfNr n - 1 ≤ G.card → (1 / 2) * pfNr n - 1 ≤ H.card →
      CutLE (pfPoly K n) (coordSpace G) (coordSpace H) w → c * (phi ^ n / √n) ≤ w := by
  obtain ⟨Ks, ns, hSB⟩ := hS
  obtain ⟨Kd, nd, hDB⟩ := hD
  refine ⟨min (3 / 4 * (Real.exp (-(2 * Ks + 3)) / 3000)) (1 / 2 ^ (Kd + 4)), by positivity,
    max (max ns nd) (10000 * (Ks + 2)), ?_⟩
  intro n hn hev K _ G H w hG hH hiff hGc hHc hcut
  have hn1 : ns ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : nd ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 10000 * (Ks + 2) ≤ n := le_trans (le_max_right _ _) hn
  have hW : 0 ≤ phi ^ n / √n := by have := pow_pos phi_pos n; positivity
  have hp := pfNr_nonneg n
  by_cases hd : IsDenseE G
  · have h := hDB n hn2 hev K G H w hG hH hd (hiff.mp hd) (by nlinarith) (by nlinarith) hcut
    have h' := dense_lower Kd n (by omega)
    calc min (3 / 4 * (Real.exp (-(2 * Ks + 3)) / 3000)) (1 / 2 ^ (Kd + 4)) * (phi ^ n / √n)
        ≤ 1 / 2 ^ (Kd + 4) * (phi ^ n / √n) := by gcongr; exact min_le_right _ _
      _ = phi ^ n / √n / 2 ^ (Kd + 4) := by ring
      _ ≤ _ := h'.trans h
  · have hdH : ¬ IsDenseE H := fun h => hd (hiff.mpr h)
    have h := hSB n hn1 hev K G H w hG hH hd hdH (by rw [two_a0_sub]; exact hGc)
      (by rw [two_a0_sub]; exact hHc) hcut
    have h' := sparse_lower Ks n hn3
    calc min (3 / 4 * (Real.exp (-(2 * Ks + 3)) / 3000)) (1 / 2 ^ (Kd + 4)) * (phi ^ n / √n)
        ≤ 3 / 4 * (Real.exp (-(2 * Ks + 3)) / 3000) * (phi ^ n / √n) := by
          gcongr; exact min_le_left _ _
      _ = 3 / 4 * (Real.exp (-(2 * Ks + 3)) / 3000 * (phi ^ n / √n)) := by ring
      _ ≤ _ := le_trans (by gcongr) h

/-- **Mixed pair** (sparse first, dense second) at `(a₀, b₀)` or `(a_*, b_*)`:
`R_{Pf}(K^G, K^H) ≥ c 2^{E(b) n}/√n` for `n ≥ n₁`, from `MixedBound` (`(3/4) binom(m, c)`) and
Stirling (`mixed_choose_lower`). -/
theorem mixed_bound (hM : MixedBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∃ n1 : ℕ, ∀ a b : ℝ, ((a = a0 ∧ b = b0) ∨ (a = astar ∧ b = bstar)) →
      ∀ n : ℕ, n1 ≤ n → Even n → ∀ (K : Type u) [Field K] (G H : Finset (Edge n)) (w : ℕ),
      IsShiftedE G → IsShiftedE H → ¬ IsDenseE G → IsDenseE H →
      (2 * a - a ^ 2) * pfNr n - 1 ≤ G.card → b ^ 2 * pfNr n - 1 ≤ H.card →
      CutLE (pfPoly K n) (coordSpace G) (coordSpace H) w →
      c * ((2 : ℝ) ^ (Ef b * n) / √n) ≤ w := by
  obtain ⟨K0, n0, hMB⟩ := hM
  refine ⟨3 / (16 * (2 : ℝ) ^ (4 * (K0 : ℝ) + 12)), by positivity, max n0 (100 * (K0 + 10)), ?_⟩
  intro a b hab n hn hev K _ G H w hG hH hdG hdH hGc hHc hcut
  have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 100 * (K0 + 10) ≤ n := le_trans (le_max_right _ _) hn
  have h := hMB a b hab n hn0 hev K G H w hG hH hdG hdH hGc hHc hcut
  have h' := mixed_choose_lower hab K0 n hn1
  have hN : (0 : ℝ) < n := by
    have : (1000 : ℝ) ≤ n := by exact_mod_cast (show 1000 ≤ n by omega)
    linarith
  have hsN : 0 < √(n : ℝ) := Real.sqrt_pos.2 hN
  calc 3 / (16 * (2 : ℝ) ^ (4 * (K0 : ℝ) + 12)) * ((2 : ℝ) ^ (Ef b * n) / √n)
      = 3 / 4 * ((2 : ℝ) ^ (Ef b * n) / ((2 : ℝ) ^ (4 * (K0 : ℝ) + 12) * (4 * √n))) := by
        field_simp; ring
    _ ≤ 3 / 4 * (((cntC a K0 n + cntR a b n).choose (cntC a K0 n) : ℕ) : ℝ) := by gcongr
    _ ≤ w := h

end Cases

/-! ### Theorem `th:pf` (A): the half cut, lower bound -/

section HalfCut

universe u

lemma betaN_le_two_pow (n : ℕ) : betaN n ≤ 2 ^ n := by
  unfold betaN
  refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  refine Nat.floor_le_of_le ?_
  have := b0_lt
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Theorem `th:pf` (A), lower bound, in the strong form.**  There is an absolute `c > 0` such
that for every even `n ≥ 2`, every infinite field `K` (in particular every algebraically closed
`K`) and all subspaces `U, V ⊆ Alt_n(K)` of dimension at least `h = ⌊N/2⌋`,
`R_{Pf}(U, V) ≤ w` implies `c β_n ≤ w`.

Proof as in the paper: `pfshift` gives shifted graphs `G, H` with `|G|, |H| ≥ N/2 - 1`; if they
have the same type the bound is `Ω(φⁿ/√n) = Ω(β_n)`; otherwise the mixed estimate at
`(a₀, b₀)` applies (after transposing, if the sparse graph is the second one), since
`2a₀ - a₀² = b₀² = 1/2`, and gives `Ω(2^{E(b₀) n}/√n) = Ω(β_n)`.  Sizes `n < n₁` use `w ≥ 1`. -/
theorem pf_half_cut_lower (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (U V : Submodule K (Edge n → K)) (w : ℕ),
      Fintype.card (Edge n) / 2 ≤ finrank K U → Fintype.card (Edge n) / 2 ≤ finrank K V →
      CutLE (pfPoly K n) U V w → c * betaN n ≤ w := by
  obtain ⟨c1, hc1, n1, h1⟩ := same_type_bound hS hD
  obtain ⟨c2, hc2, n2, h2⟩ := mixed_bound hM
  set n3 := max (max n1 n2) 20
  refine ⟨min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3), by positivity, ?_⟩
  intro n hn2 hev K _ _ U V w hU hV hcut
  obtain ⟨G, H, hGc, hHc, hG, hH, hGH⟩ := pfshift hcut
  have hGs : (1 / 2) * pfNr n - 1 ≤ G.card := by
    rw [hGc]; exact (half_ge n).trans (by exact_mod_cast hU)
  have hHs : (1 / 2) * pfNr n - 1 ≤ H.card := by
    rw [hHc]; exact (half_ge n).trans (by exact_mod_cast hV)
  have hb0 : (0 : ℝ) ≤ betaN n := Nat.cast_nonneg _
  by_cases hsmall : n < n3
  · have h1w : (1 : ℝ) ≤ w := by exact_mod_cast one_le_of_cutLE_coord hev hGH
    have hb : (betaN n : ℝ) ≤ 2 ^ n3 := by
      have : betaN n ≤ 2 ^ n3 :=
        (betaN_le_two_pow n).trans (Nat.pow_le_pow_right (by norm_num) hsmall.le)
      exact_mod_cast this
    calc min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3) * (betaN n : ℝ)
        ≤ 1 / 2 ^ n3 * (betaN n : ℝ) := by gcongr; exact min_le_right _ _
      _ ≤ 1 / 2 ^ n3 * 2 ^ n3 := by gcongr
      _ = 1 := by field_simp
      _ ≤ w := h1w
  · rw [not_lt] at hsmall
    have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hn2' : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    have hn20 : 20 ≤ n := le_trans (le_max_right _ _) hsmall
    have hβ := betaN_le_phi hn20
    have hβ0 := (betaN_bounds hn20).2
    have hsame : (IsDenseE G ↔ IsDenseE H) → min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3) *
        (betaN n : ℝ) ≤ w := fun hiff => by
      have := h1 n hn1 hev K G H w hG hH hiff hGs hHs hGH
      calc min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3) * (betaN n : ℝ)
          ≤ c1 / 24 * (betaN n : ℝ) := by
            gcongr; exact (min_le_left _ _).trans (min_le_left _ _)
        _ ≤ c1 / 24 * (24 * (phi ^ n / √n)) := by gcongr
        _ = c1 * (phi ^ n / √n) := by ring
        _ ≤ w := this
    have hmix : ∀ G' H' : Finset (Edge n), IsShiftedE G' → IsShiftedE H' → ¬ IsDenseE G' →
        IsDenseE H' → (1 / 2) * pfNr n - 1 ≤ G'.card → (1 / 2) * pfNr n - 1 ≤ H'.card →
        CutLE (pfPoly K n) (coordSpace G') (coordSpace H') w →
        min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3) * (betaN n : ℝ) ≤ w := by
      intro G' H' hG' hH' hd1 hd2 hc1' hc2' hcut'
      have := h2 a0 b0 (Or.inl ⟨rfl, rfl⟩) n hn2' hev K G' H' w hG' hH' hd1 hd2
        (by rw [two_a0_sub]; exact hc1') (by rw [b0_sq]; exact hc2') hcut'
      calc min (min (c1 / 24) (c2 / 24)) (1 / 2 ^ n3) * (betaN n : ℝ)
          ≤ c2 / 24 * (betaN n : ℝ) := by
            gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
        _ ≤ c2 / 24 * (24 * (2 : ℝ) ^ (Ef b0 * n) / √n) := by gcongr
        _ = c2 * ((2 : ℝ) ^ (Ef b0 * n) / √n) := by ring
        _ ≤ w := this
    by_cases hdG : IsDenseE G <;> by_cases hdH : IsDenseE H
    · exact hsame (iff_of_true hdG hdH)
    · exact hmix H G hH hG hdH hdG hHs hGs hGH.symm
    · exact hmix G H hG hH hdG hdH hGs hHs hGH
    · exact hsame (iff_of_false hdG hdH)

/-- **Theorem `th:pf` (A), lower bounds for `m(h, h)` and `m(h, N - h)`.** -/
theorem pf_half_cut_lower_dims (hM : MixedBound.{u}) (hS : SparseBound.{u})
    (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (U V : Submodule K (Edge n → K)) (w : ℕ),
      finrank K U = Fintype.card (Edge n) / 2 →
      (finrank K V = Fintype.card (Edge n) / 2 ∨
        finrank K V = Fintype.card (Edge n) - Fintype.card (Edge n) / 2) →
      CutLE (pfPoly K n) U V w → c * betaN n ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_half_cut_lower hM hS hD
  refine ⟨c, hc, fun n hn hev K _ _ U V w hU hV hcut => h n hn hev K U V w hU.ge ?_ hcut⟩
  rcases hV with hV | hV <;> omega

/-- **Theorem `th:pf` (A), lower bound for `max_j m(j, N - j)`:** at the index `j = h` every
pair of dimensions `(j, N - j)` has `R_{Pf} ≥ c β_n`. -/
theorem pf_max_cut_lower (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∃ j ≤ Fintype.card (Edge n),
      ∀ (K : Type u) [Field K] [Infinite K] (U V : Submodule K (Edge n → K)) (w : ℕ),
      finrank K U = j → finrank K V = Fintype.card (Edge n) - j →
      CutLE (pfPoly K n) U V w → c * betaN n ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_half_cut_lower_dims hM hS hD
  exact ⟨c, hc, fun n hn hev => ⟨Fintype.card (Edge n) / 2, Nat.div_le_self _ _,
    fun K _ _ U V w hU hV hcut => h n hn hev K U V w hU (Or.inr hV) hcut⟩⟩

end HalfCut

/-! ### Theorem `th:pf` (B): three cuts, lower bound -/

section ThreeCuts

universe u

/-- **Theorem `th:pf` (B), lower bound for `λ(J₃)`.**  There is an absolute `c > 0` such that for
every even `n ≥ 2`, every infinite field `K` (in particular every algebraically closed `K`) and
every nested system `(U_j, V_j)_{j ∈ J₃}` (`dim U_j = j`, `dim V_j = N - j`, `U` increasing,
`V` decreasing, no other condition) with `R_{Pf}(U_j, V_j) ≤ w` for `j ∈ J₃ = {q, h, N - q}`:
`c φⁿ/√n ≤ w`.

Proof as in the paper: one application of `pfshift_nested` to the whole system; if the two
graphs at `h` have the same type, `same_type_bound`; otherwise move to `q` (if the increasing side
is sparse at `h`) or to `N - q` (if the decreasing side is), where the sparse side stays sparse and
the dense side stays dense, with sizes `≥ (2a_* - a_*²) N - 1` and `≥ b_*² N - 1`; the mixed
estimate at `(a_*, b_*)` gives `c 2^{E(b_*) n}/√n = c φⁿ/√n`. -/
theorem pf_three_cuts_lower (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (U V : ℕ → Submodule K (Edge n → K)) (w : ℕ),
      (∀ j ∈ pfJ3 n, finrank K (U j) = j) →
      (∀ j ∈ pfJ3 n, finrank K (V j) = Fintype.card (Edge n) - j) →
      (∀ i ∈ pfJ3 n, ∀ j ∈ pfJ3 n, i ≤ j → U i ≤ U j) →
      (∀ i ∈ pfJ3 n, ∀ j ∈ pfJ3 n, i ≤ j → V j ≤ V i) →
      (∀ j ∈ pfJ3 n, CutLE (pfPoly K n) (U j) (V j) w) → c * (phi ^ n / √n) ≤ w := by
  obtain ⟨c1, hc1, n1, h1⟩ := same_type_bound hS hD
  obtain ⟨c2, hc2, n2, h2⟩ := mixed_bound hM
  set n3 := max n1 n2
  refine ⟨min (min c1 c2) (1 / phi ^ n3), by have := phi_pos; positivity, ?_⟩
  intro n hn2 hev K _ _ U V w hUd hVd hUm hVm hcut
  set N := Fintype.card (Edge n) with hNdef
  set q := pfQ n
  set h := N / 2
  have hqN : 2 * q ≤ N := two_pfQ_le n
  have hqh : q ≤ h := by omega
  have hhq : h ≤ N - q := by omega
  have mq : q ∈ pfJ3 n := by simp [pfJ3, q]
  have mh : h ∈ pfJ3 n := by simp [pfJ3, h, N]
  have mNq : N - q ∈ pfJ3 n := by simp [pfJ3, q, N]
  obtain ⟨G, H, hGH⟩ := pfshift_nested hUm hVm hcut
  obtain ⟨hGh, hHh, hGsh, hHsh, hcuth, hnest_h⟩ := hGH h mh
  obtain ⟨hGq, hHq, hGsq, hHsq, hcutq, hnest_q⟩ := hGH q mq
  obtain ⟨hGNq, hHNq, hGsNq, hHsNq, hcutNq, -⟩ := hGH (N - q) mNq
  have hW : 0 ≤ phi ^ n / √n := by have := pow_pos phi_pos n; positivity
  by_cases hsmall : n < n3
  · have h1w : (1 : ℝ) ≤ w := by exact_mod_cast one_le_of_cutLE_coord hev hcuth
    have hsN : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
    have hp : phi ^ n / √n ≤ phi ^ n3 :=
      (div_le_self (pow_nonneg phi_pos.le n) hsN).trans
        (pow_le_pow_right₀ one_le_phi hsmall.le)
    calc min (min c1 c2) (1 / phi ^ n3) * (phi ^ n / √n)
        ≤ 1 / phi ^ n3 * (phi ^ n / √n) := by gcongr; exact min_le_right _ _
      _ ≤ 1 / phi ^ n3 * phi ^ n3 :=
          mul_le_mul_of_nonneg_left hp (by have := pow_pos phi_pos n3; positivity)
      _ = 1 := by have := pow_pos phi_pos n3; field_simp
      _ ≤ w := h1w
  rw [not_lt] at hsmall
  have hn1 : n1 ≤ n := le_trans (le_max_left _ _) hsmall
  have hn2' : n2 ≤ n := le_trans (le_max_right _ _) hsmall
  have hc_le1 : min (min c1 c2) (1 / phi ^ n3) ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le2 : min (min c1 c2) (1 / phi ^ n3) ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hEs : (2 : ℝ) ^ (Ef bstar * n) = phi ^ n := by rw [Ef_bstar, phi_pow_eq]
  have hmix : ∀ G' H' : Finset (Edge n), IsShiftedE G' → IsShiftedE H' → ¬ IsDenseE G' →
      IsDenseE H' → (1 - bstar ^ 2) * pfNr n - 1 ≤ G'.card → bstar ^ 2 * pfNr n - 1 ≤ H'.card →
      CutLE (pfPoly K n) (coordSpace G') (coordSpace H') w →
      min (min c1 c2) (1 / phi ^ n3) * (phi ^ n / √n) ≤ w := by
    intro G' H' hG' hH' hd1 hd2 hc1' hc2' hcut'
    have := h2 astar bstar (Or.inr ⟨rfl, rfl⟩) n hn2' hev K G' H' w hG' hH' hd1 hd2
      (by rw [two_astar_sub]; exact hc1') hc2' hcut'
    rw [hEs] at this
    exact le_trans (by gcongr) this
  -- sizes
  have hsh1 : (1 / 2) * pfNr n - 1 ≤ (G h).card := by rw [hGh, hUd h mh]; exact half_ge n
  have hsh2 : (1 / 2) * pfNr n - 1 ≤ (H h).card := by
    rw [hHh, hVd h mh]
    refine (half_ge n).trans ?_
    exact_mod_cast (show h ≤ N - h by omega)
  have hsq1 : (1 - bstar ^ 2) * pfNr n - 1 ≤ (G q).card := by rw [hGq, hUd q mq]; exact pfQ_ge n
  have hsq2 : bstar ^ 2 * pfNr n - 1 ≤ (H q).card := by rw [hHq, hVd q mq]; exact card_sub_pfQ_ge n
  have hsN1 : (1 - bstar ^ 2) * pfNr n - 1 ≤ (H (N - q)).card := by
    rw [hHNq, hVd (N - q) mNq, show N - (N - q) = q by omega]; exact pfQ_ge n
  have hsN2 : bstar ^ 2 * pfNr n - 1 ≤ (G (N - q)).card := by
    rw [hGNq, hUd (N - q) mNq]; exact card_sub_pfQ_ge n
  by_cases hdG : IsDenseE (G h) <;> by_cases hdH : IsDenseE (H h)
  · exact le_trans (by gcongr) (h1 n hn1 hev K _ _ w hGsh hHsh (iff_of_true hdG hdH) hsh1 hsh2 hcuth)
  · -- increasing side dense, decreasing side sparse at `h`: move to `N - q`
    obtain ⟨hG1, hH1⟩ := hnest_h (N - q) mNq hhq
    exact hmix _ _ hHsNq hGsNq (not_isDenseE_anti hH1 hdH) (hdG.mono hG1) hsN1 hsN2 hcutNq.symm
  · -- increasing side sparse at `h`: move to `q`
    obtain ⟨hG1, hH1⟩ := hnest_q h mh hqh
    exact hmix _ _ hGsq hHsq (not_isDenseE_anti hG1 hdG) (hdH.mono hH1) hsq1 hsq2 hcutq
  · exact le_trans (by gcongr) (h1 n hn1 hev K _ _ w hGsh hHsh (iff_of_false hdG hdH) hsh1 hsh2 hcuth)

/-- **Theorem `th:pf` (B), lower bound for `λ({0, …, N})`:** the same bound for nested systems
on all indices, which contain `J₃`. -/
theorem pf_all_cuts_lower (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (U V : ℕ → Submodule K (Edge n → K)) (w : ℕ),
      (∀ j ≤ Fintype.card (Edge n), finrank K (U j) = j) →
      (∀ j ≤ Fintype.card (Edge n), finrank K (V j) = Fintype.card (Edge n) - j) →
      (∀ i j, i ≤ j → j ≤ Fintype.card (Edge n) → U i ≤ U j) →
      (∀ i j, i ≤ j → j ≤ Fintype.card (Edge n) → V j ≤ V i) →
      (∀ j ≤ Fintype.card (Edge n), CutLE (pfPoly K n) (U j) (V j) w) →
      c * (phi ^ n / √n) ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_three_cuts_lower hM hS hD
  refine ⟨c, hc, fun n hn hev K _ _ U V w hU hV hUm hVm hcut => ?_⟩
  have hJ : ∀ j ∈ pfJ3 n, j ≤ Fintype.card (Edge n) := by
    have := two_pfQ_le n
    intro j hj
    simp only [pfJ3, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> omega
  exact h n hn hev K U V w (fun j hj => hU j (hJ j hj)) (fun j hj => hV j (hJ j hj))
    (fun i _ j hj hij => hUm i j hij (hJ j hj)) (fun i _ j hj hij => hVm i j hij (hJ j hj))
    (fun j hj => hcut j (hJ j hj))

end ThreeCuts

/-! ### Item (C): the width of ROABPs in affine orbits, lower bounds -/

section Width

universe u

/-- **Theorem `th:pf` (B) for polynomials with top component `Pf_n`** (paper, "Top homogeneous
component"): the lower bound of `pf_all_cuts_lower` holds for every polynomial `f` on the edges
whose highest homogeneous component is `Pf_n`, i.e. every monomial of `f - Pf_n` has degree
`< n/2`. -/
theorem pf_all_cuts_lower_top (hM : MixedBound.{u}) (hS : SparseBound.{u})
    (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (f : MvPolynomial (Edge n) K), (∀ μ ∈ (f - pfPoly K n).support, ∑ e, μ e < n / 2) →
      ∀ (U V : ℕ → Submodule K (Edge n → K)) (w : ℕ),
      (∀ j ≤ Fintype.card (Edge n), finrank K (U j) = j) →
      (∀ j ≤ Fintype.card (Edge n), finrank K (V j) = Fintype.card (Edge n) - j) →
      (∀ i j, i ≤ j → j ≤ Fintype.card (Edge n) → U i ≤ U j) →
      (∀ i j, i ≤ j → j ≤ Fintype.card (Edge n) → V j ≤ V i) →
      (∀ j ≤ Fintype.card (Edge n), CutLE f (U j) (V j) w) →
      c * (phi ^ n / √n) ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_all_cuts_lower hM hS hD
  exact ⟨c, hc, fun n hn hev K _ _ f hf U V w hU hV hUm hVm hcut =>
    h n hn hev K U V w hU hV hUm hVm fun j hj =>
      cutLE_of_top (pfPoly_degree K n) hf (hcut j hj)⟩

/-- **Theorem `th:pf` (B), three cuts, for polynomials with top component `Pf_n`.** -/
theorem pf_three_cuts_lower_top (hM : MixedBound.{u}) (hS : SparseBound.{u})
    (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ (K : Type u) [Field K] [Infinite K]
      (f : MvPolynomial (Edge n) K), (∀ μ ∈ (f - pfPoly K n).support, ∑ e, μ e < n / 2) →
      ∀ (U V : ℕ → Submodule K (Edge n → K)) (w : ℕ),
      (∀ j ∈ pfJ3 n, finrank K (U j) = j) →
      (∀ j ∈ pfJ3 n, finrank K (V j) = Fintype.card (Edge n) - j) →
      (∀ i ∈ pfJ3 n, ∀ j ∈ pfJ3 n, i ≤ j → U i ≤ U j) →
      (∀ i ∈ pfJ3 n, ∀ j ∈ pfJ3 n, i ≤ j → V j ≤ V i) →
      (∀ j ∈ pfJ3 n, CutLE f (U j) (V j) w) → c * (phi ^ n / √n) ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_three_cuts_lower hM hS hD
  exact ⟨c, hc, fun n hn hev K _ _ f hf U V w hU hV hUm hVm hcut =>
    h n hn hev K U V w hU hV hUm hVm fun j hj =>
      cutLE_of_top (pfPoly_degree K n) hf (hcut j hj)⟩

/-- The columns of an invertible change of variables restricted to the active coordinates span
the coordinate space (as in `elementary_bound`). -/
lemma span_cols_eq_top {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix (ι ⊕ κ) (ι ⊕ κ) F) (hA : IsUnit A) :
    Submodule.span F (Set.range fun s : ι ⊕ κ => fun e : ι => A (Sum.inl e) s) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun Mx => ?_
  let v : ι ⊕ κ → F := Sum.elim Mx 0
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨Matrix.mulVec A⁻¹ v, ?_⟩
  funext e
  have := congrFun (show Matrix.mulVec A (Matrix.mulVec A⁻¹ v) = v by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) (Sum.inl e)
  simp only [Matrix.mulVec, dotProduct, v, Sum.elim_inl] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← this]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- **Theorem `th:pf` (C), lower bound, for polynomials with top component `Pf_n`.**  There is an
absolute `c > 0` such that for every field `F`, every even `n ≥ 2`, every `p ≥ 0` and every
polynomial `f` on the edges whose highest homogeneous component is `Pf_n`, every ROABP over `F` on
the `N + p` variables `Edge n ⊕ Fin p`, in any order, computing `f(ρ(Ax + b))` with `A`
invertible (`ρ` keeps the active coordinates) has width `w ≥ c φⁿ/√n`.

Proof (paper, "Exact width with padding"): `exists_nested_cuts` (the scan of the columns of
`A`) gives a nested system on all indices over `AlgebraicClosure F` with all cut ranks `≤ w`;
apply `pf_all_cuts_lower_top`. -/
theorem pf_width_lower_top (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] (n : ℕ), 2 ≤ n → Even n →
      ∀ (f : MvPolynomial (Edge n) F), (∀ μ ∈ (f - pfPoly F n).support, ∑ e, μ e < n / 2) →
      ∀ (p n' w : ℕ) (H : Roabp F (Edge n ⊕ Fin p) n' w)
        (A : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F), IsUnit A →
      ∀ (b : Edge n ⊕ Fin p → F),
      H.eval = MvPolynomial.aeval
        (fun e => ∑ s, C (A (Sum.inl e) s) * X s + C (b (Sum.inl e))) f →
      c * (phi ^ n / √n) ≤ w := by
  classical
  obtain ⟨c, hc, h⟩ := pf_all_cuts_lower_top hM hS hD
  refine ⟨c, hc, fun F _ n hn hev f hf p n' w H A hA b hH => ?_⟩
  let L : Edge n ⊕ Fin p → Edge n → F := fun s e => A (Sum.inl e) s
  let Z0 : Edge n → F := fun e => b (Sum.inl e)
  have hL : Submodule.span F (Set.range L) = ⊤ := span_cols_eq_top A hA
  have hH' : H.eval = MvPolynomial.aeval (fun x => C (Z0 x) + ∑ s, C (L s x) * X s) f := by
    rw [hH]
    exact congrArg (fun g => MvPolynomial.aeval g f) (funext fun e => add_comm _ _)
  obtain ⟨U, V, hU, hV, hUm, hVm, hcut⟩ := exists_nested_cuts f Z0 L hL H hH'
  refine h n hn hev (AlgebraicClosure F) _ (fun μ hμ => hf μ ?_) U V w hU hV hUm hVm hcut
  rw [← map_pfPoly (algebraMap F (AlgebraicClosure F)), ← map_sub] at hμ
  exact support_map_subset _ _ hμ

/-- **Theorem `th:pf` (C), lower bound.**  There is an absolute `c > 0` such that for every
field `F`, every even `n ≥ 2` and every `p ≥ 0`, every ROABP over `F` on `Edge n ⊕ Fin p`, in any
order, computing `Pf_n(ρ(Ax + b))` with `A` invertible has width at least `c φⁿ/√n`. -/
theorem pf_width_lower (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] (n : ℕ), 2 ≤ n → Even n →
      ∀ (p n' w : ℕ) (H : Roabp F (Edge n ⊕ Fin p) n' w)
        (A : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F), IsUnit A →
      ∀ (b : Edge n ⊕ Fin p → F),
      H.eval = MvPolynomial.aeval
        (fun e => ∑ s, C (A (Sum.inl e) s) * X s + C (b (Sum.inl e))) (pfPoly F n) →
      c * (phi ^ n / √n) ≤ w := by
  obtain ⟨c, hc, h⟩ := pf_width_lower_top hM hS hD
  exact ⟨c, hc, fun F _ n hn hev => h F n hn hev (pfPoly F n) (by simp)⟩

end Width

/-! ### Upper bounds of (B) and (C) -/

namespace Roabp

variable {K : Type*} [Field K] {σ : Type*} {n w : ℕ}

/-- **Padding** by `p` dummy variables read last with identity factors.  This is the same
construction as `Roabp.pad` of `Sharp.lean`; it is repeated here because `Sharp.lean` (through
`BandRank.lean`) cannot be imported together with `PfRim.lean`. -/
noncomputable def padTail (H : Roabp K σ n w) (p : ℕ) : Roabp K (σ ⊕ Fin p) (n + p) w where
  order := finSumFinEquiv.symm.trans (Equiv.sumCongr H.order (Equiv.refl (Fin p)))
  u := H.u
  v := H.v
  M := Fin.append H.M (fun _ => 1)

lemma padTail_factor_castAdd (H : Roabp K σ n w) (p : ℕ) (k : Fin n) :
    (H.padTail p).factor (Fin.castAdd p k) = (H.factor k).map (rename Sum.inl) := by
  refine Matrix.ext fun i j => ?_
  simp only [factor, padTail, Matrix.map_apply, Fin.append_left, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
  rw [show (X (Sum.inl (H.order k)) : MvPolynomial (σ ⊕ Fin p) K) =
    rename Sum.inl (X (H.order k)) from (rename_X _ _).symm, Polynomial.aeval_algHom_apply]

lemma padTail_factor_natAdd (H : Roabp K σ n w) (p : ℕ) (k : Fin p) :
    (H.padTail p).factor (Fin.natAdd n k) = 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [factor, padTail, Matrix.map_apply, Fin.append_right, Matrix.one_apply]
  split_ifs <;> simp

/-- The padded program computes the same polynomial, in the larger set of variables. -/
theorem eval_padTail (H : Roabp K σ n w) (p : ℕ) :
    (H.padTail p).eval = rename Sum.inl H.eval := by
  set f := (rename Sum.inl : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ Fin p) K).toRingHom
  have hlist : List.ofFn (H.padTail p).factor =
      List.ofFn (fun k => f.mapMatrix (H.factor k)) ++ List.replicate p 1 := by
    rw [List.ofFn_add]
    congr 1
    · congr 1
      funext k
      exact padTail_factor_castAdd H p k
    · rw [← List.ofFn_const]
      congr 1
      funext k
      exact padTail_factor_natAdd H p k
  have hprod : (List.ofFn (H.padTail p).factor).prod = (List.ofFn H.factor).prod.map f := by
    rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one, ← RingHom.mapMatrix_apply,
      map_list_prod, List.map_ofFn]
    rfl
  have hf : ∀ q, rename Sum.inl q = f q := fun q => rfl
  rw [eval, eval, hprod, hf, RingHom.map_dotProduct]
  congr 1
  · funext i
    simp [f, padTail]
  · funext i
    rw [Function.comp_apply, RingHom.map_mulVec]
    congr 1
    funext j
    simp [f, padTail]

/-- The padded program reads the active variables first, in the order of `H`. -/
lemma padTail_order_castAdd (H : Roabp K σ n w) (p : ℕ) (k : Fin n) :
    (H.padTail p).order (Fin.castAdd p k) = Sum.inl (H.order k) := by
  simp [padTail]

end Roabp

section Upper

/-- **Theorem `th:pf` (C), upper bound.**  There is an absolute `C` such that for every field
`F`, every `n ≥ 1` and every `p ≥ 0`: the row-order ROABP `H₀` for `Pf_n` (reading the edges
lexicographically) has width `w ≤ C φⁿ/√n`, and its padding computes `Pf_n ∘ ρ` on
`Edge n ⊕ Fin p`, i.e. `Pf_n(ρ(Ax + b))` with `A = 1`, `b = 0`. -/
theorem pf_roabp_upper : ∃ Cu : ℝ, ∀ (F : Type*) [Field F] (n : ℕ), 1 ≤ n → ∀ p : ℕ,
    ∃ (w : ℕ) (H0 : Roabp F (Edge n) (Fintype.card (Edge n)) w),
      (∀ a b, a < b → toLex (H0.order a).1 < toLex (H0.order b).1) ∧
      H0.eval = pfPoly F n ∧ (w : ℝ) ≤ Cu * phi ^ n / √n ∧
      (H0.padTail p).eval = MvPolynomial.aeval
        (fun e => ∑ s, C ((1 : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F) (Sum.inl e) s) * X s +
          C ((0 : Edge n ⊕ Fin p → F) (Sum.inl e))) (pfPoly F n) := by
  obtain ⟨Cu, hC⟩ := exists_roabp_pf_upper
  refine ⟨Cu, fun F _ n hn p => ?_⟩
  obtain ⟨w, H, hlex, -, heval, hw⟩ := hC F n hn
  refine ⟨w, H, hlex, heval, hw, ?_⟩
  rw [Roabp.eval_padTail, heval]
  have : (fun e : Edge n => ∑ s, C ((1 : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F)
      (Sum.inl e) s) * X s + C ((0 : Edge n ⊕ Fin p → F) (Sum.inl e))) =
      fun e => (X (Sum.inl e) : MvPolynomial (Edge n ⊕ Fin p) F) := by
    funext e
    simp [Matrix.one_apply]
  have he : (rename Sum.inl : MvPolynomial (Edge n) F →ₐ[F]
      MvPolynomial (Edge n ⊕ Fin p) F) = aeval fun e => X (Sum.inl e) :=
    algHom_ext fun i => by simp
  rw [this, he]

/-- **Theorem `th:pf` (B), upper bound.**  There is an absolute `C` such that for every field
`K` and every `n ≥ 1` there is a nested system of coordinate spaces on all indices
`j ∈ {0, …, N}` (`dim U_j = j`, `dim V_j = N - j`, `U` increasing, `V` decreasing) with
`R_{Pf}(U_j, V_j) ≤ w ≤ C φⁿ/√n` for every `j`: the cuts of the row-order program
(`cutLE_prefix` with `F = K` and the unit vectors as columns). -/
theorem pf_nested_upper : ∃ Cu : ℝ, ∀ (K : Type*) [Field K] (n : ℕ), 1 ≤ n →
    ∃ (w : ℕ) (D E : ℕ → Finset (Edge n)), (w : ℝ) ≤ Cu * phi ^ n / √n ∧
      (∀ j ≤ Fintype.card (Edge n), finrank K (coordSpace (D j) : Submodule K (Edge n → K)) = j) ∧
      (∀ j ≤ Fintype.card (Edge n), finrank K (coordSpace (E j) : Submodule K (Edge n → K)) =
        Fintype.card (Edge n) - j) ∧
      (∀ i j, i ≤ j → D i ⊆ D j) ∧ (∀ i j, i ≤ j → E j ⊆ E i) ∧
      (∀ j, CutLE (pfPoly K n) (coordSpace (D j)) (coordSpace (E j)) w) := by
  classical
  obtain ⟨Cu, hC⟩ := exists_roabp_pf_upper
  refine ⟨Cu, fun K _ n hn => ?_⟩
  obtain ⟨w, H, -, -, heval, hw⟩ := hC K n hn
  let D : ℕ → Finset (Edge n) := fun j => (univ.filter fun i : Fin (Fintype.card (Edge n)) => i.val < j).image H.order
  let E : ℕ → Finset (Edge n) := fun j =>
    (univ.filter fun i : Fin (Fintype.card (Edge n)) => ¬ i.val < j).image H.order
  have hcardD : ∀ j, (D j).card = min (Fintype.card (Edge n)) j := fun j => by
    rw [card_image_of_injective _ H.order.injective, Fin.card_filter_val_lt]
  have hcardE : ∀ j, (E j).card = Fintype.card (Edge n) - min (Fintype.card (Edge n)) j := fun j => by
    rw [card_image_of_injective _ H.order.injective]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (Fintype.card (Edge n))))) (fun i => i.val < j)
    rw [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨w, D, E, hw, fun j hj => ?_, fun j hj => ?_, fun i j hij => ?_, fun i j hij => ?_,
    fun j => ?_⟩
  · rw [finrank_coordSpace, hcardD]; omega
  · rw [finrank_coordSpace, hcardE]; omega
  · exact image_subset_image fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
  · exact image_subset_image fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
  · let L : Edge n → Edge n → K := fun s => Pi.single s 1
    have hL : Submodule.span K (Set.range L) = ⊤ := by
      have : Set.range L = Set.range (Pi.basisFun K (Edge n)) := by
        congr 1; funext s; simp [L]
      rw [this]; exact (Pi.basisFun K (Edge n)).span_eq
    have hH : H.eval = MvPolynomial.aeval (fun x => C ((0 : Edge n → K) x) +
        ∑ s, C (L s x) * X s) (pfPoly K n) := by
      rw [heval]
      have : (fun x => C ((0 : Edge n → K) x) + ∑ s, C (L s x) * X s) =
          fun x => (X x : MvPolynomial (Edge n) K) := by
        funext x
        simp only [Pi.zero_apply, map_zero, zero_add, L]
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy])
          (by simp)]
        simp
      rw [this, aeval_X_left_apply]
    have h := cutLE_prefix K (pfPoly K n) 0 L hL H hH j
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at h
    have e1 : (fun s => (RingHom.id K) ∘ L s) '' (H.order '' {i | i.val < j}) =
        (fun x => (Pi.single x (1 : K) : Edge n → K)) '' ↑(D j) := by
      simp only [D, coe_image, coe_filter, mem_univ, true_and, RingHom.id_apply,
        Function.comp_def, L]
    have e2 : (fun s => (RingHom.id K) ∘ L s) '' (H.order '' {i | i.val < j})ᶜ =
        (fun x => (Pi.single x (1 : K) : Edge n → K)) '' ↑(E j) := by
      rw [← Equiv.image_compl]
      simp only [E, coe_image, coe_filter, mem_univ, true_and, RingHom.id_apply,
        Function.comp_def, L]
      rfl
    rw [e1, e2] at h
    exact h

end Upper

/-! ### The `Θ` statement of (C) -/

section Theta

universe u

/-- **Theorem `th:pf` (C), `Θ` form.**  There are absolute constants `c, C > 0` such that for
every field `F`, every even `n ≥ 2` and every `p ≥ 0`: every ROABP over `F` on the `N + p`
variables `Edge n ⊕ Fin p`, in any order, computing `Pf_n(ρ(Ax + b))` for an invertible `A` has
width at least `c φⁿ/√n`; and some ROABP computing `Pf_n ∘ ρ` itself (`A = 1`, `b = 0`; the
padded row-order program) has width at most `C φⁿ/√n`.  The three counting bounds of the
subsection "Matching tests and counting" are hypotheses (proved in `PfCount.lean`). -/
theorem pf_width_theta (hM : MixedBound.{u}) (hS : SparseBound.{u}) (hD : DenseBound.{u}) :
    ∃ c Cu : ℝ, 0 < c ∧ 0 < Cu ∧ ∀ (F : Type u) [Field F] (n : ℕ), 2 ≤ n → Even n → ∀ p : ℕ,
      (∀ (n' w : ℕ) (H : Roabp F (Edge n ⊕ Fin p) n' w)
        (A : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F), IsUnit A →
        ∀ (b : Edge n ⊕ Fin p → F),
        H.eval = MvPolynomial.aeval
          (fun e => ∑ s, C (A (Sum.inl e) s) * X s + C (b (Sum.inl e))) (pfPoly F n) →
        c * (phi ^ n / √n) ≤ w) ∧
      ∃ (w : ℕ) (H : Roabp F (Edge n ⊕ Fin p) (Fintype.card (Edge n) + p) w),
        (w : ℝ) ≤ Cu * (phi ^ n / √n) ∧
        H.eval = MvPolynomial.aeval
          (fun e => ∑ s, C ((1 : Matrix (Edge n ⊕ Fin p) (Edge n ⊕ Fin p) F) (Sum.inl e) s) *
            X s + C ((0 : Edge n ⊕ Fin p → F) (Sum.inl e))) (pfPoly F n) := by
  obtain ⟨c, hc, hlow⟩ := pf_width_lower hM hS hD
  obtain ⟨Cu, hC⟩ := pf_roabp_upper
  refine ⟨c, max Cu 1, hc, by positivity, fun F _ n hn hev p => ⟨hlow F n hn hev p, ?_⟩⟩
  obtain ⟨w, H0, -, -, hw, hpad⟩ := hC F n (by omega) p
  refine ⟨w, H0.padTail p, ?_, hpad⟩
  have hW : 0 ≤ phi ^ n / √n := by have := pow_pos phi_pos n; positivity
  calc (w : ℝ) ≤ Cu * phi ^ n / √n := hw
    _ = Cu * (phi ^ n / √n) := by ring
    _ ≤ max Cu 1 * (phi ^ n / √n) := by gcongr; exact le_max_left _ _

end Theta

end DetOrbit


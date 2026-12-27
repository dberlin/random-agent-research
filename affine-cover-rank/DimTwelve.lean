import DimLocal
import DimEleven
import RowCode

/-!
# Theorem 12: near-square-root dimension at fixed floor

For a sign `f`, arbitrary `X, Y` with representation floor `0 < δ ≤ 1`, `r` the rank of the table,
`A = r/δ²` and `m = dim span S` (`S` the Walsh support of `f`):

* `dim_first`:   `m ≤ 4096 · √(A/δ) · log₂(2A)²`;
* `dim_second`:  `m ≤ 27 · δ · A · log₂(2A)` (from `RowCode.encoding_rows`);
* `dim_uniform`: `m ≤ 768 · A^(2/3) · log₂(2A)^(5/3)`;
* `dim_headline`: `m ≤ 16384 · δ^(-3/2) · (1 + log₂(1/δ))² · √r · log₂(2r)²`;
* `sparsity_headline`: `sp f ≤ 2^(16384 · δ^(-3/2) · (1 + log₂(1/δ))² · √r · log₂(2r)²)`;
* `theorem_twelve`: the conjunction.

The paper states these with `O(·)`; the constants here are derived in the proof (generously).

Proof of the first bound (paper, Section "Dimension without affine pieces"):
* `approx`: `g = f·d·Q(d)` with `V g ≤ √r·15^k` and `|f - g| ≤ 2e^{-2k√β}` (Chebyshev damping);
* `threshold_sum`: for every `t ≥ 0`, the retained greedy labels of magnitude `≤ t` have total
  magnitude `≤ 8 D √(2At² + 3ε) + m ε` (`light_family` + `light_sum`);
* `count_bands`: dyadic bands `(t/2, t]`, `t ≥ 1/(2A)` (`greedy_floor`), at most `⌊log₂(2A)⌋ + 1`
  of them;
* explicit numerics: `k = ⌈4 ln(2A)/√β⌉`, `ε ≤ 1/(128A²)`, `D = cutoff K ε ≤ 35 log₂(2A)/√β`,
  `m ≤ 14 A` (Theorem 11) to absorb the `m ε` error.
-/

namespace AffineCoverRank.Dim
open Finset TwoShift
open AffineCoverRank.RectangleSpectrum AffineCoverRank.Damping AffineCoverRank.MinorityDerivative
noncomputable section
variable {n : ℕ}

/-- (i) An approximation of small Fourier norm: `g = f · d · Q(d)`. -/
theorem approx {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) {X Y : Finset (Cube n)}
    {δ β : ℝ} (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hβδ : β ≤ δ) (k : ℕ) :
    ∃ g : Cube n → ℝ, V g ≤ √((tbl f X Y).rank : ℝ) * 15 ^ k ∧
      ∀ x, |f x - g x| ≤ 2 * Real.exp (-(2 * k * √β)) := by
  obtain ⟨ρ, Q, -, -, hQ, hρ, hid⟩ := exists_damping hβ0 hβ1 k
  have hf : ∀ x, |f x| ≤ 1 := fun x => by rcases sign x with e | e <;> simp [e]
  refine ⟨fun z => f z * density X Y z * Q.eval (density X Y z), ?_, fun x => ?_⟩
  · refine (V_weighted_polynomial_le f X Y hf Q).trans ?_
    rw [csum] at hQ
    exact mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)
  · have hd0 := density_ge X Y floor x
    have hd1 := density_le X Y x
    have e : f x - f x * density X Y x * Q.eval (density X Y x) =
        f x * ρ.eval (density X Y x) := by
      rw [← hid]; ring
    rw [e, abs_mul]
    calc |f x| * |ρ.eval (density X Y x)| ≤ 1 * (2 * Real.exp (-(2 * k * √β))) :=
          mul_le_mul (hf x) (hρ _ (hβδ.trans hd0) hd1) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- (iii) For every threshold `t ≥ 0`, the retained labels of magnitude at most `t` have total
magnitude at most `8 D √(2 A t² + 3 ε) + |B| ε`. -/
theorem threshold_sum {f g : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1)
    {X Y : Finset (Cube n)} {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    {ε K : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 4) (hK : 1 ≤ K)
    (close : ∀ x, |f x - g x| ≤ ε) (hV : V g ≤ K)
    {B : Finset (Cube n)} {b : Cube n → Cube n}
    (hdual : ∀ a ∈ B, ∀ a' ∈ B, dot a (b a') = if a = a' then 1 else 0)
    (orth : ∀ t : ℝ, 0 ≤ t → ∀ a' ∈ B, |coeff f a'| ≤ t →
      ∀ u, t < |coeff f u| → dot u (b a') = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ a ∈ B.filter (fun a => |coeff f a| ≤ t), |coeff f a| ≤
      8 * (cutoff K ε : ℝ) * √(2 * price f X Y δ * t ^ 2 + 3 * ε) + B.card * ε := by
  obtain ⟨l, a', b', hd, hsum, hen⟩ := light_family hδ floor hdual orth ht (X := X) (Y := Y)
  have h1 := light_sum sign he he' hK close hV hd hen
  rw [hsum (fun u => |coeff f u|)] at h1
  have hl : (l : ℝ) ≤ B.card := by
    have := hsum (fun _ => (1 : ℝ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [this]
    exact_mod_cast card_filter_le _ _
  nlinarith

/-- (iv) Dyadic band counting. If all weights lie in `[τ, 1]` and for every `t ≥ τ` the weights
at most `t` sum to at most `c t`, then there are at most `(⌊log₂(1/τ)⌋ + 1) · 2c` weights. -/
theorem count_bands {ι : Type*} (w : ι → ℝ) (B : Finset ι) {τ c : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hw : ∀ a ∈ B, τ ≤ w a) (hw1 : ∀ a ∈ B, w a ≤ 1)
    (hc : ∀ t, τ ≤ t → ∑ a ∈ B.filter (fun a => w a ≤ t), w a ≤ c * t) :
    (B.card : ℝ) ≤ (⌊Real.logb 2 (1 / τ)⌋₊ + 1) * (2 * c) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌊Real.logb 2 (1 / τ)⌋₊ := ⟨_, rfl⟩
  rw [← hJ]
  obtain ⟨j, hjdef⟩ : ∃ j : ι → ℕ, j = fun a => ⌊Real.logb 2 (1 / w a)⌋₊ := ⟨_, rfl⟩
  have hpos : ∀ a ∈ B, 0 < w a := fun a ha => hτ.trans_le (hw a ha)
  have hj1 : ∀ a ∈ B, (2 : ℝ) ^ (j a) ≤ 1 / w a := by
    intro a ha
    have hp := hpos a ha
    have h0 : 0 ≤ Real.logb 2 (1 / w a) :=
      Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hp]; linarith [hw1 a ha])
    have := Nat.floor_le h0
    rw [hjdef, ← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp this
  have hj2 : ∀ a ∈ B, 1 / w a < (2 : ℝ) ^ (j a + 1) := by
    intro a ha
    have hp := hpos a ha
    have := Nat.lt_floor_add_one (Real.logb 2 (1 / w a))
    rw [hjdef, ← Real.rpow_natCast, Nat.cast_succ]
    exact (Real.logb_lt_iff_lt_rpow one_lt_two (by positivity)).mp this
  have hj3 : ∀ a ∈ B, j a ∈ range (J + 1) := by
    intro a ha
    have hp := hpos a ha
    rw [mem_range, Nat.lt_succ_iff, hjdef, hJ]
    apply Nat.floor_mono
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    exact one_div_le_one_div_of_le hτ (hw a ha)
  rw [card_eq_sum_card_fiberwise hj3]
  push_cast
  have band : ∀ i ∈ range (J + 1), ((B.filter fun a => j a = i).card : ℝ) ≤ 2 * c := by
    intro i hi
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / 2 ^ i := ⟨_, rfl⟩
    have tpos : 0 < t := by rw [ht]; positivity
    have hτt : τ ≤ t := by
      have hi' : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h0 : 0 ≤ Real.logb 2 (1 / τ) :=
        Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hτ]; linarith)
      have h1 : (i : ℝ) ≤ Real.logb 2 (1 / τ) :=
        (Nat.cast_le.mpr hi').trans (hJ ▸ Nat.floor_le h0)
      have h2 : (2 : ℝ) ^ i ≤ 1 / τ := by
        rw [← Real.rpow_natCast]
        exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp h1
      rw [ht]
      exact (le_one_div hτ (by positivity)).mpr h2
    have hsub : B.filter (fun a => j a = i) ⊆ B.filter (fun a => w a ≤ t) := by
      intro a ha
      obtain ⟨haB, hai⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨haB, ?_⟩
      have := hj1 a haB
      rw [hai] at this
      rw [ht]
      exact (le_one_div (hpos a haB) (by positivity)).mpr this
    have hlow : ∀ a ∈ B.filter (fun a => j a = i), t / 2 ≤ w a := by
      intro a ha
      obtain ⟨haB, hai⟩ := mem_filter.mp ha
      have := hj2 a haB
      rw [hai] at this
      have h3 := ((one_div_lt (hpos a haB) (by positivity)).mp this).le
      rw [ht]
      calc 1 / 2 ^ i / 2 = 1 / 2 ^ (i + 1) := by rw [pow_succ]; field_simp
        _ ≤ w a := h3
    have hsum : ((B.filter fun a => j a = i).card : ℝ) * (t / 2) ≤ c * t := by
      calc ((B.filter fun a => j a = i).card : ℝ) * (t / 2)
          = ∑ _a ∈ B.filter (fun a => j a = i), t / 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ B.filter (fun a => j a = i), w a := sum_le_sum hlow
        _ ≤ ∑ a ∈ B.filter (fun a => w a ≤ t), w a :=
            sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => (hpos a (mem_filter.mp ha).1).le
        _ ≤ c * t := hc t hτt
    nlinarith
  calc ∑ i ∈ range (J + 1), ((B.filter fun a => j a = i).card : ℝ)
      ≤ ∑ _i ∈ range (J + 1), 2 * c := sum_le_sum band
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

lemma cbrt96_le : (96 : ℝ) ^ ((1 : ℝ) / 3) ≤ 14 / 3 := by
  set κ : ℝ := (96 : ℝ) ^ ((1 : ℝ) / 3) with hκ
  have κ0 : 0 ≤ κ := Real.rpow_nonneg (by norm_num) _
  have κ3 : κ ^ 3 = 96 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [sq_nonneg (κ - 14 / 3), sq_nonneg κ]

/-- Theorem 11 in the weak form `m ≤ 14 A`. -/
theorem dim_le_fourteen {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1)
    {X Y : Finset (Cube n)} {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      14 * price f X Y δ := by
  have h := theorem_eleven f sign X Y hδ floor
  have hA := one_le_price sign hδ floor
  have hμ : (walsh f 0 / 2 ^ n) ^ 2 ≤ 1 := by
    have := abs_coeff_le_one sign 0
    rw [coeff] at this
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this
  have hE : (1 - (walsh f 0 / 2 ^ n) ^ 2) ^ ((1 : ℝ) / 3) ≤ 1 :=
    Real.rpow_le_one (by nlinarith [sq_nonneg (walsh f 0 / 2 ^ n)]) (by nlinarith [sq_nonneg (walsh f 0 / 2 ^ n)]) (by norm_num)
  have hE0 : 0 ≤ (1 - (walsh f 0 / 2 ^ n) ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_nonneg (by linarith) _
  have hc := cbrt96_le
  have hc0 : 0 ≤ (96 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  have hP : ((tbl f X Y).rank : ℝ) / δ ^ 2 = price f X Y δ := rfl
  rw [hP] at h
  have : 3 * (96 : ℝ) ^ ((1 : ℝ) / 3) * price f X Y δ *
      (1 - (walsh f 0 / 2 ^ n) ^ 2) ^ ((1 : ℝ) / 3) ≤ 3 * (14 / 3) * price f X Y δ * 1 := by
    gcongr
  linarith

/-- The tolerance is tiny: `ε = 2 e^{-2k√β} ≤ 1/(128 A²)` when `k ≥ 4 ln(2A)/√β`. -/
lemma eps_small {A β : ℝ} {k : ℕ} (A1 : 1 ≤ A) (sβ0 : 0 < √β)
    (hk1 : 4 * Real.log (2 * A) / √β ≤ k) :
    2 * Real.exp (-(2 * k * √β)) * (128 * A ^ 2) ≤ 1 := by
  have h8 : 8 * Real.log (2 * A) ≤ 2 * k * √β := by
    rw [div_le_iff₀ sβ0] at hk1; linarith
  have he : Real.exp (-(2 * k * √β)) ≤ Real.exp (-(8 * Real.log (2 * A))) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (8 * Real.log (2 * A)) = (2 * A) ^ 8 := by
    rw [show (8 : ℝ) * Real.log (2 * A) = ((8 : ℕ) : ℝ) * Real.log (2 * A) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [Real.exp_neg (8 * Real.log (2 * A)), h2] at he
  have hA8 : A ^ 2 ≤ A ^ 8 := pow_le_pow_right₀ A1 (by norm_num)
  have hpos : (0 : ℝ) < (2 * A) ^ 8 := by positivity
  calc 2 * Real.exp (-(2 * k * √β)) * (128 * A ^ 2) ≤ 2 * ((2 * A) ^ 8)⁻¹ * (128 * A ^ 2) := by
        gcongr
    _ = 256 * A ^ 2 / (2 * A) ^ 8 := by field_simp; norm_num
    _ ≤ 1 := by
        rw [div_le_one hpos]
        nlinarith

lemma fifteen_exp_two : 15 * Real.exp 2 ≤ 128 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

/-- The cutoff degree: `D = ⌈log₂(K/ε)⌉ ≤ 35 log₂(2A)/√β`. -/
lemma cutoff_le {A β r : ℝ} {k : ℕ} (A1 : 1 ≤ A) (r1 : 1 ≤ r) (rA : r ≤ A) (β0 : 0 < β)
    (sβ34 : √β ≤ 3 / 4)
    (hk2 : (k : ℝ) < 4 * Real.log (2 * A) / √β + 1) :
    (cutoff (√r * 15 ^ k) (2 * Real.exp (-(2 * k * √β))) : ℝ) ≤
      35 * Real.logb 2 (2 * A) / √β := by
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (2 * A) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (2 * A) := ⟨_, rfl⟩
  rw [← hL]
  rw [← hℓ] at hk2
  have sβ0 : 0 < √β := Real.sqrt_pos.mpr β0
  have sβ1 : √β ≤ 1 := by linarith
  have ℓ0 : 0 < ℓ := by rw [hℓ]; exact Real.log_pos (by linarith)
  have L1 : 1 ≤ L := by
    rw [hL]
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr (by simp; linarith)
  have ℓL : ℓ ≤ L := by
    rw [hL, hℓ, Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
    have := Real.log_two_lt_d9
    have h0 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
    nlinarith
  have pow2L : (2 : ℝ) ^ L = 2 * A := by
    rw [hL, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 * Real.exp (-(2 * k * √β)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = √r * 15 ^ k := ⟨_, rfl⟩
  rw [← hε, ← hK]
  have εpos : 0 < ε := by rw [hε]; positivity
  have K1 : 1 ≤ K := by
    rw [hK]
    have : 1 ≤ √r := Real.one_le_sqrt.mpr r1
    have : (1 : ℝ) ≤ 15 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hε1 : ε ≤ 2 := by
    rw [hε]
    have : Real.exp (-(2 * k * √β)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have := sβ0.le
      nlinarith)
    linarith
  -- `K / ε ≤ 2^(L/2 + 7k)`
  have hsr : √r ≤ (2 : ℝ) ^ (L / 2) := by
    have e : (2 : ℝ) ^ (L / 2) = √(2 ^ L) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [e, pow2L]
    exact Real.sqrt_le_sqrt (by linarith)
  have hexp : Real.exp (2 * k * √β) ≤ Real.exp 2 ^ k := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h15 : (15 : ℝ) ^ k * Real.exp 2 ^ k ≤ (2 : ℝ) ^ (7 * k) := by
    rw [← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; exact fifteen_exp_two) k
  have hKε : K / ε ≤ (2 : ℝ) ^ (L / 2 + 7 * k) := by
    have e1 : K / ε = √r * (15 ^ k * Real.exp (2 * k * √β)) / 2 := by
      rw [hK, hε, Real.exp_neg]
      field_simp
    rw [e1, Real.rpow_add (by norm_num), div_le_iff₀ (by norm_num)]
    have e2 : (2 : ℝ) ^ ((7 : ℝ) * k) = 2 ^ (7 * k) := by
      rw [← Real.rpow_natCast]; push_cast; ring_nf
    rw [e2]
    have h1 : (15 : ℝ) ^ k * Real.exp (2 * k * √β) ≤ 2 ^ (7 * k) :=
      (mul_le_mul_of_nonneg_left hexp (by positivity)).trans h15
    have h2 : (0 : ℝ) ≤ 2 ^ (L / 2) := by positivity
    have h3 : (0 : ℝ) ≤ 2 ^ (7 * k) := by positivity
    calc √r * (15 ^ k * Real.exp (2 * k * √β)) ≤ 2 ^ (L / 2) * 2 ^ (7 * k) :=
          mul_le_mul hsr h1 (by positivity) h2
      _ ≤ _ := by nlinarith [mul_nonneg h2 h3]
  have hlog : Real.logb 2 (K / ε) ≤ L / 2 + 7 * k :=
    (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mpr hKε
  have hD : (cutoff K ε : ℝ) ≤ L / 2 + 7 * k + 1 := by
    by_cases hlog0 : 0 ≤ Real.logb 2 (K / ε)
    · have := Nat.ceil_lt_add_one hlog0
      unfold cutoff
      linarith
    · have h0 : cutoff K ε = 0 := Nat.ceil_eq_zero.mpr (le_of_lt (not_le.mp hlog0))
      rw [h0, Nat.cast_zero]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hk2' : (k : ℝ) * √β < 4 * ℓ + √β := by
    have := (lt_div_iff₀ sβ0).mp (show (k : ℝ) - 1 < 4 * ℓ / √β by linarith)
    linarith
  rw [le_div_iff₀ sβ0]
  have : (cutoff K ε : ℝ) * √β ≤ (L / 2 + 7 * k + 1) * √β :=
    mul_le_mul_of_nonneg_right hD sβ0.le
  nlinarith

/-- Every greedy basis magnitude is at least `1/(2A)` (nonperiod estimate). -/
lemma greedy_basis_floor {f : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1)
    {X Y : Finset (Cube n)} {δ : ℝ} (hδ : 0 < δ)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    {B : Finset (Cube n)} {b : Cube n → Cube n} (hBT : B ⊆ wsupp f)
    (hdual : ∀ a ∈ B, ∀ a' ∈ B, dot a (b a') = if a = a' then 1 else 0)
    (orth : ∀ t : ℝ, 0 ≤ t → ∀ a' ∈ B, |coeff f a'| ≤ t →
      ∀ u, t < |coeff f u| → dot u (b a') = 0)
    {a : Cube n} (ha : a ∈ B) : 1 / (2 * price f X Y δ) ≤ |coeff f a| := by
  apply greedy_floor sign hδ floor (hBT ha)
  intro hmem
  have h1 : dot a (b a) = 1 := by rw [hdual a ha a ha, ite_eq_left rfl]
  have key : ∀ x ∈ Submodule.span (ZMod 2) {w | |coeff f a| < |coeff f w|}, dot x (b a) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact orth _ (abs_nonneg _) a ha le_rfl x hx
    | zero => exact zero_dot _
    | add x y _ _ hx hy => rw [dot_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [Flats.dot_smul, hx, mul_zero]
  have h0 := key a hmem
  rw [h1] at h0
  exact one_ne_zero h0

lemma arith_three {A ε t : ℝ} (A1 : 1 ≤ A) (hε : 0 < ε) (hεA : ε * (128 * A ^ 2) ≤ 1)
    (ht : 1 ≤ 2 * A * t) : 3 * ε ≤ A * t ^ 2 := by
  have hsq : 1 ≤ (2 * A * t) ^ 2 := one_le_pow₀ ht
  have e0 : 12 * A ≤ 128 * A ^ 2 := by nlinarith
  have e1 : 12 * A * ε ≤ ε * (128 * A ^ 2) := by nlinarith
  have e3 : 4 * A * (3 * ε) ≤ 4 * A * (A * t ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left e3 (by positivity)

lemma arith_card {A ε t c : ℝ} (A1 : 1 ≤ A) (hε : 0 < ε) (hεA : ε * (128 * A ^ 2) ≤ 1)
    (ht : 1 ≤ 2 * A * t) (t0 : 0 < t) (hc : c ≤ 14 * A) : c * ε ≤ t / 2 := by
  have e1 : c * ε ≤ 14 * A * ε := mul_le_mul_of_nonneg_right hc hε.le
  have e2 : 28 * A * ε ≤ 28 * A * ε * (2 * A * t) :=
    le_mul_of_one_le_right (by positivity) ht
  have e3 : 28 * A * ε * (2 * A * t) = (ε * (128 * A ^ 2)) * (7 / 16 * t) := by ring
  have e4 : (ε * (128 * A ^ 2)) * (7 / 16 * t) ≤ 1 * (7 / 16 * t) :=
    mul_le_mul_of_nonneg_right hεA (by positivity)
  linarith

/-- **Theorem 12, first bound**: `m ≤ 4096 · √(A/δ) · log₂(2A)²`. -/
theorem dim_first (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) (X Y : Finset (Cube n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      4096 * √(((tbl f X Y).rank : ℝ) / δ ^ 2 / δ) *
        Real.logb 2 (2 * (((tbl f X Y).rank : ℝ) / δ ^ 2)) ^ 2 := by
  have hm14 := dim_le_fourteen sign hδ floor
  obtain ⟨B, b, hBT, hcard, hdual, orth, -⟩ := greedy_dual f
  rw [← hcard] at hm14 ⊢
  have A1 : 1 ≤ price f X Y δ := one_le_price sign hδ floor
  have wfloor : ∀ a ∈ B, 1 / (2 * price f X Y δ) ≤ |coeff f a| := fun a ha =>
    greedy_basis_floor sign hδ floor hBT hdual orth ha
  have hP : ((tbl f X Y).rank : ℝ) / δ ^ 2 = price f X Y δ := rfl
  rw [hP]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((tbl f X Y).rank : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = price f X Y δ := ⟨_, rfl⟩
  rw [← hA] at A1 hm14 wfloor ⊢
  have hAr : A = r / δ ^ 2 := by rw [hA, hr]; rfl
  have δ2 : 0 < δ ^ 2 := by positivity
  have rA' : r = A * δ ^ 2 := by rw [hAr]; field_simp
  have r1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := by rw [rA']; positivity
    rw [hr] at h0 ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h0)
  have rleA : r ≤ A := by
    rw [rA']
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
    nlinarith
  -- β
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min δ (1 / 2) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact lt_min hδ (by norm_num)
  have β1 : β ≤ 1 / 2 := hβ ▸ min_le_right _ _
  have βδ : β ≤ δ := hβ ▸ min_le_left _ _
  have δβ : δ ≤ 2 * β := by
    rw [hβ]
    rcases le_total δ (1 / 2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have sβ0 : 0 < √β := Real.sqrt_pos.mpr β0
  have sβ34 : √β ≤ 3 / 4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  -- logarithms
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (2 * A) := ⟨_, rfl⟩
  rw [← hL]
  have L1 : 1 ≤ L := by
    rw [hL]
    exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr (by simp; linarith)
  -- parameters
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈4 * Real.log (2 * A) / √β⌉₊ := ⟨_, rfl⟩
  have hk1 : 4 * Real.log (2 * A) / √β ≤ k := hk ▸ Nat.le_ceil _
  have hl0 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hk2 : (k : ℝ) < 4 * Real.log (2 * A) / √β + 1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨g, hVg, hclose⟩ := approx sign floor β0 β1 βδ k
  rw [← hr] at hVg
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 2 * Real.exp (-(2 * k * √β)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = √r * 15 ^ k := ⟨_, rfl⟩
  rw [← hε] at hclose
  rw [← hK] at hVg
  have εpos : 0 < ε := by rw [hε]; positivity
  have hεA : ε * (128 * A ^ 2) ≤ 1 := hε ▸ eps_small A1 sβ0 hk1
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  have K1 : 1 ≤ K := by
    rw [hK]
    have : 1 ≤ √r := Real.one_le_sqrt.mpr r1
    have : (1 : ℝ) ≤ 15 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (cutoff K ε : ℝ) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  have hD35 : D ≤ 35 * L / √β := by
    rw [hD, hK, hε, hL]; exact cutoff_le A1 r1 rleA β0 sβ34 hk2
  -- per threshold
  have hc : ∀ t, 1 / (2 * A) ≤ t →
      ∑ a ∈ B.filter (fun a => |coeff f a| ≤ t), |coeff f a| ≤ (8 * D * √(3 * A) + 1 / 2) * t := by
    intro t ht
    have tpos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h := threshold_sum sign hδ floor εpos hε4 K1 hclose hVg hdual orth tpos.le
    rw [← hA, ← hD] at h
    have ht' : 1 ≤ 2 * A * t := by rwa [div_le_iff₀ (by positivity), mul_comm] at ht
    have h3 : 3 * ε ≤ A * t ^ 2 := arith_three A1 εpos hεA ht'
    have hs : √(2 * A * t ^ 2 + 3 * ε) ≤ √(3 * A) * t := by
      rw [show √(3 * A) * t = √(3 * A * t ^ 2) by
        rw [Real.sqrt_mul' _ (sq_nonneg t), Real.sqrt_sq tpos.le]]
      exact Real.sqrt_le_sqrt (show 2 * A * t ^ 2 + 3 * ε ≤ 3 * A * t ^ 2 by linarith)
    have hme : (B.card : ℝ) * ε ≤ t / 2 := arith_card A1 εpos hεA ht' tpos hm14
    have h4 : 8 * D * √(2 * A * t ^ 2 + 3 * ε) ≤ 8 * D * (√(3 * A) * t) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    calc ∑ a ∈ B.filter (fun a => |coeff f a| ≤ t), |coeff f a|
        ≤ 8 * D * √(2 * A * t ^ 2 + 3 * ε) + B.card * ε := h
      _ ≤ 8 * D * (√(3 * A) * t) + t / 2 := add_le_add h4 hme
      _ = _ := by ring
  have hcount := count_bands (fun a => |coeff f a|) B (τ := 1 / (2 * A)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) wfloor
    (fun a _ => abs_coeff_le_one sign a) hc
  rw [show 1 / (1 / (2 * A)) = 2 * A by field_simp, ← hL] at hcount
  have hfl : (⌊L⌋₊ : ℝ) + 1 ≤ 2 * L := by
    have := Nat.floor_le (show 0 ≤ L by linarith); linarith
  -- `√(3A)/√β ≤ 3 √(A/δ)`
  have hAδ : 1 ≤ A / δ := by rw [le_div_iff₀ hδ]; linarith
  have sAδ : 1 ≤ √(A / δ) := Real.one_le_sqrt.mpr hAδ
  have hroot : √(3 * A) / √β ≤ 3 * √(A / δ) := by
    rw [div_le_iff₀ sβ0]
    rw [show 3 * √(A / δ) * √β = √(9 * (A / δ) * β) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    rw [show 9 * (A / δ) * β = 9 * A * β / δ by ring, le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left δβ (show 0 ≤ 3 * A by linarith)]
  have hDroot : D * √(3 * A) ≤ 105 * L * √(A / δ) := by
    calc D * √(3 * A) ≤ 35 * L / √β * √(3 * A) :=
          mul_le_mul_of_nonneg_right hD35 (Real.sqrt_nonneg _)
      _ = 35 * L * (√(3 * A) / √β) := by ring
      _ ≤ 35 * L * (3 * √(A / δ)) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = 105 * L * √(A / δ) := by ring
  have hLs : 1 ≤ L * √(A / δ) := one_le_mul_of_one_le_of_one_le L1 sAδ
  have h2c : 2 * (8 * D * √(3 * A) + 1 / 2) ≤ 1681 * L * √(A / δ) := by linarith
  calc (B.card : ℝ) ≤ (⌊L⌋₊ + 1) * (2 * (8 * D * √(3 * A) + 1 / 2)) := hcount
    _ ≤ 2 * L * (1681 * L * √(A / δ)) :=
        mul_le_mul hfl h2c (by positivity) (by positivity)
    _ = 3362 * (√(A / δ) * L ^ 2) := by ring
    _ ≤ 4096 * (√(A / δ) * L ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4096 * √(A / δ) * L ^ 2 := by ring

lemma log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  have := Real.log_two_lt_d9
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

lemma one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x :=
  (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).mpr (by simpa using hx)

/-- **Theorem 12, second bound** ("encoding rows"): `m ≤ 27 · δ · A · log₂(2A)`. -/
theorem dim_second (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) (X Y : Finset (Cube n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      27 * δ * (((tbl f X Y).rank : ℝ) / δ ^ 2) *
        Real.logb 2 (2 * (((tbl f X Y).rank : ℝ) / δ ^ 2)) := by
  have h := RowCode.encoding_rows sign hδ floor
  have A1 : 1 ≤ price f X Y δ := one_le_price sign hδ floor
  have hP : ((tbl f X Y).rank : ℝ) / δ ^ 2 = price f X Y δ := rfl
  rw [hP]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((tbl f X Y).rank : ℝ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = price f X Y δ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) :=
    ⟨_, rfl⟩
  rw [← hA, ← hr, ← hm] at h
  rw [← hA, ← hm]
  rw [← hA] at A1
  have rA' : r = A * δ ^ 2 := by rw [hA, hr, price]; field_simp
  have r1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := by rw [rA']; positivity
    rw [hr] at h0 ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h0)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (2 * A) := ⟨_, rfl⟩
  rw [← hL]
  have L1 : 1 ≤ L := hL ▸ one_le_logb_two (by linarith)
  have hlog16 : Real.log (16 * A) ≤ 4 * L := by
    have e : Real.log (16 * A) = Real.log 8 + Real.log (2 * A) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
    have e8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h2 : Real.log 2 ≤ Real.log (2 * A) := Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (2 * A) ≤ L := hL ▸ log_le_logb_two (by linarith)
    linarith
  have hx0 : 0 ≤ Real.log (16 * A) / δ := div_nonneg (Real.log_nonneg (by linarith)) hδ.le
  have hceil : (⌈Real.log (16 * A) / δ⌉₊ : ℝ) ≤ 4 * L / δ + 1 := by
    have := Nat.ceil_lt_add_one hx0
    have : Real.log (16 * A) / δ ≤ 4 * L / δ := div_le_div_of_nonneg_right hlog16 hδ.le
    linarith
  have hc0 : (0 : ℝ) ≤ ⌈Real.log (16 * A) / δ⌉₊ := Nat.cast_nonneg _
  have step : m ≤ 1 + (4 * L / δ + 1) * (2 * r) := by
    refine h.trans ?_
    have : (⌈Real.log (16 * A) / δ⌉₊ : ℝ) * (r + 1) ≤ (4 * L / δ + 1) * (2 * r) :=
      mul_le_mul hceil (by linarith) (by linarith) (by positivity)
    linarith
  have e : (4 * L / δ + 1) * (2 * r) = 8 * (δ * A * L) + 2 * A * δ ^ 2 := by
    rw [rA']; field_simp; ring
  have hδA : 1 ≤ δ * A := by
    have : r ≤ δ * A * 1 := by
      rw [rA']
      have : δ * A * δ ≤ δ * A * 1 := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      nlinarith
    linarith
  have h1 : 1 ≤ δ * A * L := one_le_mul_of_one_le_of_one_le hδA L1
  have h2 : A * δ ^ 2 ≤ δ * A * L := by
    have : A * δ ^ 2 = δ * A * δ := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hδ1.trans L1) (by positivity)
  rw [e] at step
  nlinarith

/-- **Theorem 12, uniform bound** (weighted geometric mean of the two bounds):
`m ≤ 768 · A^(2/3) · log₂(2A)^(5/3)`. -/
theorem dim_uniform (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) (X Y : Finset (Cube n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      768 * (((tbl f X Y).rank : ℝ) / δ ^ 2) ^ ((2 : ℝ) / 3) *
        Real.logb 2 (2 * (((tbl f X Y).rank : ℝ) / δ ^ 2)) ^ ((5 : ℝ) / 3) := by
  have h1 := dim_first f sign X Y hδ hδ1 floor
  have h2 := dim_second f sign X Y hδ hδ1 floor
  have A1 : 1 ≤ price f X Y δ := one_le_price sign hδ floor
  have hP : ((tbl f X Y).rank : ℝ) / δ ^ 2 = price f X Y δ := rfl
  rw [hP] at h1 h2 ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = price f X Y δ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) :=
    ⟨_, rfl⟩
  rw [← hA, ← hm] at h1 h2 ⊢
  rw [← hA] at A1
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (2 * A) := ⟨_, rfl⟩
  rw [← hL] at h1 h2 ⊢
  have L1 : 1 ≤ L := hL ▸ one_le_logb_two (by linarith)
  have m0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have A0 : 0 ≤ A := by linarith
  have L0 : 0 ≤ L := by linarith
  have s2 : √(A / δ) ^ 2 = A / δ := Real.sq_sqrt (by positivity)
  have hcube : m ^ 3 ≤ 768 ^ 3 * A ^ 2 * L ^ 5 := by
    have hb : 0 ≤ 4096 * √(A / δ) * L ^ 2 := by positivity
    calc m ^ 3 = m * m * m := by ring
      _ ≤ (4096 * √(A / δ) * L ^ 2) * (4096 * √(A / δ) * L ^ 2) * (27 * δ * A * L) :=
          mul_le_mul (mul_le_mul h1 h1 m0 hb) h2 m0 (by positivity)
      _ = 4096 ^ 2 * 27 * (√(A / δ) ^ 2 * δ) * A * L ^ 5 := by ring
      _ = 768 ^ 3 * A ^ 2 * L ^ 5 := by
          rw [s2, div_mul_cancel₀ _ hδ.ne']; ring
  have hR0 : 0 ≤ 768 * A ^ ((2 : ℝ) / 3) * L ^ ((5 : ℝ) / 3) := by positivity
  have hR3 : (768 * A ^ ((2 : ℝ) / 3) * L ^ ((5 : ℝ) / 3)) ^ 3 = 768 ^ 3 * A ^ 2 * L ^ 5 := by
    have ea : (A ^ ((2 : ℝ) / 3)) ^ 3 = A ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul A0, ← Real.rpow_natCast]; norm_num
    have el : (L ^ ((5 : ℝ) / 3)) ^ 3 = L ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul L0, ← Real.rpow_natCast]; norm_num
    rw [mul_pow, mul_pow, ea, el]
  rw [← hR3] at hcube
  exact (pow_le_pow_iff_left₀ m0 hR0 (by norm_num)).mp hcube

/-- **Theorem 12, headline form**:
`m ≤ 16384 · δ^(-3/2) · (1 + log₂(1/δ))² · √r · log₂(2r)²`. -/
theorem dim_headline (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1) (X Y : Finset (Cube n))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) ≤
      16384 * δ ^ (-(3 : ℝ) / 2) * (1 + Real.logb 2 (1 / δ)) ^ 2 *
        √((tbl f X Y).rank : ℝ) * Real.logb 2 (2 * ((tbl f X Y).rank : ℝ)) ^ 2 := by
  have h1 := dim_first f sign X Y hδ hδ1 floor
  have A1 : 1 ≤ price f X Y δ := one_le_price sign hδ floor
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((tbl f X Y).rank : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ,
      m = (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ) :=
    ⟨_, rfl⟩
  rw [← hr, ← hm] at h1 ⊢
  have hA1 : 1 ≤ r / δ ^ 2 := by rw [hr]; exact A1
  have δ2 : 0 < δ ^ 2 := by positivity
  have r1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := by
      have := (one_le_div δ2).mp hA1; linarith
    rw [hr] at h0 ⊢
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h0)
  -- the square root
  have hroot : √(r / δ ^ 2 / δ) = √r * δ ^ (-(3 : ℝ) / 2) := by
    have e1 : r / δ ^ 2 / δ = r / δ ^ 3 := by ring
    have e2 : √(δ ^ 3) = δ ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
    have e3 : δ ^ (-(3 : ℝ) / 2) = (δ ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hδ.le]
    rw [e1, Real.sqrt_div' _ (by positivity), e2, e3, div_eq_mul_inv]
  -- the logarithm
  obtain ⟨a, ha⟩ : ∃ a, a = Real.logb 2 (2 * r) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.logb 2 (1 / δ) := ⟨_, rfl⟩
  rw [← ha, ← hc]
  have a1 : 1 ≤ a := ha ▸ one_le_logb_two (by linarith)
  have c0 : 0 ≤ c := hc ▸ Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hδ]; linarith)
  have hL : Real.logb 2 (2 * (r / δ ^ 2)) = a + 2 * c := by
    have e : 2 * (r / δ ^ 2) = (2 * r) * (1 / δ) ^ 2 := by field_simp
    rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, ha, hc]
    push_cast; ring
  rw [hroot, hL] at h1
  have hL2 : (a + 2 * c) ^ 2 ≤ 4 * (1 + c) ^ 2 * a ^ 2 := by
    have h0 : 0 ≤ a + 2 * c := by linarith
    have h3 : a + 2 * c ≤ 2 * (1 + c) * a := by nlinarith
    have := pow_le_pow_left₀ h0 h3 2
    nlinarith
  have hpos : 0 ≤ √r * δ ^ (-(3 : ℝ) / 2) := by positivity
  calc m ≤ 4096 * (√r * δ ^ (-(3 : ℝ) / 2)) * (a + 2 * c) ^ 2 := h1
    _ ≤ 4096 * (√r * δ ^ (-(3 : ℝ) / 2)) * (4 * (1 + c) ^ 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = 16384 * δ ^ (-(3 : ℝ) / 2) * (1 + c) ^ 2 * √r * a ^ 2 := by ring

/-- The Walsh support lies in its span, which has `2^m` elements. -/
lemma sp_le_two_pow (f : Cube n → ℝ) :
    sp f ≤ 2 ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) := by
  classical
  let S : Flats.Space n := Submodule.span (ZMod 2) (wsupp f : Set (Cube n))
  have hc : Fintype.card S = 2 ^ Flats.dim S := Flats.dim_card S
  calc sp f = Fintype.card (wsupp f) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective
        (fun x => (⟨x.1, Submodule.subset_span x.2⟩ : S))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
    _ = _ := hc

/-- **Theorem 12, sparsity**: the Walsh support has size at most
`2^(16384 · δ^(-3/2) · (1 + log₂(1/δ))² · √r · log₂(2r)²)`. -/
theorem sparsity_headline (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    (sp f : ℝ) ≤ 2 ^ (16384 * δ ^ (-(3 : ℝ) / 2) * (1 + Real.logb 2 (1 / δ)) ^ 2 *
        √((tbl f X Y).rank : ℝ) * Real.logb 2 (2 * ((tbl f X Y).rank : ℝ)) ^ 2) := by
  have h := dim_headline f sign X Y hδ hδ1 floor
  have hs := sp_le_two_pow f
  calc (sp f : ℝ) ≤ ((2 ^ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℕ) : ℝ) := by exact_mod_cast hs
    _ = (2 : ℝ) ^ ((Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two h

/-- **Theorem 12** (near-square-root dimension at fixed floor), with explicit constants. For a
sign `f`, arbitrary `X, Y` with representation floor `0 < δ ≤ 1`, `r` the rank of the table,
`A = r/δ²`, `m = dim span (wsupp f)`. -/
theorem theorem_twelve (f : Cube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let r : ℝ := ((tbl f X Y).rank : ℝ)
    let A : ℝ := r / δ ^ 2
    let m : ℝ := (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (wsupp f : Set (Cube n))) : ℝ)
    m ≤ 4096 * √(A / δ) * Real.logb 2 (2 * A) ^ 2 ∧
    m ≤ 27 * δ * A * Real.logb 2 (2 * A) ∧
    m ≤ 768 * A ^ ((2 : ℝ) / 3) * Real.logb 2 (2 * A) ^ ((5 : ℝ) / 3) ∧
    m ≤ 16384 * δ ^ (-(3 : ℝ) / 2) * (1 + Real.logb 2 (1 / δ)) ^ 2 * √r *
      Real.logb 2 (2 * r) ^ 2 ∧
    (sp f : ℝ) ≤ 2 ^ (16384 * δ ^ (-(3 : ℝ) / 2) * (1 + Real.logb 2 (1 / δ)) ^ 2 * √r *
      Real.logb 2 (2 * r) ^ 2) :=
  ⟨dim_first f sign X Y hδ hδ1 floor, dim_second f sign X Y hδ hδ1 floor,
    dim_uniform f sign X Y hδ hδ1 floor, dim_headline f sign X Y hδ hδ1 floor,
    sparsity_headline f sign X Y hδ hδ1 floor⟩

/-- The hypotheses are not vacuous: every sign on every cube, with `X = Y = univ` and `δ = 1`,
satisfies them (and every sign is allowed). -/
theorem twelve_hypotheses_satisfiable :
    ∃ (X Y : Finset (Cube n)) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      ∀ z : Cube n, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ) := by
  refine ⟨univ, univ, 1, one_pos, le_rfl, fun z => ?_⟩
  rw [filter_true_of_mem (fun x _ => mem_univ _), card_univ, card_cube, one_mul]

#check @theorem_twelve
#print axioms dim_first
#print axioms dim_second
#print axioms dim_uniform
#print axioms dim_headline
#print axioms sparsity_headline
#print axioms theorem_twelve
#print axioms twelve_hypotheses_satisfiable
#print axioms local_first
#print axioms light_sum

end
end AffineCoverRank.Dim

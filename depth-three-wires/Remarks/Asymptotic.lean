import Mathlib
import Switching
import Groups

/-!
# The remark after Theorem 12: `n ^ (2 - o(1))` wires

The paper: "for `S ≤ n ^ O(1)` and `D = o(log n / log log n)` the choice `t = ⌈√(log₂ n)⌉` gives
`n² / (2 ^ O(√log n) · (O(log n)) ^ (2D)) = n ^ (2 - o(1))` wires."

* `remark12_core`: the explicit inequality for one `n`, under explicit largeness conditions on
  `L = log₂ n`.
* `remark12_bound`: for every exponent `c`, every `D : ℕ → ℕ` with
  `D n · log log n / log n → 0`, every `ε > 0` and every threshold `n₀`, for all large `n` and all
  `1 ≤ S ≤ n ^ c`, the two side conditions of Theorem 12 hold with `t = ⌈√(log₂ n)⌉` and the bound
  of Theorem 12 is at least `n ^ (2 - ε)`.
* `theorem12_asymptotic`: the resulting corollary of `theorem12_ceil`.
-/

namespace DepthThree
namespace Switching

open Filter Topology

private lemma two_rpow_logb {x : ℝ} (hx : 0 < x) : (2:ℝ) ^ Real.logb 2 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

private lemma two_rpow_le {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

/-- Bounds for `t = ⌈√L⌉` and for the divisor in the definition of `n'`. -/
theorem remark12_K (c n S Dd Dn : ℕ) (L : ℝ)
    (hL : L = Real.logb 2 n) (hn : 2 ≤ n) (hS1 : 1 ≤ S) (hS : S ≤ n ^ c) (hDd : Dd - 1 ≤ Dn)
    (h5 : 57600 * (2 * (c:ℝ) + 2) ≤ L) (t : ℕ) (ht : t = ⌈√L⌉₊) :
    1 ≤ t ∧ √L ≤ t ∧ (t:ℝ) ≤ 2 * √L ∧
      0 < ((16 * 60 ^ 2 * Nat.clog 2 (4 * S)) ^ (Dd - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * S) * ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊)) ∧
      (((((16 * 60 ^ 2 * Nat.clog 2 (4 * S)) ^ (Dd - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * S) * ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊)) : ℕ) : ℝ)
        ≤ 2 ^ (2 * Dn * Real.logb 2 L + 2 * Real.logb 2 L + 1 + (c + 1) * √L)) := by
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have hL1 : (1:ℝ) ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnL : (n:ℝ) = 2 ^ L := by rw [hL, two_rpow_logb hnpos]
  set ℓ := Real.logb 2 L with hℓ
  have hLℓ : L = 2 ^ ℓ := (two_rpow_logb hLpos).symm
  have hℓ0 : 0 ≤ ℓ := Real.logb_nonneg (by norm_num) hL1
  set s := √L with hs
  have hss : s * s = L := Real.mul_self_sqrt hLpos.le
  have hs1 : 1 ≤ s := by
    rw [hs]; exact Real.one_le_sqrt.2 hL1
  have hDn0 : (0:ℝ) ≤ Dn := Nat.cast_nonneg _
  -- the parameter `t`
  have hts : s ≤ t := by rw [ht]; exact Nat.le_ceil _
  have ht2 : (t:ℝ) ≤ 2 * s := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg L)
    rw [ht]; linarith
  have htpos : (0:ℝ) < t := by linarith
  have ht1 : 1 ≤ t := by exact_mod_cast htpos
  have hst : L ≤ s * t := by
    rw [← hss]; exact mul_le_mul_of_nonneg_left hts (by linarith)
  -- the parameter `ω`
  set ω := Nat.clog 2 (4 * S) with hω
  have hω1 : 1 ≤ ω := Nat.clog_pos (by norm_num) (by omega)
  have hclogn : (Nat.clog 2 n : ℝ) ≤ L + 1 := by
    have h1 : Nat.clog 2 n ≤ ⌈L⌉₊ := by
      apply Nat.clog_le_of_le_pow
      have : (n:ℝ) ≤ (2:ℝ) ^ (⌈L⌉₊ : ℕ) := by
        rw [hnL, ← Real.rpow_natCast]; exact two_rpow_le (Nat.le_ceil _)
      exact_mod_cast this
    have h2 := Nat.ceil_lt_add_one hLpos.le
    have h3 : (Nat.clog 2 n : ℝ) ≤ ⌈L⌉₊ := by exact_mod_cast h1
    linarith
  have hωle : (ω:ℝ) ≤ (2 * c + 2) * L := by
    have h1 : ω ≤ 2 + c * Nat.clog 2 n := by
      apply Nat.clog_le_of_le_pow
      calc 4 * S ≤ 4 * n ^ c := Nat.mul_le_mul_left 4 hS
        _ ≤ 4 * (2 ^ Nat.clog 2 n) ^ c :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) c)
        _ = 2 ^ (2 + c * Nat.clog 2 n) := by ring
    have h2 : (ω:ℝ) ≤ 2 + c * (Nat.clog 2 n : ℝ) := by exact_mod_cast h1
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 hclogn), mul_nonneg hc0 (sub_nonneg.2 hL1)]
  have hω57 : 57600 * (ω:ℝ) ≤ L ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h5 hLpos.le]
  have hω0 : (0:ℝ) ≤ ω := Nat.cast_nonneg _
  -- the parameter `A`
  set x := ((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t) with hx
  have h2S1 : (1:ℝ) ≤ ((2 * S : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * S)
  have hx1 : 1 ≤ x := Real.one_le_rpow h2S1 (by positivity)
  have h2S : ((2 * S : ℕ) : ℝ) ≤ 2 ^ (1 + c * L) := by
    have h : ((2 * S : ℕ) : ℝ) ≤ 2 * (n:ℝ) ^ c := by exact_mod_cast Nat.mul_le_mul_left 2 hS
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (c:ℝ) L,
      Real.rpow_mul (by norm_num), Real.rpow_natCast, ← hnL]
    exact h
  have hxle : x ≤ 2 ^ ((c + 1) * s) := by
    calc x ≤ ((2:ℝ) ^ (1 + c * L)) ^ ((1:ℝ) / t) :=
          Real.rpow_le_rpow (by positivity) h2S (by positivity)
      _ = 2 ^ ((1 + c * L) * (1 / t)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ 2 ^ ((c + 1) * s) := two_rpow_le (by
          rw [mul_one_div, div_le_iff₀ htpos]
          nlinarith [mul_le_mul_of_nonneg_left hst (by linarith : (0:ℝ) ≤ c + 1)])
  set A := ⌈x⌉₊ with hA
  have hA1 : 1 ≤ A := Nat.ceil_pos.2 (by linarith)
  have hAle : (A:ℝ) ≤ 2 ^ (1 + (c + 1) * s) := by
    have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ x)
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith
  -- the divisor `K`
  set K := (16 * 60 ^ 2 * ω) ^ (Dd - 1) * (8 * 60 ^ 2 * ω * A) with hK
  have hKpos : 0 < K :=
    Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (by omega) hA1)
  set kexp := 2 * Dn * ℓ + 2 * ℓ + 1 + (c + 1) * s with hkexp
  have hL2 : L ^ 2 = 2 ^ (2 * ℓ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), ← hLℓ, Real.rpow_two]
  have hKle : (K:ℝ) ≤ 2 ^ kexp := by
    have h1 : ((16 * 60 ^ 2 * ω : ℕ) : ℝ) ^ (Dd - 1) ≤ 2 ^ (2 * Dn * ℓ) := by
      calc ((16 * 60 ^ 2 * ω : ℕ) : ℝ) ^ (Dd - 1) ≤ (L ^ 2) ^ (Dd - 1) :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
        _ ≤ (L ^ 2) ^ Dn := pow_le_pow_right₀ (by nlinarith) hDd
        _ = 2 ^ (2 * Dn * ℓ) := by
            rw [hL2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2 : ((8 * 60 ^ 2 * ω * A : ℕ) : ℝ) ≤ 2 ^ (2 * ℓ) * 2 ^ (1 + (c + 1) * s) := by
      push_cast
      rw [← hL2]
      exact mul_le_mul (by linarith) hAle (Nat.cast_nonneg _) (by positivity)
    have h3 : (K:ℝ) = ((16 * 60 ^ 2 * ω : ℕ) : ℝ) ^ (Dd - 1) * ((8 * 60 ^ 2 * ω * A : ℕ) : ℝ) := by
      rw [hK]; push_cast; ring
    rw [h3]
    calc _ ≤ 2 ^ (2 * Dn * ℓ) * (2 ^ (2 * ℓ) * 2 ^ (1 + (c + 1) * s)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ kexp := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
  exact ⟨ht1, hts, ht2, hKpos, hKle⟩

/-- A quotient `n / K` with `K ≤ 2 ^ kexp` and `n = 2 ^ L` is at least `2 ^ (L - kexp - 1)`. -/
theorem remark12_low (n n' K : ℕ) (L kexp : ℝ) (hnL : (n:ℝ) = 2 ^ L) (hKpos : 0 < K)
    (hKle : (K:ℝ) ≤ 2 ^ kexp) (hk : kexp + 1 ≤ L) (hn' : n' = n / K) :
    (2:ℝ) ^ (L - kexp - 1) ≤ n' := by
  have h1 : n < K * (n / K + 1) := Nat.lt_mul_div_succ n hKpos
  have h2 : (n:ℝ) < K * ((n':ℝ) + 1) := by rw [hn']; exact_mod_cast h1
  have h3 : (n:ℝ) ≤ 2 ^ kexp * ((n':ℝ) + 1) :=
    h2.le.trans (mul_le_mul_of_nonneg_right hKle (by positivity))
  have h4 : (2:ℝ) ^ L = 2 ^ kexp * 2 ^ (L - kexp) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h5' : (2:ℝ) ^ (L - kexp) ≤ n' + 1 := by
    rw [hnL, h4] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h6 := Real.rpow_add (show (0:ℝ) < 2 by norm_num) (L - kexp - 1) 1
  rw [Real.rpow_one, show L - kexp - 1 + 1 = L - kexp by ring] at h6
  have h7 : (1:ℝ) ≤ 2 ^ (L - kexp - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  linarith

/-- The denominator of the bound of Theorem 12 is positive and at most `2 ^ dexp`. -/
theorem remark12_den (m t n' : ℕ) (L : ℝ) (hm : 2 ≤ m) (hL1 : 1 ≤ L) (htpos : (0:ℝ) < t)
    (ht2 : (t:ℝ) ≤ 2 * √L) (hn'2 : (2:ℝ) ≤ n') (hlogn' : Real.logb 2 n' ≤ L) :
    0 < 16384 * (96:ℝ) ^ alpha * ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ)
        * (Real.logb 2 n') ^ alpha ∧
      16384 * (96:ℝ) ^ alpha * ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ)
        * (Real.logb 2 n') ^ alpha
        ≤ 2 ^ (Real.logb 2 (16384 * (96:ℝ) ^ alpha * (12 * (Nat.clog 2 m : ℝ))) + 2
          + Real.logb 2 L + 22 * √L + alpha * Real.logb 2 L) := by
  have hLpos : 0 < L := by linarith
  set ℓ := Real.logb 2 L with hℓ
  have hLℓ : L = 2 ^ ℓ := (two_rpow_logb hLpos).symm
  set s := √L with hs
  have hss : s * s = L := Real.mul_self_sqrt hLpos.le
  have hlogn'0 : 0 < Real.logb 2 n' := Real.logb_pos (by norm_num) (by linarith)
  have hclm : (0:ℝ) < Nat.clog 2 m := by
    exact_mod_cast Nat.clog_pos (by norm_num) hm
  set c0 := 16384 * (96:ℝ) ^ alpha * (12 * (Nat.clog 2 m : ℝ)) with hc0def
  have hc0pos : 0 < c0 := by positivity
  set dexp := Real.logb 2 c0 + 2 + ℓ + 22 * s + alpha * ℓ with hdexp
  have e1 : 16384 * (96:ℝ) ^ alpha * ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ)
      * (Real.logb 2 n') ^ alpha
      = c0 * ((t:ℝ) ^ 2 * (1440 ^ t * (Real.logb 2 n') ^ alpha)) := by
    rw [hc0def]; push_cast; ring
  have hlgα : 0 < (Real.logb 2 n') ^ alpha := Real.rpow_pos_of_pos hlogn'0 _
  have hDenpos : 0 < 16384 * (96:ℝ) ^ alpha * ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ)
      * (Real.logb 2 n') ^ alpha := by
    rw [e1]
    exact mul_pos hc0pos (mul_pos (pow_pos htpos 2) (mul_pos (pow_pos (by norm_num) t) hlgα))
  have hden : 16384 * (96:ℝ) ^ alpha * ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ)
      * (Real.logb 2 n') ^ alpha ≤ 2 ^ dexp := by
    have a1 : (t:ℝ) ^ 2 ≤ 2 ^ (2 + ℓ) := by
      rw [Real.rpow_add (by norm_num), ← hLℓ, Real.rpow_two]
      nlinarith [mul_self_le_mul_self htpos.le ht2]
    have a2 : (1440:ℝ) ^ t ≤ 2 ^ (22 * s) := by
      calc (1440:ℝ) ^ t ≤ (2 ^ 11) ^ t := by gcongr; norm_num
        _ = 2 ^ ((11 * t : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
        _ ≤ 2 ^ (22 * s) := two_rpow_le (by push_cast; linarith)
    have a3 : (Real.logb 2 n') ^ alpha ≤ 2 ^ (alpha * ℓ) := by
      calc (Real.logb 2 n') ^ alpha ≤ L ^ alpha :=
            Real.rpow_le_rpow hlogn'0.le hlogn' alpha_pos.le
        _ = 2 ^ (alpha * ℓ) := by rw [mul_comm, Real.rpow_mul (by norm_num), ← hLℓ]
    rw [e1]
    calc c0 * ((t:ℝ) ^ 2 * (1440 ^ t * (Real.logb 2 n') ^ alpha))
        ≤ c0 * (2 ^ (2 + ℓ) * (2 ^ (22 * s) * 2 ^ (alpha * ℓ))) := by gcongr
      _ = 2 ^ (Real.logb 2 c0) * (2 ^ (2 + ℓ) * (2 ^ (22 * s) * 2 ^ (alpha * ℓ))) := by
          rw [two_rpow_logb hc0pos]
      _ = 2 ^ dexp := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; ring
  exact ⟨hDenpos, hden⟩

/-- The explicit form of the remark after Theorem 12, for one `n`.  `L = log₂ n`, and the three
hypotheses `h5`, `hE`, `hside` say that `L` is large compared with `c`, with `D · log₂ L`, with
`log₂ L` and with `√L`. -/
theorem remark12_core (m c n₀ n S Dd Dn : ℕ) (ε L : ℝ) (hm : 2 ≤ m)
    (hL : L = Real.logb 2 n) (hn : 2 ≤ n) (hS1 : 1 ≤ S) (hS : S ≤ n ^ c) (hDd : Dd - 1 ≤ Dn)
    (h5 : 57600 * (2 * (c:ℝ) + 2) ≤ L)
    (hE : 4 * (Dn:ℝ) * Real.logb 2 L + (5 + alpha) * Real.logb 2 L + (2 * (c:ℝ) + 24) * √L
        + (6 + Real.logb 2 (16384 * (96:ℝ) ^ alpha * (12 * (Nat.clog 2 m : ℝ)))) ≤ ε * L)
    (hside : 2 * (Dn:ℝ) * Real.logb 2 L + 2 * Real.logb 2 L + ((c:ℝ) + 21) * √L
        + (19 + Real.logb 2 ((max n₀ 1 : ℕ) : ℝ)) ≤ L)
    (t : ℕ) (ht : t = ⌈√L⌉₊) (n' : ℕ)
    (hn' : n' = n / ((16 * 60 ^ 2 * Nat.clog 2 (4 * S)) ^ (Dd - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * S) * ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊))) :
    1 ≤ t ∧ n₀ ≤ n' ∧ 2 ^ 17 * 576 ^ t ≤ n' ∧
      (n:ℝ) ^ (2 - ε) ≤ (n' : ℝ) ^ 2 / (16384 * (96:ℝ) ^ alpha *
            ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) * (Real.logb 2 n') ^ alpha) := by
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  have hL1 : (1:ℝ) ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnL : (n:ℝ) = 2 ^ L := by rw [hL, two_rpow_logb hnpos]
  have hℓ0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hs1 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hDn0 : (0:ℝ) ≤ Dn := Nat.cast_nonneg _
  obtain ⟨ht1, hts, ht2, hKpos, hKle⟩ := remark12_K c n S Dd Dn L hL hn hS1 hS hDd h5 t ht
  have htpos : (0:ℝ) < t := by linarith
  obtain ⟨kexp, hkexp⟩ : ∃ k : ℝ,
      k = 2 * Dn * Real.logb 2 L + 2 * Real.logb 2 L + 1 + (c + 1) * √L := ⟨_, rfl⟩
  rw [← hkexp] at hKle
  obtain ⟨lg, hlg⟩ : ∃ k : ℝ, k = Real.logb 2 ((max n₀ 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hlg] at hside
  have hmxpos : (0:ℝ) < ((max n₀ 1 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.one_pos (le_max_right n₀ 1))
  have hlg0 : 0 ≤ lg := by
    rw [hlg]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast (le_max_right n₀ 1))
  have hkL : kexp + 1 + (20 * √L + 17 + lg) ≤ L := by linarith
  have hn'low : (2:ℝ) ^ (L - kexp - 1) ≤ n' :=
    remark12_low n n' _ L kexp hnL hKpos hKle (by linarith) hn'
  have hlow2 : (2:ℝ) ^ (20 * √L + 17 + lg) ≤ n' := (two_rpow_le (by linarith)).trans hn'low
  refine ⟨ht1, ?_, ?_, ?_⟩
  · have h : ((max n₀ 1 : ℕ) : ℝ) ≤ n' := by
      calc ((max n₀ 1 : ℕ) : ℝ) = 2 ^ lg := by rw [hlg, two_rpow_logb hmxpos]
        _ ≤ 2 ^ (20 * √L + 17 + lg) := two_rpow_le (by linarith)
        _ ≤ n' := hlow2
    have h' : max n₀ 1 ≤ n' := by exact_mod_cast h
    exact le_trans (le_max_left _ _) h'
  · have h0 : (2:ℝ) ^ 17 * 576 ^ t ≤ n' := by
      calc (2:ℝ) ^ 17 * 576 ^ t ≤ 2 ^ 17 * (2 ^ 10) ^ t := by gcongr; norm_num
        _ = 2 ^ ((17 + 10 * t : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_add, pow_mul]
        _ ≤ 2 ^ (20 * √L + 17 + lg) := two_rpow_le (by push_cast; linarith)
        _ ≤ n' := hlow2
    have e : ((2 ^ 17 * 576 ^ t : ℕ) : ℝ) = (2:ℝ) ^ 17 * 576 ^ t := by norm_num
    rw [← e] at h0
    exact_mod_cast h0
  · have hn'2 : (2:ℝ) ≤ n' := by
      refine le_trans ?_ hlow2
      have := two_rpow_le (show (1:ℝ) ≤ 20 * √L + 17 + lg by linarith)
      rwa [Real.rpow_one] at this
    have hn'n : (n':ℝ) ≤ n := by rw [hn']; exact_mod_cast Nat.div_le_self n _
    have hlogn' : Real.logb 2 n' ≤ L := by
      rw [hL]; exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hn'n
    obtain ⟨hDenpos, hden⟩ := remark12_den m t n' L hm hL1 htpos ht2 hn'2 hlogn'
    obtain ⟨dexp, hdexp⟩ : ∃ k : ℝ,
        k = Real.logb 2 (16384 * (96:ℝ) ^ alpha * (12 * (Nat.clog 2 m : ℝ))) + 2
          + Real.logb 2 L + 22 * √L + alpha * Real.logb 2 L := ⟨_, rfl⟩
    rw [← hdexp] at hden
    calc (n:ℝ) ^ (2 - ε) = 2 ^ (L * (2 - ε)) := by rw [hnL, ← Real.rpow_mul (by norm_num)]
      _ ≤ 2 ^ (2 * (L - kexp - 1) - dexp) := two_rpow_le (by linarith)
      _ = (2 ^ (L - kexp - 1)) ^ 2 / 2 ^ dexp := by
          rw [Real.rpow_sub (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two]
      _ ≤ _ := div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hn'low 2)
          hDenpos hden

/-- Under `D n · log log n / log n → 0`, everything that has to be small compared with
`L = log₂ n` is eventually small. -/
theorem eventually_small (D : ℕ → ℕ)
    (hD : Tendsto (fun n : ℕ => (D n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M ≤ Real.logb 2 n ∧ √(Real.logb 2 n) ≤ δ * Real.logb 2 n ∧
      Real.logb 2 (Real.logb 2 n) ≤ δ * Real.logb 2 n ∧
      (D n : ℝ) * Real.logb 2 (Real.logb 2 n) ≤ δ * Real.logb 2 n := by
  have hLt : Tendsto (fun n : ℕ => Real.logb 2 (n:ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h1 := hLt.eventually_ge_atTop (max (max M 8) ((4 / δ) ^ 2))
  have h2 := hD.eventually (gt_mem_nhds (show (0:ℝ) < δ / 2 by positivity))
  filter_upwards [h1, h2] with n hn1 hn2
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 (n:ℝ) := ⟨_, rfl⟩
  rw [← hL] at hn1 ⊢
  have hM : M ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn1
  have hL8 : 8 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn1
  have hLd : (4 / δ) ^ 2 ≤ L := le_trans (le_max_right _ _) hn1
  have hLpos : 0 < L := by linarith
  have hsq4 : 4 / δ ≤ √L := (Real.le_sqrt' (by positivity)).2 hLd
  have hsq4' : 4 ≤ √L * δ := (div_le_iff₀ hδ).1 hsq4
  have hss : √L * √L = L := Real.mul_self_sqrt hLpos.le
  have hsq : 4 * √L ≤ δ * L := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg L) (sub_nonneg.2 hsq4')]
  have hln2a : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hln2b : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hln2 : 0 < Real.log 2 := by linarith
  have hlogL : Real.log L ≤ 2 * √L := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hLpos)
    rw [Real.log_sqrt hLpos.le] at h
    linarith
  have hlogL3 : 3 * Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) hL8
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hℓ : Real.logb 2 L = Real.log L / Real.log 2 := rfl
  have hLn : L = Real.log n / Real.log 2 := hL
  have hℓle : Real.logb 2 L ≤ 2 * Real.log L := by
    rw [hℓ, div_le_iff₀ hln2]; nlinarith
  refine ⟨hM, by linarith [Real.sqrt_nonneg L], by linarith, ?_⟩
  -- the term with `D`
  have hlnn : Real.log n = L * Real.log 2 := by
    rw [hLn, div_mul_cancel₀ _ hln2.ne']
  have hlnnpos : 0 < Real.log n := by rw [hlnn]; positivity
  have hlnln2 : -1 ≤ Real.log (Real.log 2) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹) (by linarith : (2:ℝ)⁻¹ ≤ Real.log 2)
    rw [Real.log_inv] at h
    linarith
  have hlnln : Real.log (Real.log n) = Real.log L + Real.log (Real.log 2) := by
    rw [hlnn, Real.log_mul hLpos.ne' hln2.ne']
  have hLlnln : Real.log L ≤ 2 * Real.log (Real.log n) := by
    rw [hlnln]; linarith
  have hD0 : (0:ℝ) ≤ D n := Nat.cast_nonneg _
  have h3 : (D n : ℝ) * Real.log (Real.log n) < δ / 2 * Real.log n := (div_lt_iff₀ hlnnpos).1 hn2
  have h4 : (D n : ℝ) * Real.log L ≤ δ * Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hLlnln hD0]
  calc (D n : ℝ) * Real.logb 2 L = (D n * Real.log L) / Real.log 2 := by rw [hℓ, mul_div_assoc]
    _ ≤ (δ * Real.log n) / Real.log 2 := div_le_div_of_nonneg_right h4 hln2.le
    _ = δ * L := by rw [hlnn]; field_simp

/-- **The remark after Theorem 12, numeric form.**  Let `c` be an exponent, let `D : ℕ → ℕ`
satisfy `D n · log log n / log n → 0`, let `ε > 0` and let `n₀` be any threshold.  Then for all
large `n`, all `1 ≤ S ≤ n ^ c` and all depths `Dd ≤ D n + 1`, with `t = ⌈√(log₂ n)⌉` and with
`n'` as in Theorem 12, the side conditions `n₀ ≤ n'` and `2 ^ 17 · 576 ^ t ≤ n'` hold and the
lower bound of Theorem 12 is at least `n ^ (2 - ε)`. -/
theorem remark12_bound (m : ℕ) (hm : 2 ≤ m) (c : ℕ) (D : ℕ → ℕ)
    (hD : Tendsto (fun n : ℕ => (D n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) (n₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S Dd t n' : ℕ, 1 ≤ S → S ≤ n ^ c → Dd ≤ D n + 1 →
      t = ⌈√(Real.logb 2 n)⌉₊ →
      n' = n / ((16 * 60 ^ 2 * Nat.clog 2 (4 * S)) ^ (Dd - 1) *
          (8 * 60 ^ 2 * Nat.clog 2 (4 * S) * ⌈((2 * S : ℕ) : ℝ) ^ ((1 : ℝ) / t)⌉₊)) →
      1 ≤ t ∧ n₀ ≤ n' ∧ 2 ^ 17 * 576 ^ t ≤ n' ∧
        (n:ℝ) ^ (2 - ε) ≤ (n' : ℝ) ^ 2 / (16384 * (96:ℝ) ^ alpha *
            ((12 * Nat.clog 2 m * t ^ 2 * 1440 ^ t : ℕ) : ℝ) * (Real.logb 2 n') ^ alpha) := by
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ,
      C1 = 6 + Real.logb 2 (16384 * (96:ℝ) ^ alpha * (12 * (Nat.clog 2 m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 19 + Real.logb 2 ((max n₀ 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hα := alpha_pos
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ, w1 = 33 + alpha + 2 * c := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ w2 : ℝ, w2 = (c:ℝ) + 25 := ⟨_, rfl⟩
  have hw1pos : 0 < w1 := by rw [hw1]; linarith
  have hw2pos : 0 < w2 := by rw [hw2]; linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / (2 * w1)) (1 / (2 * w2)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by positivity)
  have hδ1 : δ * (2 * w1) ≤ ε := by
    rw [← le_div_iff₀ (by positivity), hδdef]; exact min_le_left _ _
  have hδ2 : δ * (2 * w2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), hδdef]; exact min_le_right _ _
  filter_upwards [eventually_small D hD δ hδ
      (max (max (57600 * (2 * (c:ℝ) + 2)) (2 * C1 / ε)) (2 * C2)), eventually_ge_atTop 2]
    with n ⟨hM, hs, hl, hd⟩ hn2
  intro S Dd t n' hS1 hS hDd ht hn'
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.logb 2 (n:ℝ) := ⟨_, rfl⟩
  rw [← hL] at hM hs hl hd ht
  have h5 : 57600 * (2 * (c:ℝ) + 2) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM1 : 2 * C1 / ε ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : 2 * C2 ≤ L := le_trans (le_max_right _ _) hM
  have hM1' : 2 * C1 ≤ L * ε := (div_le_iff₀ hε).1 hM1
  have hLpos : 0 < L := by nlinarith
  have hX1 : δ * L * (2 * w1) ≤ ε * L := by nlinarith [mul_le_mul_of_nonneg_right hδ1 hLpos.le]
  have hX2 : δ * L * (2 * w2) ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hδ2 hLpos.le]
  have hD0 : (0:ℝ) ≤ D n := Nat.cast_nonneg _
  have t1 : (5 + alpha) * Real.logb 2 L ≤ (5 + alpha) * (δ * L) :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have t2 : (2 * (c:ℝ) + 24) * √L ≤ (2 * (c:ℝ) + 24) * (δ * L) :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  have t3 : ((c:ℝ) + 21) * √L ≤ ((c:ℝ) + 21) * (δ * L) :=
    mul_le_mul_of_nonneg_left hs (by linarith)
  refine remark12_core m c n₀ n S Dd (D n) ε L hm hL hn2 hS1 hS (by omega) h5 ?_ ?_ t ht n' hn'
  · rw [← hC1]
    rw [hw1] at hX1
    nlinarith
  · rw [← hC2]
    rw [hw2] at hX2
    nlinarith

/-- **The remark after Theorem 12.**  Let `m ≥ 2`, let `c` be an exponent, let `D : ℕ → ℕ` satisfy
`D n · log log n / log n → 0`, and let `ε > 0`.  Then for all large `n`: if `C` is an AND/OR
circuit on `w ∈ A₅ⁿ` with at most `n ^ c` gates and levels below `D n`, then every depth-three
circuit over `ZMod m` whose input wires each read one source (a letter or a gate of `C`) and which
computes a nonconstant function of the product of `w` has at least `n ^ (2 - ε)` wires. -/
theorem theorem12_asymptotic (m : ℕ) (hm : 2 ≤ m) (c : ℕ) (D : ℕ → ℕ)
    (hD : Tendsto (fun n : ℕ => (D n : ℝ) * Real.log (Real.log n) / Real.log n) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : AOCircuit n (alternatingGroup (Fin 5)),
      1 ≤ C.S → C.S ≤ n ^ c → (∀ g, C.level g < D n) →
      ∀ f : alternatingGroup (Fin 5) → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), ReadsSources Γ C →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n:ℝ) ^ (2 - ε) ≤ (Γ.wires : ℝ) := by
  obtain ⟨n₀, h12⟩ := theorem12_ceil m hm
  obtain ⟨N, hN⟩ := eventually_atTop.1 (remark12_bound m hm c D hD ε hε n₀)
  refine ⟨N, fun n hn C hS1 hS hlev f hf Γ hread hout => ?_⟩
  have hD1 : 1 ≤ D n := by
    have := hlev ⟨0, hS1⟩
    omega
  obtain ⟨ht1, hn0, h576, hb⟩ := hN n hn C.S (D n) _ _ hS1 hS (by omega) rfl rfl
  exact hb.trans (h12 n (D n) _ C hD1 hS1 ht1 hlev _ rfl hn0 h576 f hf Γ hread hout)

/-- The hypothesis on the depth holds for every constant depth. -/
theorem tendsto_const_depth (d : ℕ) :
    Tendsto (fun n : ℕ => ((fun _ : ℕ => d) n : ℝ) * Real.log (Real.log n) / Real.log n)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 := h1.const_mul (d:ℝ)
  rw [mul_zero] at h2
  refine h2.congr (fun n => ?_)
  rw [mul_div_assoc]

/-- **The remark after Theorem 12 for constant depth.**  For `m ≥ 2`, an exponent `c`, a depth
`d` and `ε > 0`, for all large `n`: below AND/OR circuits with at most `n ^ c` gates and levels
below `d`, depth-three circuits over `ZMod m` computing a nonconstant function of the product of
`w ∈ A₅ⁿ` need at least `n ^ (2 - ε)` wires. -/
theorem theorem12_asymptotic_const (m : ℕ) (hm : 2 ≤ m) (c d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : AOCircuit n (alternatingGroup (Fin 5)),
      1 ≤ C.S → C.S ≤ n ^ c → (∀ g, C.level g < d) →
      ∀ f : alternatingGroup (Fin 5) → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), ReadsSources Γ C →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        (n:ℝ) ^ (2 - ε) ≤ (Γ.wires : ℝ) :=
  theorem12_asymptotic m hm c (fun _ => d) (tendsto_const_depth d) ε hε

end Switching
end DepthThree

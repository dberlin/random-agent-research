import Mathlib
import Lower

/-!
# The lower bound

* `wires_lower`: the lower bound for a fixed length `n` and a fixed parameter `b`, with explicit
  hypotheses and an explicit constant.
* `lower_general`: for every modulus `m ≥ 2` and locality `d`, and every predicate on `S4` that is
  not constant on some coset of the Klein four-group, circuits of depth at most three need
  `c n² / 2 ^ (16 √(log₂ n))` wires.
* `piBit_lower`: the case `m = 6`, `d = 1` of the point-image bit, the predicate for which
  `piBit_upper` (`OneS4Upper.lean`) gives a circuit with `n² + 3 n` wires.
-/

namespace DepthThree

open Finset

/-- The number of slots of the restricted word. -/
def Pslots (b : ℕ) : ℕ := 2 + 3 ^ b * (1 + 2 * b * (1 + 4 * 2 ^ b))

/-- The coefficient of the number of row wires in the condition of the engine. -/
def Acoef (m d : ℕ) : ℕ := (2 ^ (d + 1) - 1) * 2 ^ d * (Nat.clog 2 m * (d + 1)) + d

/-- The constant term in the condition of the engine. -/
def Azero (d b : ℕ) : ℕ := (2 ^ (d + 1) - 1) * (2 ^ d * (2 * (b * 2 ^ b)) + 1)

/-- The constant of the lower bound. -/
def Kconst (m d : ℕ) : ℕ := 16 * Qlen d * Acoef m d * d + 2 * Nat.clog 2 m * m

theorem Qlen_pos (d : ℕ) : 1 ≤ Qlen d := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  unfold Qlen
  omega

theorem word_fits (b H qQ : ℕ) (hq : qQ ≤ H) (hH : 1 ≤ H) :
    2 + 3 ^ b * (2 * (b * (1 + 2 ^ b * (2 * H + 2 * qQ))) + 1) ≤ Pslots b * H := by
  have h1 : 2 + 3 ^ b * (2 * (b * (1 + 2 ^ b * (2 * H + 2 * qQ))) + 1) ≤
      2 + 3 ^ b * (2 * (b * (1 + 2 ^ b * (2 * H + 2 * H))) + 1) := by gcongr
  refine h1.trans ?_
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  unfold Pslots
  generalize 3 ^ b = t3
  generalize 2 ^ b = t2
  nlinarith [Nat.zero_le (t3 * H'), Nat.zero_le (t3 * b * H')]

/-- **The lower bound at a fixed length.**  If `n² ≤ 2^(b²)` and `n` is large enough for the
restricted word with parameter `b`, then `n² ≤ K(m,d) · P(b)² · wires`. -/
theorem wires_lower {m : ℕ} (hm : 2 ≤ m) {n d b : ℕ} (Γ : GCircuit m (Fin n → S4))
    (hloc : Γ.Local d) (f : S4 → Bool) (g k₀ : S4) (hk : k₀ ∈ V4) (hne : f g ≠ f (g * k₀))
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod)
    (hD : n ^ 2 ≤ (2 ^ b) ^ b)
    (hbig : Pslots b * (Qlen d * (2 * Azero d b)) ≤ n)
    (hn : 4 * Nat.clog 2 m ≤ n ^ 2) :
    n ^ 2 ≤ Kconst m d * Pslots b ^ 2 * Γ.wires := by
  have hQ := Qlen_pos d
  have hP : 1 ≤ Pslots b := by unfold Pslots; omega
  have hM : 1 ≤ 2 ^ (d + 1) - 1 := by
    have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hA0 : 1 ≤ Azero d b := by
    unfold Azero
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  set H := n / Pslots b with hH
  set q := H / Qlen d with hq
  have hH1 : Qlen d * (2 * Azero d b) ≤ H := by
    rw [hH, Nat.le_div_iff_mul_le (by omega)]
    rw [Nat.mul_comm]
    exact hbig
  have hq1 : 2 * Azero d b ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    rw [Nat.mul_comm]
    exact hH1
  have hHpos : 1 ≤ H :=
    le_trans (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))) hH1
  have hqQ : q * Qlen d ≤ H := Nat.div_mul_le_self _ _
  have hPH : Pslots b * H ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hW1 : Γ.nIW ≤ Γ.wires := by unfold GCircuit.wires; omega
  have hW2 : Γ.nMW ≤ Γ.wires := by unfold GCircuit.wires; omega
  have hP2 : 1 ≤ Pslots b ^ 2 := Nat.one_le_pow _ _ hP
  by_cases hc : ∀ L, H * L ≤ d * Γ.nIW →
      (2 ^ (d + 1) - 1) * (2 ^ d * (Nat.clog 2 m * ((d + 1) * L) + 2 * (b * 2 ^ b)) + 1) + d * L
        ≤ q
  · have key := core hm Γ hloc f g k₀ hk hne hΓ H q hHpos
      ((word_fits b H (q * Qlen d) hqQ hHpos).trans hPH) hc
    have h1 : n ^ 2 ≤ Nat.clog 2 m * (m * Γ.nMW + 2) := hD.trans key
    have h2 : n ^ 2 ≤ 2 * Nat.clog 2 m * m * Γ.nMW := by nlinarith
    calc n ^ 2 ≤ 2 * Nat.clog 2 m * m * Γ.nMW := h2
      _ ≤ Kconst m d * Γ.wires := Nat.mul_le_mul (by unfold Kconst; omega) hW2
      _ = Kconst m d * 1 * Γ.wires := by ring
      _ ≤ Kconst m d * Pslots b ^ 2 * Γ.wires := by gcongr
  · push Not at hc
    obtain ⟨L, hL1, hL2⟩ := hc
    have e : (2 ^ (d + 1) - 1) * (2 ^ d * (Nat.clog 2 m * ((d + 1) * L) + 2 * (b * 2 ^ b)) + 1) +
        d * L = Acoef m d * L + Azero d b := by
      unfold Acoef Azero
      generalize 2 ^ (d + 1) - 1 = M
      ring
    rw [e] at hL2
    have h3 : q < 2 * (Acoef m d * L) := by omega
    have h4 : H * q ≤ 2 * Acoef m d * (d * Γ.nIW) := by
      calc H * q ≤ H * (2 * (Acoef m d * L)) := Nat.mul_le_mul_left _ h3.le
        _ = 2 * Acoef m d * (H * L) := by ring
        _ ≤ 2 * Acoef m d * (d * Γ.nIW) := Nat.mul_le_mul_left _ hL1
    have h5 : n ≤ 2 * (Pslots b * H) := by
      have := Nat.lt_mul_div_succ n (by omega : 0 < Pslots b)
      rw [← hH] at this
      nlinarith
    have hq0 : 1 ≤ q := le_trans (by omega) hq1
    have h6 : H ≤ 2 * (Qlen d * q) := by
      have := Nat.lt_mul_div_succ H (by omega : 0 < Qlen d)
      rw [← hq] at this
      nlinarith
    calc n ^ 2 ≤ (2 * (Pslots b * H)) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * Pslots b ^ 2 * H * H := by ring
      _ ≤ 4 * Pslots b ^ 2 * H * (2 * (Qlen d * q)) := Nat.mul_le_mul_left _ h6
      _ = 8 * Pslots b ^ 2 * Qlen d * (H * q) := by ring
      _ ≤ 8 * Pslots b ^ 2 * Qlen d * (2 * Acoef m d * (d * Γ.nIW)) := Nat.mul_le_mul_left _ h4
      _ = 16 * Qlen d * Acoef m d * d * Pslots b ^ 2 * Γ.nIW := by ring
      _ ≤ Kconst m d * Pslots b ^ 2 * Γ.wires := by
          unfold Kconst
          gcongr
          omega

/-! ### The choice of `b` and the asymptotic statement -/

/-- The parameter `b` used for length `n`. -/
def bOf (n : ℕ) : ℕ := Nat.sqrt (2 * Nat.clog 2 n) + 1

theorem sq_le_pow_bOf (n : ℕ) : n ^ 2 ≤ (2 ^ bOf n) ^ bOf n := by
  have h1 : 2 * Nat.clog 2 n < bOf n * bOf n := Nat.lt_succ_sqrt _
  calc n ^ 2 ≤ (2 ^ Nat.clog 2 n) ^ 2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) 2
    _ = 2 ^ (2 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (bOf n * bOf n) := Nat.pow_le_pow_right (by norm_num) h1.le
    _ = (2 ^ bOf n) ^ bOf n := by rw [pow_mul]

theorem Pslots_le (b : ℕ) : Pslots b ≤ 2 ^ (4 * b + 4) := by
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h3 : (3 : ℕ) ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by norm_num) b
  have h4 : (4 : ℕ) ^ b = 2 ^ b * 2 ^ b := by rw [← mul_pow]; norm_num
  have h16 : (2 : ℕ) ^ (4 * b + 4) = 16 * (2 ^ b * 2 ^ b) * (2 ^ b * 2 ^ b) := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]
    have : (16 : ℕ) ^ b = (2 ^ b * 2 ^ b) * (2 ^ b * 2 ^ b) := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [this]; ring
  unfold Pslots
  rw [h16]
  rw [h4] at h3
  generalize 2 ^ b = t at *
  generalize 3 ^ b = u at *
  have h5 : 1 + 2 * b * (1 + 4 * t) ≤ 11 * (t * t) := by nlinarith
  have h6 : u * (1 + 2 * b * (1 + 4 * t)) ≤ (t * t) * (11 * (t * t)) := Nat.mul_le_mul h3 h5
  nlinarith [Nat.mul_le_mul h2 h2]

theorem big_le (d b : ℕ) :
    Pslots b * (Qlen d * (2 * Azero d b)) ≤ 2 ^ (6 * b + 3 * d + 10) := by
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hd : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hQ : Qlen d ≤ 4 * 2 ^ d := by unfold Qlen; omega
  have hA : 2 * Azero d b ≤ 16 * (2 ^ d * 2 ^ d) * (2 ^ b * 2 ^ b) := by
    unfold Azero
    have hM : 2 ^ (d + 1) - 1 ≤ 2 * 2 ^ d := by rw [pow_succ]; omega
    have h7 : 2 ^ d * (2 * (b * 2 ^ b)) + 1 ≤ 4 * (2 ^ d * (2 ^ b * 2 ^ b)) := by
      have : b * 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hb
      nlinarith [Nat.mul_le_mul hd (Nat.mul_le_mul h2 h2)]
    calc 2 * ((2 ^ (d + 1) - 1) * (2 ^ d * (2 * (b * 2 ^ b)) + 1))
        ≤ 2 * ((2 * 2 ^ d) * (4 * (2 ^ d * (2 ^ b * 2 ^ b)))) := by gcongr
      _ = 16 * (2 ^ d * 2 ^ d) * (2 ^ b * 2 ^ b) := by ring
  calc Pslots b * (Qlen d * (2 * Azero d b))
      ≤ 2 ^ (4 * b + 4) * ((4 * 2 ^ d) * (16 * (2 ^ d * 2 ^ d) * (2 ^ b * 2 ^ b))) :=
        Nat.mul_le_mul (Pslots_le b) (Nat.mul_le_mul hQ hA)
    _ = 2 ^ (6 * b + 3 * d + 10) := by
        rw [show 6 * b + 3 * d + 10 = (4 * b + 4) + (2 + d + (4 + (d + d) + (b + b))) by ring]
        simp only [pow_add]
        norm_num

/-- For large `n` the hypotheses of `wires_lower` hold with `b = bOf n`. -/
theorem big_of_large (d n : ℕ) (hn : 2 ^ ((6 * d + 40) ^ 2) ≤ n) :
    Pslots (bOf n) * (Qlen d * (2 * Azero d (bOf n))) ≤ n := by
  have h1 : (6 * d + 40) ^ 2 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 _ (by norm_num)] at this
  have h2 : 6 * d + 40 ≤ Nat.sqrt (2 * Nat.clog 2 n) := by
    rw [Nat.le_sqrt]
    nlinarith
  have h3 : Nat.sqrt (2 * Nat.clog 2 n) * Nat.sqrt (2 * Nat.clog 2 n) ≤ 2 * Nat.clog 2 n :=
    Nat.sqrt_le _
  have hn1 : 1 < n := lt_of_lt_of_le (Nat.one_lt_two_pow (by positivity)) hn
  have h4 := Nat.pow_pred_clog_lt_self 2 hn1
  refine (big_le d (bOf n)).trans (le_trans (Nat.pow_le_pow_right (by norm_num) ?_) h4.le)
  unfold bOf
  generalize Nat.sqrt (2 * Nat.clog 2 n) = s at *
  generalize Nat.clog 2 n = t at *
  have : 2 * t ≥ 12 * s + 6 * d + 34 := by nlinarith
  rw [Nat.pred_eq_sub_one]
  omega

theorem Kconst_pos {m : ℕ} (hm : 2 ≤ m) (d : ℕ) : 1 ≤ Kconst m d := by
  have h1 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  have h2 : 1 ≤ Nat.clog 2 m * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h3 : 2 * Nat.clog 2 m * m = 2 * (Nat.clog 2 m * m) := by ring
  unfold Kconst
  omega

/-- The real-number form of the loss: `2 ^ (8 b + 8) ≤ 2 ^ 16 · 2 ^ (16 √(log₂ n))`. -/
theorem loss_le (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (8 * bOf n + 8)) ≤ 2 ^ (16 : ℕ) * (2 : ℝ) ^ (16 * Real.sqrt (Real.logb 2 n)) := by
  set L := Real.logb 2 n with hL
  set t := Nat.clog 2 n with ht
  set s := Nat.sqrt (2 * t) with hs
  have hn0 : (0 : ℝ) < n := by positivity
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hn0]
    simpa using (by exact_mod_cast hn : (2 : ℝ) ≤ n)
  have htL : (t : ℝ) ≤ L + 1 := by
    have h4 := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
    have h5 : ((t - 1 : ℕ) : ℝ) ≤ L := by
      rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hn0, Real.rpow_natCast]
      rw [Nat.pred_eq_sub_one] at h4
      exact_mod_cast h4.le
    have h6 : (t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) + 1 := by
      have : t ≤ (t - 1) + 1 := by omega
      exact_mod_cast this
    linarith
  have hss : ((s : ℝ)) ^ 2 ≤ 2 * t := by
    have : s * s ≤ 2 * t := Nat.sqrt_le _
    have h' : ((s * s : ℕ) : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  have hsq : (s : ℝ) ≤ 2 * Real.sqrt L := by
    have h0 : (0 : ℝ) ≤ 2 * Real.sqrt L := by positivity
    refine (pow_le_pow_iff_left₀ (by positivity) h0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have hb : ((8 * bOf n + 8 : ℕ) : ℝ) ≤ (16 : ℕ) + 16 * Real.sqrt L := by
    have : bOf n = s + 1 := rfl
    rw [this]
    push_cast
    linarith
  calc (2 : ℝ) ^ (8 * bOf n + 8) = (2 : ℝ) ^ ((8 * bOf n + 8 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (((16 : ℕ) : ℝ) + 16 * Real.sqrt L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
    _ = 2 ^ (16 : ℕ) * (2 : ℝ) ^ (16 * Real.sqrt L) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]

/-- **Lower bound.**  Fix a modulus `m ≥ 2` and a locality `d`.  There are `c > 0` and `n₀` such
that for all `n ≥ n₀` and every `f : S4 → Bool` that is not constant on some coset `g V` of the
Klein four-group, every circuit of depth at most three over `ZMod m` with `d`-local input wires
that computes `f` of the product of `n` letters has at least `c n² / 2 ^ (16 √(log₂ n))` wires. -/
theorem lower_general (m d : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (f : S4 → Bool) (g k₀ : S4), k₀ ∈ V4 →
      f g ≠ f (g * k₀) → ∀ Γ : GCircuit m (Fin n → S4), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        c * (n : ℝ) ^ 2 / (2 : ℝ) ^ (16 * Real.sqrt (Real.logb 2 n)) ≤ (Γ.wires : ℝ) := by
  have hK := Kconst_pos hm d
  have hKr : (0 : ℝ) < Kconst m d := by exact_mod_cast hK
  refine ⟨1 / (Kconst m d * 2 ^ (16 : ℕ)), by positivity,
    2 ^ ((6 * d + 40) ^ 2) + 4 * Nat.clog 2 m, ?_⟩
  intro n hn f g k₀ hk hne Γ hloc hΓ
  have hn1 : 2 ^ ((6 * d + 40) ^ 2) ≤ n := by omega
  have hn2 : 2 ≤ n := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((6 * d + 40) ^ 2) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega))) hn1
  have hn3 : 4 * Nat.clog 2 m ≤ n ^ 2 := le_trans (le_trans (Nat.le_add_left _ _) hn) (Nat.le_self_pow two_ne_zero n)
  have key := wires_lower hm Γ hloc f g k₀ hk hne hΓ (sq_le_pow_bOf n) (big_of_large d n hn1) hn3
  have hP : (Pslots (bOf n) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (8 * bOf n + 8) := by
    have h := Nat.pow_le_pow_left (Pslots_le (bOf n)) 2
    rw [← pow_mul, show (4 * bOf n + 4) * 2 = 8 * bOf n + 8 by ring] at h
    exact_mod_cast h
  have hloss := loss_le n hn2
  have hR : (0 : ℝ) < (2 : ℝ) ^ (16 * Real.sqrt (Real.logb 2 n)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have keyR : (n : ℝ) ^ 2 ≤ Kconst m d * (Pslots (bOf n) : ℝ) ^ 2 * Γ.wires := by
    exact_mod_cast key
  have hW : (0 : ℝ) ≤ Γ.wires := Nat.cast_nonneg _
  have h1 : (n : ℝ) ^ 2 ≤ Kconst m d * 2 ^ (16 : ℕ) *
      ((2 : ℝ) ^ (16 * Real.sqrt (Real.logb 2 n)) * Γ.wires) := by
    calc (n : ℝ) ^ 2 ≤ Kconst m d * (Pslots (bOf n) : ℝ) ^ 2 * Γ.wires := keyR
      _ ≤ Kconst m d * (2 ^ (16 : ℕ) * (2 : ℝ) ^ (16 * Real.sqrt (Real.logb 2 n))) * Γ.wires := by
          gcongr
          exact hP.trans hloss
      _ = _ := by ring
  rw [div_le_iff₀ hR, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **Lower bound for the point-image bit over `ZMod 6`.**  This is the predicate and the model of
`piBit_upper`, which gives `n² + 3 n` wires. -/
theorem piBit_lower : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ Γ : GCircuit 6 (Fin n → S4), Γ.Local 1 →
      (∀ w, Γ.out w = piBit (List.ofFn w).prod) →
      c * (n : ℝ) ^ 2 / (2 : ℝ) ^ (C * Real.sqrt (Real.logb 2 n)) ≤ (Γ.wires : ℝ) := by
  obtain ⟨c, hc, n₀, h⟩ := lower_general 6 1 (by norm_num)
  exact ⟨c, hc, 16, n₀, fun n hn Γ hloc hΓ =>
    h n hn piBit 1 vv vv_mem_V4 piBit_vv Γ hloc hΓ⟩

end DepthThree

#print axioms DepthThree.wires_lower
#print axioms DepthThree.lower_general
#print axioms DepthThree.piBit_lower
#print axioms DepthThree.piBit_upper

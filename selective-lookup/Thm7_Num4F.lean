module

public import Depth5Numerics

/-!
# Theorem 7 (iii): numerics of the sunflower parameters

Pure arithmetic, no circuits. With `ℓ = log₂ b` (rounded down), `e = d₀ + 2`,
`n = ⌊ℓ / e⌋`, `g = ⌊n / (4 d₀)⌋` the sunflower parameters are
`u₀ = 2 ℓ + 2` selected bits, `Np = 2^n` petals, sampling probability
`2^(-g)` (`Q + 1 = 2^g`) and expensive threshold `T = ⌈K₁⌉ 2^(ℓ + 1 - g)`.
`n4f_sel` lists the inequalities these satisfy for all large `ℓ`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Filter

namespace Thm7

/-- A quadratic in `n` is eventually below `2 ^ ⌊n / c⌋`. -/
theorem n4f_poly (K : ℝ) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (n / c) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  filter_upwards [d4n_eventually_pow_le (1 / (2 * c)) (by positivity) (4 * |K|) 2,
    eventually_ge_atTop (2 * c), eventually_ge_atTop 1] with n h1 h2 h3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h3
  have hK : K * ((n : ℝ) + 1) ^ 2 ≤ 4 * |K| * (n : ℝ) ^ 2 := by
    have h4 : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    calc K * ((n : ℝ) + 1) ^ 2 ≤ |K| * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| * (4 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h4 (abs_nonneg K)
      _ = 4 * |K| * (n : ℝ) ^ 2 := by ring
  refine hK.trans (h1.trans ?_)
  rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 (n / c)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hlt : n < n / c * c + c := Nat.lt_div_mul_add hc
  have hlt' : (n : ℝ) < ((n / c : ℕ) : ℝ) * c + c := by exact_mod_cast hlt
  have h2c : (2 * c : ℝ) ≤ n := by exact_mod_cast h2
  have e1 : (n : ℝ) * (1 / (2 * c)) = n / (2 * c) := by ring
  rw [e1, div_le_iff₀ (by positivity)]
  nlinarith

/-- `2 ^ g * 2 ^ (ℓ + 1 - g) = 2 * 2 ^ ℓ` for `g ≤ ℓ + 1`. -/
theorem n4f_pow_split (ℓ g : ℕ) (hg : g ≤ ℓ + 1) :
    (2 : ℝ) ^ g * 2 ^ (ℓ + 1 - g) = 2 * 2 ^ ℓ := by
  rw [← pow_add, Nat.add_sub_cancel' hg, pow_succ]
  ring

/-- **The sunflower parameters.** -/
theorem n4f_sel (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (F K₁ K₂ : ℝ) (hF : 0 < F) (hK₂ : 0 ≤ K₂) :
    ∃ n₀ : ℕ, ∀ ℓ n g : ℕ, n₀ * (d₀ + 2) ≤ ℓ → n = ℓ / (d₀ + 2) → g = n / (4 * d₀) →
      (d₀.factorial * (2 ^ n) ^ (d₀ + 1) + 1) * 8 ≤ 2 ^ ℓ ∧
      2 ≤ 2 ^ n ∧ 2 * ℓ + 2 ≤ 2 ^ n ∧ (2 * ℓ + 2) * 4 ≤ 2 ^ ℓ ∧ g ≤ ℓ + 1 ∧
      ((2 ^ n : ℕ) : ℝ) ^ (2 * ℓ + 2) *
        (1 - (1 / ((2 ^ g : ℕ) : ℝ)) ^ d₀) ^ (2 ^ n + 1 - (2 * ℓ + 2)) ≤ F ∧
      (1 + ((⌈K₁⌉₊ * 2 ^ (ℓ + 1 - g) : ℕ) : ℝ)) * (2 * ℓ + 2) * K₂ ≤ 2 ^ ℓ := by
  have hd0 : 0 < 4 * d₀ := by omega
  set K₃ : ℝ := 4 * (d₀ + 2) + |Real.log F| with hK₃
  set K₄ : ℝ := 4 * (⌈K₁⌉₊ + 1) * (d₀ + 2) * K₂ with hK₄
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((n4f_poly (16 * d₀.factorial) 1 one_pos).and
    ((n4f_poly (8 * (d₀ + 2)) 1 one_pos).and ((n4f_poly K₃ 2 two_pos).and
      ((n4f_poly K₄ (4 * d₀) hd0).and (eventually_ge_atTop 1)))))
  refine ⟨n₀, fun ℓ n g hℓ hn hg => ?_⟩
  have hnn : n₀ ≤ n := by rw [hn]; exact (Nat.le_div_iff_mul_le (by omega)).2 hℓ
  obtain ⟨P1, P2, P3, P4, P5⟩ := hn₀ n hnn
  rw [Nat.div_one] at P1 P2
  have hnℓ : (d₀ + 2) * n ≤ ℓ := by rw [hn, mul_comm]; exact Nat.div_mul_le_self ℓ _
  have hℓn : ℓ < (d₀ + 2) * (n + 1) := by
    have h := Nat.lt_div_mul_add (a := ℓ) (b := d₀ + 2) (by omega)
    rw [← hn] at h; linarith
  have hgd : g * d₀ ≤ n / 4 := by
    rw [hg, ← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self _ _
  have hgn : g ≤ n := by rw [hg]; exact Nat.div_le_self _ _
  have hn0 : n ≤ ℓ := le_trans (Nat.le_mul_of_pos_left n (by omega)) hnℓ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast P5
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hu₀ : ((2 * ℓ + 2 : ℕ) : ℝ) ≤ 2 * (d₀ + 2) * ((n : ℝ) + 1) := by
    have : 2 * ℓ + 2 ≤ 2 * ((d₀ + 2) * (n + 1)) := by omega
    have h' : ((2 * ℓ + 2 : ℕ) : ℝ) ≤ ((2 * ((d₀ + 2) * (n + 1)) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢; linarith
  have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0:ℝ) ≤ (n:ℝ) * ((n:ℝ) + 1) := by positivity
    linarith
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hn0
  -- P2 gives `4 u₀ ≤ 2^n`
  have hP2 : ((2 * ℓ + 2 : ℕ) : ℝ) * 4 ≤ 2 ^ n := by
    have h8 : (0 : ℝ) ≤ 8 * (d₀ + 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsq h8, mul_le_mul_of_nonneg_left hu₀ (by norm_num : (0:ℝ) ≤ 4)]
  have hP2n : (2 * ℓ + 2) * 4 ≤ 2 ^ n := by exact_mod_cast hP2
  refine ⟨?_, ?_, by omega, ?_, by omega, ?_, ?_⟩
  · -- the sunflower count
    have h16 : 16 * d₀.factorial ≤ 2 ^ n := by
      have h' : (16 * (d₀.factorial : ℝ)) ≤ 2 ^ n := by
        have h1 : 16 * (d₀.factorial : ℝ) ≤ 16 * d₀.factorial * ((n : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
          exact le_mul_of_one_le_right (by positivity) this
        linarith
      exact_mod_cast h'
    have hsplit : 2 ^ ℓ = 2 ^ n * 2 ^ (n * (d₀ + 1)) * 2 ^ (ℓ - (d₀ + 2) * n) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : n + n * (d₀ + 1) = (d₀ + 2) * n := by ring
      omega
    have hA : 1 ≤ 2 ^ (ℓ - (d₀ + 2) * n) := Nat.one_le_two_pow
    have hB : 1 ≤ 2 ^ (n * (d₀ + 1)) := Nat.one_le_two_pow
    have hf : 1 ≤ d₀.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [← pow_mul, hsplit]
    set X := 2 ^ (n * (d₀ + 1))
    set Y := 2 ^ (ℓ - (d₀ + 2) * n)
    have h1 : (d₀.factorial * X + 1) * 8 ≤ 16 * d₀.factorial * X := by nlinarith
    calc (d₀.factorial * X + 1) * 8 ≤ 16 * d₀.factorial * X := h1
      _ ≤ 2 ^ n * X := Nat.mul_le_mul_right _ h16
      _ ≤ 2 ^ n * X * Y := Nat.le_mul_of_pos_right _ (by omega)
  · have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) P5
    simpa using this
  · exact hP2n.trans (Nat.pow_le_pow_right (by norm_num) hn0)
  · -- the failure probability of a row
    set x : ℝ := (1 / ((2 ^ g : ℕ) : ℝ)) ^ d₀ with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx]; apply pow_le_one₀ (by positivity)
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
    have hx2 : x * 2 ^ n ≥ 2 ^ (n / 2) := by
      have e : x * 2 ^ n = 2 ^ (n - g * d₀) := by
        rw [hx]; push_cast
        rw [div_pow, one_pow, ← pow_mul, one_div, inv_mul_eq_div,
          div_eq_iff (by positivity), ← pow_add]
        congr 1; omega
      rw [e]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hN : ((2 ^ n + 1 - (2 * ℓ + 2) : ℕ) : ℝ) ≥ 2 ^ n - ((2 * ℓ + 2 : ℕ) : ℝ) := by
      have : 2 * ℓ + 2 ≤ 2 ^ n + 1 := by omega
      rw [Nat.cast_sub this]; push_cast; linarith
    have hpow1 : (1 - x) ^ (2 ^ n + 1 - (2 * ℓ + 2)) ≤
        Real.exp (-(x * ((2 ^ n + 1 - (2 * ℓ + 2) : ℕ) : ℝ))) := by
      rw [show -(x * ((2 ^ n + 1 - (2 * ℓ + 2) : ℕ) : ℝ)) =
        ((2 ^ n + 1 - (2 * ℓ + 2) : ℕ) : ℝ) * (-x) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) _
    have hpow2 : ((2 ^ n : ℕ) : ℝ) ^ (2 * ℓ + 2) =
        Real.exp (((2 * ℓ + 2 : ℕ) : ℝ) * (n * Real.log 2)) := by
      rw [Real.exp_nat_mul, ← Real.log_rpow (by norm_num) , Real.exp_log (by positivity)]
      push_cast; rw [Real.rpow_natCast]
    rw [hpow2]
    refine (mul_le_mul_of_nonneg_left hpow1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_log hF]
    apply Real.exp_le_exp.2
    have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hl20 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hu0 : (0 : ℝ) ≤ ((2 * ℓ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 : ((2 * ℓ + 2 : ℕ) : ℝ) * (n * Real.log 2) ≤
        2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 := by
      have : (n : ℝ) * Real.log 2 ≤ (n : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg (α := ℝ) n)
        linarith
      calc ((2 * ℓ + 2 : ℕ) : ℝ) * (n * Real.log 2)
          ≤ (2 * (d₀ + 2) * ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
            mul_le_mul hu₀ this (by positivity) (by positivity)
        _ = 2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 := by ring
    have e2 : ((2 * ℓ + 2 : ℕ) : ℝ) ≤ 2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ 2 * (d₀ + 2) := by positivity
      exact hu₀.trans (mul_le_mul_of_nonneg_left hsq this)
    have e3 : -Real.log F ≤ |Real.log F| * ((n : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      exact (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) this)
    have e4 : x * ((2 ^ n + 1 - (2 * ℓ + 2) : ℕ) : ℝ) ≥ x * 2 ^ n - ((2 * ℓ + 2 : ℕ) : ℝ) := by
      have h' : x * ((2 * ℓ + 2 : ℕ) : ℝ) ≤ ((2 * ℓ + 2 : ℕ) : ℝ) := mul_le_of_le_one_left hu0 hx1
      linarith [mul_le_mul_of_nonneg_left hN hx0]
    have eK : K₃ * ((n : ℝ) + 1) ^ 2 =
        4 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 + |Real.log F| * ((n : ℝ) + 1) ^ 2 := by
      rw [hK₃]; ring
    linarith
  · -- the light-gate count
    have hg1 : g ≤ ℓ + 1 := by omega
    have hsp := n4f_pow_split ℓ g hg1
    have hc0 : (0 : ℝ) ≤ ⌈K₁⌉₊ := Nat.cast_nonneg _
    have hP1 : (1 : ℝ) ≤ 2 ^ (ℓ + 1 - g) := one_le_pow₀ (by norm_num)
    push_cast
    have hU : (2 * (ℓ : ℝ) + 2) ≤ 2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 := by
      have h' := hu₀; push_cast at h'
      have : 2 * (d₀ + 2) * ((n : ℝ) + 1) ≤ 2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    have hT : 1 + (⌈K₁⌉₊ : ℝ) * 2 ^ (ℓ + 1 - g) ≤ (⌈K₁⌉₊ + 1) * 2 ^ (ℓ + 1 - g) := by
      linarith
    have h0 : (0 : ℝ) ≤ 2 * (⌈K₁⌉₊ + 1) * K₂ := by positivity
    have hP4 : (⌈K₁⌉₊ + 1) * (2 * (ℓ : ℝ) + 2) * K₂ * 2 ≤ 2 ^ g := by
      have h1 := mul_le_mul_of_nonneg_left hU h0
      calc (⌈K₁⌉₊ + 1) * (2 * (ℓ : ℝ) + 2) * K₂ * 2
          = 2 * (⌈K₁⌉₊ + 1) * K₂ * (2 * (ℓ : ℝ) + 2) := by ring
        _ ≤ 2 * (⌈K₁⌉₊ + 1) * K₂ * (2 * (d₀ + 2) * ((n : ℝ) + 1) ^ 2) := h1
        _ = K₄ * ((n : ℝ) + 1) ^ 2 := by rw [hK₄]; ring
        _ ≤ 2 ^ g := by rw [hg]; exact P4
    have hu0 : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hT (mul_nonneg hu0 hK₂)
    have h2 := mul_le_mul_of_nonneg_left hP4 (by positivity : (0 : ℝ) ≤ 2 ^ (ℓ + 1 - g))
    linarith

end Thm7

end SelectiveLookup

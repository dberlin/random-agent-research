module

public import Thm12_Sum

/-! # Theorem 12: combining the two kernel savings

Keep the smaller of the table-dependent linear saving and the uniform
quadratic saving. A uniform saving alone would not cover sparse differences. -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm12
open Finset
open scoped Classical
noncomputable section

private theorem lin_save (d k q g : ℕ) (hq : 1 ≤ q) (hg : 64 * (d + 1) ≤ g)
    (hk : d + 1 ≤ 3 * (k - 2)) :
    2 * (4 * d + 6) + 2 * (q * g) ≤ (16 * q * g / (2 * (d + 1))) * (k - 2) := by
  let j := 16 * q * g / (2 * (d + 1))
  have hj : 16 * q * g < (j + 1) * (2 * (d + 1)) := by
    rw [← Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_succ_self _
  have hqg : g ≤ q * g := Nat.le_mul_of_pos_left _ hq
  have he : 16 * q * g = 16 * (q * g) := by ring
  have ht : (j + 1) * (2 * (d + 1)) ≤ 6 * (j * (k - 2)) + 2 * (d + 1) := by
    nlinarith only [Nat.mul_le_mul_left j hk]
  change _ ≤ j * _
  omega

private theorem savings (d k q g E : ℕ) (hq : 1 ≤ q) (hg : 64 * (d + 1) ≤ g)
    (hk : d + 1 ≤ 3 * (k - 2)) (hsq : 2 * (4 * d + 6) + 2 * E + 3 * k ≤ k * k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
      ((2 : ℝ) ^ (j * d) * (1 / 2 ^ (16 * q) : ℝ) ^ g +
        2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) / 2 ^ ((k - 1) * j) ≤
        2 * ((1 / 2 : ℝ) ^ (2 * q * g / 2) + (1 / 2 : ℝ) ^ E) := by
  let j := min k (16 * q * g / (2 * (d + 1)))
  have hqg : g ≤ q * g := Nat.le_mul_of_pos_left _ hq
  have he : 16 * q * g = 16 * (q * g) := by ring
  have hj : 1 ≤ j := le_min (by omega) ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hjd : 2 * (j * (d + 1)) ≤ 16 * q * g := by
    rw [show 2 * (j * (d + 1)) = j * (2 * (d + 1)) by ring]
    exact (Nat.le_div_iff_mul_le (by omega)).mp (min_le_right _ _)
  have hjk : j ≤ k := min_le_left _ _
  have hsave : j * (j + 1) / 2 + (4 * d + 6) + min E (q * g) ≤ (k - 1) * j := by
    rcases hjk.eq_or_lt with h | h
    · rw [h]; exact save_of_sq _ _ _ (by omega)
    · apply save_of_lin _ _ _ _ (by omega)
      have hj' : j = 16 * q * g / (2 * (d + 1)) := by unfold j at *; omega
      rw [hj']
      have := lin_save d k q g hq hg hk
      omega
  refine ⟨j, hj, hjk, (qval_le d k g j _ _ hjd hsave).trans ?_⟩
  rw [show 2 * q * g = 2 * (q * g) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hp : (1 / 2 : ℝ) ^ (16 * q * g / 2) ≤ (1 / 2 : ℝ) ^ (q * g) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ha : 0 ≤ (1 / 2 : ℝ) ^ E := by positivity
  have hb : 0 ≤ (1 / 2 : ℝ) ^ (q * g) := by positivity
  rcases min_cases E (q * g) with h | h <;> rw [h.1] <;> linarith

private theorem half_bound (M T n : ℕ) (h : M + 4 * T ≤ n) :
    (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (4 * T) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) h) (by positivity : (0 : ℝ) ≤ 2 ^ M)).trans ?_
  rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

private theorem tail_bound (M T q : ℕ) (h : (M : ℝ) ≤ T * (2 : ℝ) ^ (256 * q)) (hq : 1 ≤ q) :
    Real.sqrt ((1 / 2 : ℝ) ^ (2 * q * 512 / 2)) ^ T *
      (1 + Real.sqrt ((1 / 2 : ℝ) ^ (2 * q * 512 / 2))) ^ M ≤ (1 / 2 : ℝ) ^ (4 * T) := by
  let z := (1 / 2 : ℝ) ^ (256 * q)
  have hz : Real.sqrt ((1 / 2 : ℝ) ^ (2 * q * 512 / 2)) = z := by
    rw [show 2 * q * 512 / 2 = 256 * q * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hz]
  have hzM : (M : ℝ) * z ≤ T := by
    unfold z
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    exact h
  have hz' : z ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow : (1 + z) ^ M ≤ (4 : ℝ) ^ T := by
    calc (1 + z) ^ M ≤ Real.exp z ^ M := pow_le_pow_left₀ (by unfold z; positivity)
            (by linarith [Real.add_one_le_exp z]) _
      _ = Real.exp (M * z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (T * (1 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (4 : ℝ) ^ T := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
  refine (mul_le_mul (pow_le_pow_left₀ (by unfold z; positivity) hz' T) hpow
    (by unfold z; positivity) (by positivity)).trans ?_
  rw [← mul_pow, pow_mul]; norm_num

namespace Data
variable {b B : ℕ} (D : Data b B)

theorem aggregate (q T t₀ H : ℕ) (hq : 1 ≤ q) (hT : 2 ≤ T) (ht : T ≤ 2 ^ b)
    (hM : ((2 ^ b : ℕ) : ℝ) ≤ T * (2 : ℝ) ^ (256 * q))
    (hlow : ∀ y : Word b → Bool, t₀ ≤ wtT y → wtT y ≤ T → 128 * 2 ^ b ≤ D.gOf y)
    (hhigh : ∀ y : Word b → Bool, 512 * wtT y ≤ D.gOf y)
    (hc : ((D.cfgs H H).card : ℝ) ≤ (2 : ℝ) ^ T) :
    ((D.cfgs H H).card : ℝ) * (∑ y ∈ D.heavy t₀, 2 * D.Qfun (2*q) (2^b + 4*T) y) < 1 := by
  have hlo : 2 ^ b + 4 * T ≤ 2 * q * (128 * 2 ^ b) / 2 := by
    have h := Nat.mul_le_mul_right (128 * 2 ^ b) (show 2 ≤ 2 * q by omega)
    omega
  have hs := D.hsum_of (2*q) (2^b + 4*T) t₀ T (128 * 2 ^ b) 512 hlow hhigh
  have he := add_le_add (add_le_add (half_bound _ _ _ hlo) (tail_bound _ _ _ hM hq))
    (half_bound (2 ^ b) T _ le_rfl)
  rw [← Finset.mul_sum]
  refine lt_of_le_of_lt (mul_le_mul hc (mul_le_mul_of_nonneg_left (hs.trans he) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (sum_nonneg fun y _ => D.Qfun_nonneg _ _ _)) (by positivity)) ?_
  calc (2 : ℝ) ^ T * (2 * ((1 / 2 : ℝ) ^ (4*T) + (1 / 2 : ℝ) ^ (4*T) + (1 / 2 : ℝ) ^ (4*T)))
      = 6 * (1 / 8 : ℝ) ^ T := by rw [pow_mul, show (1 / 8 : ℝ) = 2 * (1 / 2 : ℝ) ^ 4 by norm_num, mul_pow]; ring
    _ ≤ 6 * (1 / 8 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT) (by norm_num)
    _ < 1 := by norm_num

theorem per_table (Δ : ℝ) (q T t₀ H : ℕ) (hq : 1 ≤ q) (hT : 2 ≤ T) (hH : H ≤ T)
    (hk : 8 ≤ kcut Δ b) (hsq : 11 * H + 12 + 2 * (2 ^ b + 4 * T) ≤ kcut Δ b * kcut Δ b)
    (hlow : ∀ y : Word b → Bool, t₀ ≤ wtT y → wtT y ≤ T → 128 * 2 ^ b ≤ D.gOf y)
    (hhigh : ∀ y : Word b → Bool, 512 * wtT y ≤ D.gOf y) (ht : T ≤ 2 ^ b)
    (d : ℕ) (y : Word b → Bool) (hd : d ≤ H) (hs : 1 ≤ sFn Δ b d) (hy : t₀ ≤ wtT y) :
    ∃ j g : ℕ, 1 ≤ j ∧ j ≤ d - sFn Δ b d ∧ 2 * (d + 1) + 1 ≤ g ∧ 2 * g ≤ (D.act y).card ∧
      ((2 : ℝ) ^ (j * d) * (1 / 2 ^ (16 * q) : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
        2 ^ ((d - sFn Δ b d - 1) * j) ≤ 2 * D.Qfun (2*q) (2^b + 4*T) y := by
  have hg : 64 * (d + 1) ≤ D.gOf y := by
    rcases le_or_gt (wtT y) T with h | h
    · have := hlow y hy h; omega
    · have := hhigh y; omega
  have hkd : kk Δ b d ≤ d := by unfold sFn at hs; omega
  have hkl : d + 1 ≤ 3 * (kk Δ b d - 2) := by unfold kk; omega
  have hku : kcut Δ b ≤ kk Δ b d := le_max_right _ _
  have hsq' := hsq.trans (Nat.mul_le_mul hku hku)
  obtain ⟨j,hj,hjk,hval⟩ := savings d (kk Δ b d) q (D.gOf y) (2^b + 4*T) hq hg hkl (by omega)
  rw [show d - sFn Δ b d = kk Δ b d by unfold sFn; omega]
  exact ⟨j, _, hj, hjk, by omega, by unfold gOf; omega, hval⟩

end Data
end
end SelectiveLookup.Thm12

import Mathlib
import HeadlineLocal

/-!
# The bound for local input wires, uniformly in the number of letters read

`headline_local_uniform` is `headline_local` with an explicit constant and a threshold that does
not depend on `d`: the bound holds for all `d` with `2 ^ 17 * 576 ^ d ≤ n`, that is, for
`d ≤ (log₂ n - 17) / log₂ 576`.
-/

namespace DepthThree

theorem eventually_log_four :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, 4 * (96 * Real.logb 2 n) ^ 4 ≤ (n : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < Real.log 2 ^ 4 / (4 * 96 ^ 4) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 4)).def hε
  have h' : ∀ᶠ x : ℝ in Filter.atTop, 4 * (96 * Real.logb 2 x) ^ 4 ≤ x := by
    filter_upwards [h, Filter.eventually_ge_atTop (4:ℝ)] with x hx hx4
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg hx0, abs_of_nonneg (by positivity)]
      at hx
    have h3 : (Real.log x / Real.log 2) ^ 4 ≤ x / (4 * 96 ^ 4) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc Real.log x ^ 4 ≤ Real.log 2 ^ 4 / (4 * 96 ^ 4) * x := hx
        _ = _ := by ring
    have h4 : 4 * (96 * Real.logb 2 x) ^ 4 = 4 * 96 ^ 4 * (Real.log x / Real.log 2) ^ 4 := by
      rw [← Real.log_div_log]; ring
    rw [h4]
    calc 4 * 96 ^ 4 * (Real.log x / Real.log 2) ^ 4 ≤ 4 * 96 ^ 4 * (x / (4 * 96 ^ 4)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = x := by field_simp
  exact Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h')

theorem pell_le_three_pow (d : ℕ) : pell d ≤ 3 ^ d := by
  induction d with
  | zero => simp [pell]
  | succ d ih =>
    calc pell (d + 1) ≤ 3 * pell d := pell_succ_le d
      _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (d + 1) := by ring

/-- **The bound for local input wires, uniformly in `d`.**  For a fixed modulus `m ≥ 2` there is
`n₀` such that for all `n ≥ n₀` and all `d ≥ 1` with `2 ^ 17 · 576 ^ d ≤ n`, every circuit of
depth at most three over `ZMod m` whose input wires each read at most `d` letters and which
computes a nonconstant predicate of the ordered product of `n` letters of `A₅` has at least
`n² / (16384 · 96 ^ α · ℓ'(m, d) · (log₂ n) ^ α)` wires, where
`ℓ'(m, d) = localConst m d = 4 ^ d (⌈log₂ m⌉ (d + 1) + d) d · 2 pell(d) 2 ^ d`. -/
theorem headline_local_uniform (m : ℕ) (hm : 2 ≤ m) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d : ℕ, 1 ≤ d → 2 ^ 17 * 576 ^ d ≤ n →
      ∀ f : alternatingGroup (Fin 5) → Bool, (∃ g g', f g ≠ f g') →
      ∀ Γ : GCircuit m (Fin n → alternatingGroup (Fin 5)), Γ.Local d →
        (∀ w, Γ.out w = f (List.ofFn w).prod) →
        1 / (16384 * (96:ℝ) ^ alpha * (localConst m d : ℕ)) * (n : ℝ) ^ 2 /
          (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_log_four
  refine ⟨max n₁ (max m 4), ?_⟩
  intro n hn d hd hdn f hf Γ hloc hΓ
  have hmn : m ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : 4 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ n := hm.trans hmn
  have hℓ' : 1 ≤ localConst m d := localConst_pos hm hd
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = 4 ^ d * (2 * (pell d * 2 ^ d)) := ⟨_, rfl⟩
  obtain ⟨H, hlow, hup⟩ := exists_height n hn2
  have hk : (pell H : ℝ) < 96 * Real.logb 2 n := pell_lt_log n H hn2 hup
  have hk0 : (0:ℝ) < pell H := by exact_mod_cast pell_pos H
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hk4 : 4 * pell H ^ 4 ≤ n := by
    have h1 : (pell H : ℝ) ^ 4 ≤ (96 * Real.logb 2 n) ^ 4 := pow_le_pow_left₀ hk0.le hk.le 4
    have h2 : (4:ℝ) * (pell H : ℝ) ^ 4 ≤ n := by linarith
    exact_mod_cast h2
  have hK : (32 * (c₀ + 8) + 2) ^ 2 ≤ n := by
    have h24 : c₀ ≤ 2 * 24 ^ d := by
      rw [hc₀def]
      calc 4 ^ d * (2 * (pell d * 2 ^ d)) ≤ 4 ^ d * (2 * (3 ^ d * 2 ^ d)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_right _ (pell_le_three_pow d)))
        _ = 2 * 24 ^ d := by
            rw [show (24:ℕ) = 4 * 3 * 2 by norm_num, mul_pow, mul_pow]; ring
    have h1 : 1 ≤ 24 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 32 * (c₀ + 8) + 2 ≤ 322 * 24 ^ d := by omega
    calc (32 * (c₀ + 8) + 2) ^ 2 ≤ (322 * 24 ^ d) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 103684 * 576 ^ d := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm d 2, pow_mul]; norm_num
      _ ≤ 2 ^ 17 * 576 ^ d := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ n := hdn
  have hkn : (32 * (c₀ + 8) + 2) * pell H ^ 2 + 2 ≤ n := by
    have h1 : (2 * ((32 * (c₀ + 8) + 2) * pell H ^ 2)) ^ 2 ≤ n ^ 2 := by
      calc (2 * ((32 * (c₀ + 8) + 2) * pell H ^ 2)) ^ 2
          = (32 * (c₀ + 8) + 2) ^ 2 * (4 * pell H ^ 4) := by ring
        _ ≤ n * n := Nat.mul_le_mul hK hk4
        _ = n ^ 2 := by ring
    have h2 : 2 * ((32 * (c₀ + 8) + 2) * pell H ^ 2) ≤ n :=
      (Nat.pow_le_pow_iff_left (by norm_num)).1 h1
    omega
  have hP : pell H * 2 ^ H ≤ pell H ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (two_pow_le_pell H)
  have hPpos : 0 < pell H * 2 ^ H := Nat.mul_pos (pell_pos H) (by positivity)
  have hk1 : pell H ≤ pell H ^ 2 := Nat.le_self_pow (by norm_num) _
  have hK1 : pell H ^ 2 ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hq_hyp : 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1 ≤ n := by
    calc 32 * (pell H * 2 ^ H) * (c₀ + 8) + 2 * (pell H * 2 ^ H) + 1
        = (32 * (c₀ + 8) + 2) * (pell H * 2 ^ H) + 1 := by ring
      _ ≤ (32 * (c₀ + 8) + 2) * pell H ^ 2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hP) 1
      _ ≤ n := by omega
  obtain ⟨q', hq, hc₀q, hnq', hnq, hqn⟩ := exists_q' n (pell H * 2 ^ H) c₀ hPpos hq_hyp
  have hW := wires_lower_local hm goodClass_A5 splitTwo_A5 H d q' hd hmn hlow (by omega) hq hqn
    (by rw [← hc₀def]; exact hc₀q) hnq' f hf Γ hloc hΓ
  exact real_bound alpha rfl n H q' Γ.wires (localConst m d) hn2 hup hnq hW hℓ'

end DepthThree

#print axioms DepthThree.headline_local_uniform

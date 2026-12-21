import Mathlib
import Words
import Rectangle
import Model
import Layout
import Core
import Numeric

/-!
# Headline: a nearly quadratic wire bound for depth-three modular circuits on `A₅` words

The finite core `DepthThree.core` is proved in `Core.lean`; this file derives the asymptotic
statement from it.
-/

namespace DepthThree

/-- The exponent `α = 1 + 2 log_{1+√2} 2 = 2.5728…`. -/
noncomputable def alpha : ℝ := 1 + 2 * Real.logb (1 + Real.sqrt 2) 2

/-- The natural-number form of the bound: with the parameters of the headline, the hypothesis
of `core` fails. -/
theorem wires_lower_nat {m n : ℕ} (hm : 2 ≤ m) {G : Type} [Group G] {C : Set G}
    (hC : GoodClass G C) (h q' : ℕ) (hmn : m ≤ n) (hlow : n ^ 32 ≤ 2 ^ pell h)
    (hkn : pell h ≤ n) (hq : 8 ≤ q') (hqn : q' ≤ n)
    (hn : 1 + pell h * 2 ^ h * (2 + 32 * q') ≤ n)
    (f : G → Bool) (hf : ∃ g g', f g ≠ f g') (Γ : Circuit m n G) (hΓ : Γ.Computes f) :
    q' ^ 2 * pell h < Nat.clog 2 m * Γ.wires := by
  by_contra hcon
  push Not at hcon
  have hcore := core hm hC h q' hq hn f hf Γ hΓ hcon
  have hℓm : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hn2 : 2 ≤ n := hm.trans hmn
  refine no_small (pell h) _ _ (n ^ 6) hcore (smallSets_pos _ _) (smallSets_bound _) ?_ ?_
  · have h1 : Nat.clog 2 m * (m * Γ.wires) ≤ m * (q' ^ 2 * pell h) := by
      calc Nat.clog 2 m * (m * Γ.wires) = m * (Nat.clog 2 m * Γ.wires) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcon
    have h2 : m * (q' ^ 2 * pell h) ≤ n * (n ^ 2 * n) :=
      Nat.mul_le_mul hmn (Nat.mul_le_mul (Nat.pow_le_pow_left hqn 2) hkn)
    have h3 : Nat.clog 2 m * (m * Γ.wires + 2) ≤ n ^ 4 + 2 * n := by
      calc Nat.clog 2 m * (m * Γ.wires + 2)
          = Nat.clog 2 m * (m * Γ.wires) + 2 * Nat.clog 2 m := by ring
        _ ≤ n * (n ^ 2 * n) + 2 * n :=
            Nat.add_le_add (h1.trans h2) (Nat.mul_le_mul_left 2 (hℓm.trans hmn))
        _ = _ := by ring
    have a1 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn2 2
    have a2 : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn2 3
    have a3 : n ^ 6 = n ^ 2 * n ^ 4 := by ring
    have a4 : n ^ 4 = n ^ 3 * n := by ring
    have a5 : 2 ^ 3 * n ≤ n ^ 3 * n := Nat.mul_le_mul_right n a2
    have a6 : 2 ^ 2 * n ^ 4 ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ a1
    have a7 : 0 < n := by omega
    rw [a3]
    omega
  · calc (n ^ 6) ^ 16 = (n ^ 32) ^ 3 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (2 ^ pell h) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = 8 ^ pell h := by rw [pow_right_comm]; norm_num

/-- **Headline.**  For every fixed modulus `m ≥ 2` there are `c > 0` and `n₀` such that for all
`n ≥ n₀`, every depth-at-most-three circuit over `ZMod m` computing a nonconstant predicate of
the ordered product of `n` letters of `A₅` has at least `c · n² / (log₂ n) ^ α` wires. -/
theorem headline (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : alternatingGroup (Fin 5) → Bool,
      (∃ g g', f g ≠ f g') → ∀ Γ : Circuit m n (alternatingGroup (Fin 5)), Γ.Computes f →
        c * (n : ℝ) ^ 2 / (Real.logb 2 n) ^ alpha ≤ (Γ.wires : ℝ) := by
  have hℓ : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) hm
  have hℓ' : (0:ℝ) < (Nat.clog 2 m : ℕ) := by exact_mod_cast hℓ
  have h96 : 0 < (96:ℝ) ^ alpha := Real.rpow_pos_of_pos (by norm_num) alpha
  obtain ⟨n₁, hn₁⟩ := eventually_log_sq
  refine ⟨1 / (16384 * (96:ℝ) ^ alpha * (Nat.clog 2 m : ℕ)), by positivity, max n₁ m, ?_⟩
  intro n hn f hf Γ hΓ
  have hmn : m ≤ n := (le_max_right _ _).trans hn
  have hn2 : 2 ≤ n := hm.trans hmn
  obtain ⟨h, hlow, hup⟩ := exists_height n hn2
  have hk : (pell h : ℝ) < 96 * Real.logb 2 n := pell_lt_log n h hn2 hup
  have hk0 : (0:ℝ) < pell h := by exact_mod_cast pell_pos h
  have hE := hn₁ n ((le_max_left _ _).trans hn)
  have hkn : 600 * pell h ^ 2 + 2 ≤ n := by
    have h1 : (pell h : ℝ) ^ 2 ≤ (96 * Real.logb 2 n) ^ 2 :=
      pow_le_pow_left₀ hk0.le hk.le 2
    have h2 : (600 * (pell h : ℝ) ^ 2 + 2) ≤ n := by linarith
    exact_mod_cast h2
  have hP : pell h * 2 ^ h ≤ pell h ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (two_pow_le_pell h)
  have hPpos : 0 < pell h * 2 ^ h := Nat.mul_pos (pell_pos h) (by positivity)
  have hk1 : pell h ≤ pell h ^ 2 := Nat.le_self_pow (by norm_num) _
  obtain ⟨q', hq, hnq', hnq, hqn⟩ := exists_q n (pell h * 2 ^ h) hPpos (by omega)
  have hW := wires_lower_nat hm goodClass_A5 h q' hmn hlow (by omega) hq hqn hnq' f hf Γ hΓ
  exact real_bound alpha rfl n h q' Γ.wires (Nat.clog 2 m) hn2 hup hnq hW hℓ

end DepthThree

#print axioms DepthThree.core
#print axioms DepthThree.headline

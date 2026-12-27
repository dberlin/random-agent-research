module

public import AffineMem.Converse
public import AffineMem.AffineCost
public import AffineMem.Flags
public import AffineMem.Period

/-! # Theorem 2 (finite flags) -/

@[expose] public section

namespace AffineMemory

open Finset Module

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- The affine restriction can only increase the cost. -/
theorem costA_le_costAaff (α : ENNReal) (N : ℕ) : costA α C w N ≤ costAaff α C w N := by
  unfold costA costAaff
  apply sInf_le_sInf
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨Q, hQ.1, rfl⟩

/-- Theorem 2, formula (3): for every order `0 < a < 1`, `t = a/(1-a)` and every `N ≥ 1`,
`N L ≤ A_N ≤ A_N^aff = N min_{𝓜_N} Φ ≤ N (L + (1+t)(s-1-t)₊/s · k/N)`. -/
theorem theorem2_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N ∧
    costA (ENNReal.ofReal a) C w N ≤ costAaff (ENNReal.ofReal a) C w N ∧
    costAaff (ENNReal.ofReal a) C w N =
      (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) ∧
    limitLN N (a / (1 - a)) C w ≤ limitL (a / (1 - a)) C w +
      (1 + a / (1 - a)) * max ((s : ℝ) - 1 - a / (1 - a)) 0 / s *
        ((finrank (ZMod 2) C : ℝ) / N) :=
  ⟨costA_ge_limitL C w ha0 ha1 N, costA_le_costAaff C w _ N, costAaff_eq C w ha0 ha1 hN,
    limitLN_le C w (div_nonneg ha0.le (by linarith)) hs hN⟩

/-- Theorem 2: both subspace minima admit optimizers supported on a nested flag of at most
`k+1` spaces. -/
theorem theorem2_flags (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∃ μ, IsLawOn C μ ∧ Phi t C w μ = limitL t C w ∧ IsNested μ ∧
      (univ.filter fun V => μ V ≠ 0).card ≤ finrank (ZMod 2) C + 1) ∧
    (∃ μ, IsLawOnN N C μ ∧ Phi t C w μ = limitLN N t C w ∧ IsNested μ ∧
      (univ.filter fun V => μ V ≠ 0).card ≤ finrank (ZMod 2) C + 1) := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_flag_min C w t
  obtain ⟨ν, g1, g2, g3⟩ := exists_flag_minN C w t hN
  exact ⟨⟨μ, h1, h2, h3, card_support_of_nested C h1 h3⟩,
    ⟨ν, g1, g2, g3, card_support_of_nested C g1.1 g3⟩⟩

/-- Theorem 2: there is a positive integer `m₀` such that every multiple `N` of `m₀` attains
`A_N = A_N^aff = N L` simultaneously for every order below one. -/
theorem theorem2_period : ∃ m0 : ℕ, 0 < m0 ∧ ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 1 ≤ N → m0 ∣ N →
    costA (ENNReal.ofReal a) C w N = (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ∧
    costAaff (ENNReal.ofReal a) C w N = (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) := by
  obtain ⟨m0, hm, h⟩ := limitLN_eq_limitL_of_period C w
  refine ⟨m0, hm, fun a ha0 ha1 N hN hd => ?_⟩
  have e := costAaff_eq C w ha0 ha1 hN
  rw [h _ N hN hd] at e
  exact ⟨le_antisymm (e ▸ costA_le_costAaff C w _ N) (costA_ge_limitL C w ha0 ha1 N), e⟩

/-- `L` is the common limit per copy: explicit two-sided bound. -/
theorem theorem2_limit {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) :
    (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N ∧
    costAaff (ENNReal.ofReal a) C w N ≤
      (((N : ℝ) * limitL (a / (1 - a)) C w +
        (1 + a / (1 - a)) * max ((s : ℝ) - 1 - a / (1 - a)) 0 / s *
          (finrank (ZMod 2) C : ℝ) : ℝ) : EReal) := by
  obtain ⟨h1, _, h3, h4⟩ := theorem2_formula C w ha0 ha1 hs hN
  refine ⟨h1, ?_⟩
  rw [h3, EReal.coe_le_coe_iff]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := mul_le_mul_of_nonneg_left h4 hN'.le
  calc (N : ℝ) * limitLN N (a / (1 - a)) C w ≤ _ := this
    _ = _ := by field_simp

end AffineMemory

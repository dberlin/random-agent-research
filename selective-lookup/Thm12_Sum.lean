module

public import Thm12_Tau

/-!
# Theorem 12: the bad fraction and its sum

`Thm12.Data.hQ_of` is the hypothesis `hQ` of `Thm12.Data.net_of_data'` for the
bound `Thm12.Data.Qfun`, from two arithmetic facts about the kernel threshold,
and `Thm12.Data.hsum_of` bounds the sum of `Qfun` over the heavy tables by
splitting them at a weight `t₁`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6B (wt Yt)

variable {b B : ℕ} (D : Data b B)

namespace Data

/-- The sampling parameter of a table. -/
def gOf (y : Word b → Bool) : ℕ := (D.act y).card / 2

/-- The bound on the bad fraction of a table. -/
def Qfun (R' Emin : ℕ) (y : Word b → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) + (1 / 2 : ℝ) ^ Emin

theorem Qfun_nonneg (R' Emin : ℕ) (y : Word b → Bool) : 0 ≤ D.Qfun R' Emin y := by
  unfold Qfun
  positivity

/-- **The bad fraction of one configuration and one table.** -/
theorem hQ_of (Δ : ℝ) (t₀ capm R' Emin : ℕ)
    (hg : ∀ (d : ℕ) (y : Word b → Bool), d ≤ capm → t₀ ≤ wtT y →
      2 * (d + 1) + 1 ≤ D.gOf y ∧ 2 * (d + 1) ≤ R' * D.gOf y)
    (hsq : ∀ d : ℕ, d ≤ capm → 1 ≤ sFn Δ b d →
      2 * (4 * d + 6) + 2 * Emin + 3 * kk Δ b d ≤ kk Δ b d * kk Δ b d)
    (hlin : ∀ (d : ℕ) (y : Word b → Bool), d ≤ capm → t₀ ≤ wtT y → 1 ≤ sFn Δ b d →
      2 * (4 * d + 6) + 2 * Emin ≤ (R' * D.gOf y / (2 * (d + 1))) * (kk Δ b d - 2)) :
    ∀ (d : ℕ) (y : Word b → Bool), d ≤ capm → 1 ≤ sFn Δ b d → t₀ ≤ wtT y →
      ∃ j g : ℕ, 1 ≤ j ∧ j ≤ d - sFn Δ b d ∧ 2 * (d + 1) + 1 ≤ g ∧ 2 * g ≤ (D.act y).card ∧
        ((2 : ℝ) ^ (j * d) * (1 / 2 ^ R' : ℝ) ^ g + 2 ^ (j * (j + 1) / 2) * 2 ^ (4 * d + 6)) /
          2 ^ ((d - sFn Δ b d - 1) * j) ≤ D.Qfun R' Emin y := by
  intro d y hd hs hy
  obtain ⟨hg1, hg2⟩ := hg d y hd hy
  set k : ℕ := kk Δ b d with hk
  have hkd : k ≤ d := by
    unfold sFn at hs
    omega
  have hsub : d - sFn Δ b d = k := by
    unfold sFn
    omega
  set g : ℕ := D.gOf y with hgdef
  set jc : ℕ := R' * g / (2 * (d + 1)) with hjc
  have hjc1 : 1 ≤ jc := by
    rw [hjc]
    exact Nat.one_le_div_iff (by omega) |>.mpr hg2
  have hk1 : 1 ≤ k := by
    have := hsq d hd hs
    nlinarith [Nat.zero_le k]
  set j : ℕ := min k jc with hj
  have hj1 : 1 ≤ j := le_min hk1 hjc1
  have hjk : j ≤ k := min_le_left _ _
  have hjj : j ≤ jc := min_le_right _ _
  have hjd : 2 * (j * (d + 1)) ≤ R' * g := by
    have h1 : j * (2 * (d + 1)) ≤ R' * g :=
      le_trans (Nat.mul_le_mul_right _ hjj) (Nat.div_mul_le_self _ _)
    rw [show 2 * (j * (d + 1)) = j * (2 * (d + 1)) by ring]
    exact h1
  have hE : j * (j + 1) / 2 + (4 * d + 6) + Emin ≤ (k - 1) * j := by
    rcases eq_or_lt_of_le hjk with heq | hlt
    · rw [heq]
      exact save_of_sq k d Emin (hsq d hd hs)
    · refine save_of_lin k j d Emin (by omega) ?_
      have hjeq : j = jc := by
        rcases min_cases k jc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hj, h1] at hlt; omega
        · rw [hj, h1]
      rw [hjeq]
      exact hlin d y hd hy hs
  refine ⟨j, g, hj1, by rw [hsub]; exact hjk, hg1, ?_, ?_⟩
  · rw [hgdef, gOf, mul_comm]
    exact Nat.div_mul_le_self _ _
  have hq := qval_le d k g j R' Emin hjd hE
  rw [hsub]
  exact le_trans (by rw [hk]) hq

theorem wtT_eq_wt (y : Word b → Bool) : wtT y = wt y := rfl

/-- **The sum of the bad fractions over the heavy tables.** -/
theorem hsum_of (R' Emin t₀ t₁ Glow Rw : ℕ)
    (hlow : ∀ y : Word b → Bool, t₀ ≤ wtT y → wtT y ≤ t₁ → Glow ≤ D.gOf y)
    (hhigh : ∀ y : Word b → Bool, Rw * wtT y ≤ D.gOf y) :
    ∑ y ∈ D.heavy t₀, D.Qfun R' Emin y ≤
      (2 : ℝ) ^ 2 ^ b * (1 / 2 : ℝ) ^ (R' * Glow / 2) +
        Real.sqrt ((1 / 2 : ℝ) ^ (R' * Rw / 2)) ^ t₁ *
          (1 + Real.sqrt ((1 / 2 : ℝ) ^ (R' * Rw / 2))) ^ 2 ^ b +
        (2 : ℝ) ^ 2 ^ b * (1 / 2 : ℝ) ^ Emin := by
  classical
  set a : ℕ := R' * Rw / 2 with ha
  set z : ℝ := (1 / 2 : ℝ) ^ a with hz
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 := by
    rw [hz]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hcard : Fintype.card (Word b) = 2 ^ b := Thm6B.card_word b
  -- split the sum
  have hsplit : ∑ y ∈ D.heavy t₀, D.Qfun R' Emin y =
      ∑ y ∈ D.heavy t₀, (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) +
        ((D.heavy t₀).card : ℝ) * (1 / 2 : ℝ) ^ Emin := by
    unfold Qfun
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  have hfirst : ∑ y ∈ D.heavy t₀, (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) ≤
      (2 : ℝ) ^ 2 ^ b * (1 / 2 : ℝ) ^ (R' * Glow / 2) +
        Real.sqrt z ^ t₁ * (1 + Real.sqrt z) ^ 2 ^ b := by
    have hsp : ∑ y ∈ D.heavy t₀, (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) =
        ∑ y ∈ (D.heavy t₀).filter (fun y => wtT y ≤ t₁), (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) +
          ∑ y ∈ (D.heavy t₀).filter (fun y => ¬ wtT y ≤ t₁), (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsp]
    refine add_le_add ?_ ?_
    · have hterm : ∀ y ∈ (D.heavy t₀).filter (fun y => wtT y ≤ t₁),
          (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) ≤ (1 / 2 : ℝ) ^ (R' * Glow / 2) := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        have hG := hlow y (Finset.mem_filter.mp hy1).2 hy2
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hG)
      calc ∑ y ∈ (D.heavy t₀).filter (fun y => wtT y ≤ t₁), (1 / 2 : ℝ) ^ (R' * D.gOf y / 2)
          ≤ ∑ _y ∈ (D.heavy t₀).filter (fun y => wtT y ≤ t₁), (1 / 2 : ℝ) ^ (R' * Glow / 2) :=
            Finset.sum_le_sum hterm
        _ = (((D.heavy t₀).filter (fun y => wtT y ≤ t₁)).card : ℝ) *
              (1 / 2 : ℝ) ^ (R' * Glow / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ 2 ^ b * (1 / 2 : ℝ) ^ (R' * Glow / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine le_trans ?_ (D.card_heavy_le t₀)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    · have hterm : ∀ y ∈ (D.heavy t₀).filter (fun y => ¬ wtT y ≤ t₁),
          (1 / 2 : ℝ) ^ (R' * D.gOf y / 2) ≤ z ^ wt y := by
        intro y _
        have h1 : a * wt y ≤ R' * D.gOf y / 2 := by
          have h2 : a * wtT y ≤ R' * Rw * wtT y / 2 := by
            rw [ha, Nat.le_div_iff_mul_le (by norm_num)]
            have h4 : R' * Rw / 2 * 2 ≤ R' * Rw := Nat.div_mul_le_self _ _
            calc R' * Rw / 2 * wtT y * 2 = R' * Rw / 2 * 2 * wtT y := by ring
              _ ≤ R' * Rw * wtT y := Nat.mul_le_mul_right _ h4
          have h3 : R' * Rw * wtT y / 2 ≤ R' * D.gOf y / 2 := by
            refine Nat.div_le_div_right ?_
            calc R' * Rw * wtT y = R' * (Rw * wtT y) := by ring
              _ ≤ R' * D.gOf y := Nat.mul_le_mul_left _ (hhigh y)
          rw [← wtT_eq_wt]
          omega
        rw [hz, ← pow_mul]
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        exact h1
      refine le_trans (Finset.sum_le_sum hterm) ?_
      have hsub : (D.heavy t₀).filter (fun y => ¬ wtT y ≤ t₁) ⊆
          Finset.univ.filter fun y : Word b → Bool => t₁ < wt y := by
        intro y hy
        obtain ⟨-, hy2⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← wtT_eq_wt]; omega⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by positivity) ?_
      have h := sum_pow_wt_tail (α := Word b) z t₁ hz0 hz1
      rw [hcard] at h
      exact h
  have hsecond : ((D.heavy t₀).card : ℝ) * (1 / 2 : ℝ) ^ Emin ≤
      (2 : ℝ) ^ 2 ^ b * (1 / 2 : ℝ) ^ Emin :=
    mul_le_mul_of_nonneg_right (D.card_heavy_le t₀) (by positivity)
  linarith

end Data

end Thm12

end

end SelectiveLookup

module

public import Thm12_Cost
public import Thm12_Num

/-!
# Theorem 12: "for fixed `α, δ > 0` this is `2^(M - o(M))`"

`theorem12Budget : Theorem12Budget`. The Hamming ball of radius `t₀ - 1` with
`t₀ = ⌈M/b^(P₀)⌉` has at most `exp(t₀ (1 + log(b^(P₀) + 1))) = 2^(o(M))`
members, so the list bound of `theorem12Cost` is at least `2^((1-ε) M)` for
large `b`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

/-- The Hamming ball bound `∑_{i<t₀} binom(M,i) ≤ exp(t₀ (1 + log A))` for
`M + t₀ ≤ A t₀`. -/
theorem ballSize_le (b t₀ : ℕ) (ht : 1 ≤ t₀) (A : ℝ) (hA : ((2 ^ b : ℕ) : ℝ) + t₀ ≤ A * t₀) :
    (ballSize b t₀ : ℝ) ≤ Real.exp (t₀ * (1 + Real.log A)) := by
  have h1 : (ballSize b t₀ : ℝ) ≤ ∑ t ∈ range (t₀ + 1), (((2 ^ b).choose t : ℕ) : ℝ) := by
    unfold ballSize
    push_cast
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
    intro i hi
    rw [mem_range] at hi ⊢
    omega
  exact h1.trans ((Thm6B.sum_choose_le _ t₀ ht).trans (Thm6B.binom_bound_le _ t₀ ht A hA))

/-- `t₀ = ⌈M/b^(P₀)⌉ ≥ 1` and `M + t₀ ≤ (b^(P₀) + 1) t₀`. -/
theorem tZero_bounds (P0 : ℝ) (_hP0 : 0 < P0) (b : ℕ) (hb : 1 ≤ b) :
    1 ≤ tZero P0 b ∧ ((2 ^ b : ℕ) : ℝ) + tZero P0 b ≤ ((b : ℝ) ^ P0 + 1) * tZero P0 b ∧
      (tZero P0 b : ℝ) ≤ (2 : ℝ) ^ b / (b : ℝ) ^ P0 + 1 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hbp : (0 : ℝ) < (b : ℝ) ^ P0 := Real.rpow_pos_of_pos hb0 P0
  have hM : (0 : ℝ) < (2 : ℝ) ^ b / (b : ℝ) ^ P0 := by positivity
  have h1 : 1 ≤ tZero P0 b := Nat.one_le_ceil_iff.mpr hM
  refine ⟨h1, ?_, (Nat.ceil_lt_add_one hM.le).le⟩
  · have hge : (2 : ℝ) ^ b / (b : ℝ) ^ P0 ≤ tZero P0 b := Nat.le_ceil _
    have : ((2 : ℝ) ^ b) ≤ (b : ℝ) ^ P0 * tZero P0 b := by
      rw [div_le_iff₀ hbp] at hge
      linarith [hge]
    have hc : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by push_cast; ring
    rw [hc]
    nlinarith [Nat.cast_nonneg (α := ℝ) (tZero P0 b)]

end Thm12

open Thm12

/-- **"For fixed `α, δ > 0` this is `2^(M-o(M))`."** -/
theorem theorem12Budget : Theorem12Budget := by
  intro α δ P0 ε hα hδ hδ2 hP0 hε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set C1 : ℝ := 1 + Real.log 2 + P0 with hC1
  have hC1pos : (0 : ℝ) < C1 := by rw [hC1]; linarith
  have hq : (0 : ℝ) < ε * Real.log 2 := by positivity
  obtain ⟨N1, hN1⟩ := Thm12.ev_log_le_rpow P0 (4 * C1 / (ε * Real.log 2)) hP0
  obtain ⟨N2, hN2⟩ := Thm12.ev_rpow_le_two_pow 1 (8 * C1 / (ε * Real.log 2)) 1 one_pos
  obtain ⟨N2', hN2'⟩ := Thm12.ev_log_le_rpow 1 1 one_pos
  obtain ⟨N3, hN3⟩ := Thm12.ev_rpow_le_two_pow 0
    (4 * |Real.log (2 * α * δ ^ 2)| / (ε * Real.log 2)) 1 one_pos
  refine ⟨max (max N1 (max N2 N2')) (max N3 1), fun b hb B C free pin h τ hτ0 hτδ hsep 𝓛 hsel => ?_⟩
  have hb1 : 1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb
  have hbN1 : N1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbN2 : N2 ≤ b :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hb
  have hbN2' : N2' ≤ b :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hb
  have hbN3 : N3 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hblog : (0 : ℝ) ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
  have hbp : (0 : ℝ) < (b : ℝ) ^ P0 := Real.rpow_pos_of_pos hb0 P0
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  -- abbreviation for the scale `ε (log 2) M`
  set X : ℝ := ε * Real.log 2 * 2 ^ b with hX
  have hXpos : 0 < X := by rw [hX]; positivity
  obtain ⟨ht1, hAt, htle⟩ := Thm12.tZero_bounds P0 hP0 b hb1
  set t₀ := tZero P0 b with ht₀
  -- the list bound of `theorem12Cost`
  have hτ1 : τ < 1 := by nlinarith
  have hτ4 : τ < 4 * δ ^ 2 := by nlinarith
  have hcost := theorem12Cost b B C free pin h t₀ τ hτ0 hτ1 hsep 𝓛 α δ hδ hδ2 hτ4 hsel
  have hV1 : 1 ≤ ballSize b t₀ := by
    have h := Finset.single_le_sum (f := fun i => (2 ^ b).choose i) (fun i _ => Nat.zero_le _)
      (mem_range.mpr ht1)
    simpa [ballSize] using h
  have hVpos : (0 : ℝ) < ballSize b t₀ := by exact_mod_cast hV1
  have hstep1 : α * 2 ^ 2 ^ b / ballSize b t₀ * (2 * δ ^ 2) ≤ 𝓛.card := by
    refine le_trans ?_ hcost
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  -- the Hamming ball is small
  have hball : (ballSize b t₀ : ℝ) ≤ Real.exp (t₀ * (1 + Real.log ((b : ℝ) ^ P0 + 1))) :=
    Thm12.ballSize_le b t₀ ht1 _ hAt
  have hlogA : Real.log ((b : ℝ) ^ P0 + 1) ≤ Real.log 2 + P0 * Real.log b := by
    have h2 : (b : ℝ) ^ P0 + 1 ≤ 2 * (b : ℝ) ^ P0 := by
      have : (1 : ℝ) ≤ (b : ℝ) ^ P0 := Real.one_le_rpow (by exact_mod_cast hb1) hP0.le
      linarith
    calc Real.log ((b : ℝ) ^ P0 + 1) ≤ Real.log (2 * (b : ℝ) ^ P0) :=
          Real.log_le_log (by positivity) h2
      _ = Real.log 2 + P0 * Real.log b := by
          rw [Real.log_mul two_ne_zero (ne_of_gt hbp), Real.log_rpow hb0]
  have hL : (1 + Real.log ((b : ℝ) ^ P0 + 1)) ≤ C1 * (1 + Real.log b) := by
    have h1 : C1 * (1 + Real.log b) =
        (1 + Real.log 2) * (1 + Real.log b) + P0 * (1 + Real.log b) := by rw [hC1]; ring
    nlinarith
  have hLnn : 0 ≤ C1 * (1 + Real.log b) := by positivity
  -- `C1 (1 + log b) ≤ (ε log 2 / 4) b^P0`
  have hA1 : C1 * (1 + Real.log b) ≤ ε * Real.log 2 / 4 * (b : ℝ) ^ P0 := by
    have h := mul_le_mul_of_nonneg_left (hN1 b hbN1) (show (0:ℝ) ≤ ε * Real.log 2 / 4 by positivity)
    have he : ε * Real.log 2 / 4 * (4 * C1 / (ε * Real.log 2) * (1 + Real.log b)) =
        C1 * (1 + Real.log b) := by field_simp
    rw [he] at h
    exact h
  -- `C1 (1 + log b) ≤ (ε log 2 / 8) M`
  have hA2 : C1 * (1 + Real.log b) ≤ ε * Real.log 2 / 8 * 2 ^ b := by
    have hlogb := hN2' b hbN2'
    rw [Real.rpow_one, one_mul] at hlogb
    have h := hN2 b hbN2
    rw [Real.rpow_one, show (2 : ℝ) ^ (1 * (b : ℝ)) = (2 : ℝ) ^ b by
      rw [one_mul, Real.rpow_natCast]] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ ε * Real.log 2 / 8 by positivity)
    have he : ε * Real.log 2 / 8 * (8 * C1 / (ε * Real.log 2) * (b : ℝ)) = C1 * (b : ℝ) := by
      field_simp
    rw [he] at h'
    have h2 : C1 * (1 + Real.log b) ≤ C1 * (b : ℝ) := by nlinarith
    linarith
  -- the constant
  have hA3 : |Real.log (2 * α * δ ^ 2)| ≤ X / 4 := by
    have h := hN3 b hbN3
    rw [Real.rpow_zero, mul_one, show (2 : ℝ) ^ (1 * (b : ℝ)) = (2 : ℝ) ^ b by
      rw [one_mul, Real.rpow_natCast]] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ ε * Real.log 2 / 4 by positivity)
    have he : ε * Real.log 2 / 4 * (4 * |Real.log (2 * α * δ ^ 2)| / (ε * Real.log 2)) =
        |Real.log (2 * α * δ ^ 2)| := by field_simp
    rw [he] at h'
    rw [hX]
    linarith
  -- the exponent of the ball bound
  have hexp : (t₀ : ℝ) * (1 + Real.log ((b : ℝ) ^ P0 + 1)) ≤ X / 2 := by
    have hstep : (t₀ : ℝ) * (1 + Real.log ((b : ℝ) ^ P0 + 1)) ≤
        ((2 : ℝ) ^ b / (b : ℝ) ^ P0 + 1) * (C1 * (1 + Real.log b)) := by
      refine mul_le_mul htle hL ?_ (by positivity)
      have : (0 : ℝ) ≤ Real.log ((b : ℝ) ^ P0 + 1) := Real.log_nonneg (by linarith)
      linarith
    refine hstep.trans ?_
    have hmain : (2 : ℝ) ^ b / (b : ℝ) ^ P0 * (C1 * (1 + Real.log b)) ≤ X / 4 := by
      have h := mul_le_mul_of_nonneg_left hA1
        (show (0:ℝ) ≤ (2 : ℝ) ^ b / (b : ℝ) ^ P0 by positivity)
      refine h.trans (le_of_eq ?_)
      rw [hX]
      field_simp
    have hone : (1 : ℝ) * (C1 * (1 + Real.log b)) ≤ X / 8 := by
      rw [one_mul, hX]
      linarith
    have hsplit : ((2 : ℝ) ^ b / (b : ℝ) ^ P0 + 1) * (C1 * (1 + Real.log b)) =
        (2 : ℝ) ^ b / (b : ℝ) ^ P0 * (C1 * (1 + Real.log b)) +
          1 * (C1 * (1 + Real.log b)) := by ring
    rw [hsplit]
    linarith
  -- put it together
  have hLcard : (0 : ℝ) < 𝓛.card := lt_of_lt_of_le (by positivity) hstep1
  have hlogL : Real.log (α * 2 ^ 2 ^ b / ballSize b t₀ * (2 * δ ^ 2)) ≤ Real.log 𝓛.card :=
    Real.log_le_log (by positivity) hstep1
  have hexpand : Real.log (α * 2 ^ 2 ^ b / ballSize b t₀ * (2 * δ ^ 2)) =
      Real.log (2 * α * δ ^ 2) + 2 ^ b * Real.log 2 - Real.log (ballSize b t₀) := by
    rw [show α * 2 ^ 2 ^ b / (ballSize b t₀ : ℝ) * (2 * δ ^ 2) =
        (2 * α * δ ^ 2) * 2 ^ 2 ^ b / ballSize b t₀ by ring]
    rw [Real.log_div (by positivity) (ne_of_gt hVpos), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have hlogball : Real.log (ballSize b t₀) ≤ X / 2 := by
    have h := Real.log_le_log hVpos (hball.trans (Real.exp_le_exp.mpr hexp))
    rwa [Real.log_exp] at h
  have hfinal : (1 - ε) * 2 ^ b * Real.log 2 ≤ Real.log 𝓛.card := by
    have hc : -|Real.log (2 * α * δ ^ 2)| ≤ Real.log (2 * α * δ ^ 2) := neg_abs_le _
    have hgoal : (1 - ε) * 2 ^ b * Real.log 2 = 2 ^ b * Real.log 2 - X := by rw [hX]; ring
    have hkey : Real.log (2 * α * δ ^ 2) + 2 ^ b * Real.log 2 - Real.log (ballSize b t₀) ≤
        Real.log 𝓛.card := hexpand ▸ hlogL
    rw [hgoal]
    linarith
  have hpow : (2 : ℝ) ^ ((1 - ε) * 2 ^ b) ≤ 𝓛.card := by
    rw [show (2 : ℝ) ^ ((1 - ε) * 2 ^ b) = Real.exp ((1 - ε) * 2 ^ b * Real.log 2) by
      rw [Real.rpow_def_of_pos two_pos]; ring_nf]
    calc Real.exp ((1 - ε) * 2 ^ b * Real.log 2) ≤ Real.exp (Real.log 𝓛.card) :=
          Real.exp_le_exp.mpr hfinal
      _ = 𝓛.card := Real.exp_log hLcard
  exact hpow

end

end SelectiveLookup

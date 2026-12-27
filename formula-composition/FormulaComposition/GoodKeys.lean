module

public import FormulaComposition.Amplification
public import FormulaComposition.DualBCH
public import FormulaComposition.ForestCount
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.BinaryChart

open Finset Real

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
variable {q t s d r h : ℕ} [NeZero t]

/-- The same exceptional set works for every restriction, every bounded
forest, and every small formula, even after the key is revealed. -/
theorem simultaneous_keys (e : BinaryChart q F) (cu : CarlitzUchiyama)
    {C D τ δ : ℝ} (ha : ApproxAt (1 / 4) C) (hC : 0 ≤ C) (hD : C ≤ D)
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hd : r * D ≤ (d : ℝ))
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) (hgap : δ < τ ^ 2)
    (hb : (2 : ℝ) ^ h * ((2 * (t : ℝ) - 2) / Real.sqrt (Fintype.card F)) ≤ δ) :
    ∃ bad : Finset (Fin t → F),
      (bad.card : ℝ) ≤ (2 : ℝ) ^ q * 2 ^ q * (16 * q) ^ (s * d) * (2 ^ h / (τ ^ 2 - δ)) ∧
      ∀ a ∉ bad, ∀ A : Finset (Fin q), A.card ≤ h → ∀ c : Fin q → Bool,
        ∀ f : Formula (Fin q), 6 * (f.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ) →
          |overlap (fun x => boolSign (f.eval x)) (fun x => e.phase a (pin A c x))| ≤
            2 * (4 / 5 : ℝ) ^ r + (1 + exp D) ^ r * τ := by
  classical
  let cubes := (univ : Finset (Finset (Fin q))).filter fun A => A.card ≤ h
  let I := (cubes ×ˢ (univ : Finset (Fin q → Bool))) ×ˢ forestCover (Fin q) s d
  let tests (p : (Finset (Fin q) × (Fin q → Bool)) × List (Formula (Fin q))) :=
    univ.filter fun a : Fin t → F => τ ≤
      |overlap (wordSign p.2) (fun x => e.phase a (pin p.1.1 p.1.2 x))|
  have hI : (I.card : ℝ) ≤ (2 : ℝ) ^ q * 2 ^ q * (16 * q) ^ (s * d) := by
    have hc : cubes.card ≤ 2 ^ q := by simpa using card_le_univ cubes
    have hc' : (cubes.card : ℝ) ≤ 2 ^ q := by exact_mod_cast hc
    have hw := forestCover_card (α := Fin q) hs q (by exact_mod_cast hq) (by simp) d
    have he : ((univ : Finset (Fin q → Bool)).card : ℝ) = (2 : ℝ) ^ q := by simp
    unfold I
    rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul, he]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity)) hw
      (Nat.cast_nonneg _) (by positivity)
  have hp (p) (hmem : p ∈ I) : ((tests p).card : ℝ) ≤ 2 ^ h / (τ ^ 2 - δ) := by
    have hA : p.1.1.card ≤ h := (mem_filter.mp (mem_product.mp (mem_product.mp hmem).1).1).2
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hA
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
    have hsmall := (mul_le_mul_of_nonneg_right hpow (div_nonneg
      (by linarith : 0 ≤ 2 * (t : ℝ) - 2) (sqrt_nonneg (Fintype.card F)))).trans hb
    exact (e.pinned_list cu p.1.1 p.1.2 (wordSign p.2) (abs_wordSign p.2)
      hδ hτ hgap hsmall).trans (div_le_div_of_nonneg_right hpow (sub_nonneg.mpr hgap.le))
  refine ⟨I.biUnion tests, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (card_biUnion_le (s := I) (t := tests))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum hp).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI (div_nonneg (by positivity) (sub_nonneg.mpr hgap.le))
  · intro a good A hA c f hL
    apply amplified_cluster ha hC f id (fun x => e.phase a (pin A c x))
      (fun _ => e.abs_phase _ _) hs hD hL r hτ
    intro L hlen
    have hld : L.length ≤ d := Nat.cast_le.mp (hlen.trans hd)
    obtain ⟨w, hw, ew⟩ := forestCover_complete L hld
    have hi : ((A, c), w) ∈ I := mem_product.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hA⟩, mem_univ _⟩, hw⟩
    apply le_of_not_gt
    intro hbad
    apply good
    apply mem_biUnion.mpr
    refine ⟨((A, c), w), hi, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change τ ≤ |overlap (wordSign w) (fun x => e.phase a (pin A c x))|
    rw [show wordSign w = forestSign L by funext x; exact ew x]
    exact hbad.le

end FormulaComposition.BinaryChart

module

public import FormulaComposition.ConjunctionAndCorrelation
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition

open Finset

variable {K Y : Type} [Fintype Y]

/-- The pairwise correlation on a subcube. The alphabet of keys need not
be a group; the exceptional difference set is counted separately. -/
noncomputable def overlap (u v : Y → ℝ) : ℝ := expUnif fun y => u y * v y

theorem overlap_sum_right {ι : Type} (I : Finset ι) (f : Y → ℝ) (g : ι → Y → ℝ) :
    overlap f (fun y => ∑ i ∈ I, g i y) = ∑ i ∈ I, overlap f (g i) := by
  unfold overlap expUnif
  simp_rw [Finset.mul_sum]
  rw [sum_comm, sum_div]

theorem overlap_sum_left {ι : Type} (I : Finset ι) (f : ι → Y → ℝ) (g : Y → ℝ) :
    overlap (fun y => ∑ i ∈ I, f i y) g = ∑ i ∈ I, overlap (f i) g := by
  unfold overlap expUnif
  simp_rw [Finset.sum_mul]
  rw [sum_comm, sum_div]

variable [Nonempty Y]

theorem overlap_sign_self (f : Y → ℝ) (h : ∀ y, |f y| = 1) : overlap f f = 1 := by
  have hh : ∀ y, f y * f y = 1 := by
    intro y; rw [← sq, ← sq_abs, h, one_pow]
  unfold overlap expUnif
  simp only [hh, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- Signed Johnson list bound. Sign choices align both tails at once, so
there is no factor of two from taking positive and negative lists. -/
theorem johnson_list (A : Finset K) (g : K → Y → ℝ) (χ : Y → ℝ)
    (hχ : ∀ y, |χ y| = 1) {δ B t : ℝ} (ht : 0 ≤ t) (hgap : δ < t ^ 2)
    (hB : 0 ≤ B) (hc : ∀ a ∈ A, t ≤ |overlap χ (g a)|)
    (hrow : ∀ a ∈ A, ∑ b ∈ A, |overlap (g a) (g b)| ≤ B + A.card * δ) :
    (A.card : ℝ) ≤ B / (t ^ 2 - δ) := by
  classical
  have hp := sub_pos.mpr hgap
  by_cases hA : A.Nonempty
  · let s (a : K) := if 0 ≤ overlap χ (g a) then (1 : ℝ) else -1
    let v (a : K) (y : Y) := s a * g a y
    let V (y : Y) := ∑ a ∈ A, v a y
    have hsign (a : K) : |s a| = 1 := by unfold s; split <;> simp
    have hpos (a : K) : overlap χ (v a) = |overlap χ (g a)| := by
      have h : overlap χ (v a) = s a * overlap χ (g a) := by
        unfold overlap expUnif v
        rw [← mul_div_assoc, mul_sum]
        congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [h]
      unfold s
      split
      · next h => rw [abs_of_nonneg h, one_mul]
      · next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
    have hpair (a b : K) : overlap (v a) (v b) ≤ |overlap (g a) (g b)| := by
      have h : overlap (v a) (v b) = s a * s b * overlap (g a) (g b) := by
        unfold overlap expUnif v
        rw [← mul_div_assoc, mul_sum]
        congr 1; exact sum_congr rfl fun _ _ => by ring
      refine (le_abs_self _).trans ?_
      rw [h, abs_mul, abs_mul, hsign, hsign, one_mul, one_mul]
    have hlow : (A.card : ℝ) * t ≤ overlap χ V := by
      unfold V
      rw [overlap_sum_right]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := A) (fun a ha => (hc a ha).trans_eq (hpos a).symm)
    have hhigh : overlap V V ≤ (A.card : ℝ) * (B + A.card * δ) := by
      unfold V
      rw [overlap_sum_left]
      have step (a : K) (ha : a ∈ A) : overlap (v a) V ≤ B + A.card * δ := by
        unfold V
        rw [overlap_sum_right]
        exact (sum_le_sum fun b _ => hpair a b).trans (hrow a ha)
      simpa only [sum_const, nsmul_eq_mul, V] using sum_le_sum step
    have hcs : overlap χ V ^ 2 ≤ overlap V V := by
      have h := expUnif_cauchy_schwarz χ V
      simp only [sq] at h
      change overlap χ V * overlap χ V ≤ overlap χ χ * overlap V V at h
      rwa [overlap_sign_self χ hχ, one_mul, ← sq] at h
    have hh := ((pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht) hlow 2).trans hcs).trans hhigh
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hA) : (0 : ℝ) < A.card)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hA, card_empty, Nat.cast_zero]
    exact div_nonneg hB hp.le

/-- Counting the exceptional partners of one key suffices; all other pairs
are controlled by the small-bias bound on the chosen subcube. -/
theorem johnson_exceptions [Fintype K] [DecidableEq K] (g : K → Y → ℝ) (χ : Y → ℝ)
    (hχ : ∀ y, |χ y| = 1) {δ B t : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hgap : δ < t ^ 2)
    (hB : 0 ≤ B) (bad : K → Finset K) (hbad : ∀ a, ((bad a).card : ℝ) ≤ B)
    (hsmall : ∀ a b, b ∉ bad a → |overlap (g a) (g b)| ≤ δ)
    (hunit : ∀ a b, |overlap (g a) (g b)| ≤ 1) :
    ((univ.filter (fun a => t ≤ |overlap χ (g a)|)).card : ℝ) ≤ B / (t ^ 2 - δ) := by
  let A := univ.filter fun a => t ≤ |overlap χ (g a)|
  apply johnson_list A g χ hχ ht hgap hB (fun _ h => (mem_filter.mp h).2)
  intro a _
  calc
    _ ≤ ∑ b ∈ A, ((if b ∈ bad a then (1 : ℝ) else 0) + δ) := by
      refine sum_le_sum fun b _ => ?_
      split
      · exact (hunit a b).trans (le_add_of_nonneg_right hδ)
      · next h => rw [zero_add]; exact hsmall a b h
    _ = ((A.filter fun b => b ∈ bad a).card : ℝ) + A.card * δ := by
      rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add ((Nat.cast_le.mpr (card_le_card (fun b h => (mem_filter.mp h).2))).trans
      (hbad a)) le_rfl

end FormulaComposition

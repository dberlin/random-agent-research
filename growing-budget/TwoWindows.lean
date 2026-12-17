module

public import TwoWindowsSieve
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Nat

/-! Two independent digit windows give an absolute first-moment estimate
for all rational frequencies with bounded odd denominator. -/
@[expose] public section
namespace GrowingBudget
noncomputable section
open Finset
namespace Windows

private def digits (W : Finset ℕ) (x : ℚ) : ℝ :=
  ∏ j ∈ W, |Real.cos (Real.pi * 2^j * (x:ℝ))|

private def code (U : Finset ℕ) : ℕ := ∑ j ∈ U, 2^j

private theorem code_inj : Function.Injective code := geomSum_injective (by decide : 2 ≤ 2)

private theorem phase_code (U : Finset ℕ) (t : ℝ) :
    phase (code U * t) = ∏ j ∈ U, phase (2^j * t) := by
  induction U using Finset.induction_on with
  | empty => simp [code]
  | @insert i U hi ih =>
    rw [prod_insert hi, ← ih, show code (insert i U) = 2^i + code U by simp [code,hi]]
    push_cast
    rw [add_mul, phase_add]

private theorem expansion (W : Finset ℕ) (s : ℕ) (hW : ∀ i ∈ W, s ≤ i) (x : ℚ) :
    ‖∑ k ∈ ((W.image (fun j => j-s)).powerset.image code), phase (k*(2^s*(x:ℝ)))‖ =
      2^W.card * digits W x := by
  have inj : Set.InjOn (fun j => j-s) W := by
    intro i hi j hj h
    have := hW i hi
    have := hW j hj
    dsimp at h; omega
  rw [sum_image code_inj.injOn]
  simp_rw [phase_code]
  rw [← prod_one_add, prod_image inj, norm_prod]
  unfold digits
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [phase_digit, ← mul_assoc ((2:ℝ)^(i-s)), ← pow_add, Nat.sub_add_cancel (hW i hi),
    mul_assoc Real.pi]

/-- Mean square on one window, multiplied through by the support size of
the binary polynomial to avoid divisions. -/
private theorem window {n : ℕ} {S : Finset ℚ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^n)
    (s : ℕ) (W : Finset ℕ) (hW : W ⊆ Ico s (s+2*n)) :
    (2:ℝ)^W.card * ∑ x ∈ S, (digits W x)^2 ≤ 16 * (2:ℝ)^(2*n) := by
  let I := W.image (fun j => j-s)
  let A := I.powerset.image code
  have hl (i : ℕ) (hi : i ∈ W) := (mem_Ico.mp (hW hi)).1
  have inj : Set.InjOn (fun j => j-s) W := by
    intro i hi j hj h
    have := hl i hi
    have := hl j hj
    dsimp at h; omega
  have card : A.card = 2^W.card := by
    unfold A I
    rw [card_image_of_injective _ code_inj, card_powerset, card_image_of_injOn inj]
  have sub : A ⊆ range (2^(2*n)) := by
    intro k hk
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    apply Nat.geomSum_lt (by decide : 2 ≤ 2)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_powerset.mp hU hi)
    have := mem_Ico.mp (hW hj)
    omega
  have hs := large_sieve hS s A sub
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at hs
  unfold A I at hs
  simp_rw [expansion W s hl, mul_pow, ← mul_sum] at hs
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^W.card by positivity)
  linarith only [hs]

private theorem combine {n b : ℕ} {S : Finset ℚ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^n)
    {U V : Finset ℕ} (hu : U ⊆ Ico 0 (0+2*n)) (hv : V ⊆ Ico (2*n) (2*n+2*n))
    (hc : 4*n ≤ U.card + V.card + 2*b) :
    (∑ x ∈ S, digits U x * digits V x) ≤ 16 * (2:ℝ)^b := by
  have h1 := window hS _ U hu
  have h2 := window hS _ V hv
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq S (digits U) (digits V)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(U.card+V.card) by positivity)
  apply (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ (2:ℝ)^(U.card+V.card))).trans
  calc
    _ ≤ (16 * (2:ℝ)^(2*n)) * (16 * (2:ℝ)^(2*n)) := by
      rw [pow_add, mul_mul_mul_comm]
      exact h3
    _ = 16^2 * (2:ℝ)^(4*n) := by rw [show 4*n = 2*n + 2*n by omega, pow_add]; ring
    _ ≤ 16^2 * (2:ℝ)^(U.card+V.card+2*b) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
    _ = _ := by rw [pow_add, two_mul b, pow_add]; ring

end Windows
open Windows

/-- Absolute exterior factor bound from §5. It applies to every subset of the
reduced frequencies, including the one obtained by excluding zero. -/
theorem two_windows {m n b : ℕ} (S : Finset ℚ) (Z : Finset (Fin m))
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^n)
    (hw : 4*n ≤ m) (hz : m ≤ Z.card + 2*b) :
    (∑ x ∈ S, ∏ j ∈ Z, |Real.cos (Real.pi * 2^j.val * (x:ℝ))|) ≤ 16 * (2:ℝ)^b := by
  let W := Z.image Fin.val
  let U := W ∩ Ico 0 (0+2*n)
  let V := W ∩ Ico (2*n) (2*n+2*n)
  have sub : W ⊆ range m := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr i.isLt
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro j hj hk
    have := mem_Ico.mp (mem_inter.mp hj).2
    have := mem_Ico.mp (mem_inter.mp hk).2
    omega
  have cover : U ∪ V = range (4*n) ∩ W := by
    ext j
    by_cases h : j ∈ W
    · simp [U,V,h]; omega
    · simp [U,V,h]
  have hc : 4*n ≤ U.card + V.card + 2*b := by
    have hcard : W.card = Z.card := card_image_of_injective _ Fin.val_injective
    have hs : range (4*n) \ W ⊆ range m \ W := sdiff_subset_sdiff (range_mono hw) (Subset.refl _)
    have h := card_le_card hs
    have h' := card_sdiff_add_card_inter (range (4*n)) W
    rw [← cover, card_union_of_disjoint dis, card_range] at h'
    rw [card_sdiff_of_subset sub, card_range, hcard] at h
    omega
  apply le_trans _ (combine hS (U := U) (V := V) inter_subset_right inter_subset_right hc)
  apply sum_le_sum
  intro x _
  have he : (∏ j ∈ Z, |Real.cos (Real.pi * 2^j.val * (x:ℝ))|) = digits W x := by
    unfold digits W
    rw [prod_image Fin.val_injective.injOn]
  rw [he, digits, digits, digits, ← prod_union dis, cover]
  exact prod_le_prod_of_subset_of_le_one₀ inter_subset_right (fun _ _ => abs_nonneg _)
    (fun _ _ _ => Real.abs_cos_le_one _)

#print axioms two_windows
end
end GrowingBudget

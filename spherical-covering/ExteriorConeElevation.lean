module

public import ExteriorConeConvex
public import BernsteinCone
import all ExteriorConeConvex

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open BernsteinCone Set

/-- Common degree `D+1` controls for the sum of a row and `u` times a second row. -/
def raiseRow (D : ℕ) (p e : ℕ → ℝ) (k : ℕ) : ℝ :=
  k / ((D : ℝ) + 1) * (p (k-1) + e (k-1)) + (1 - k / ((D : ℝ) + 1)) * p k

@[simp] theorem raiseRow_zero (D : ℕ) (p e : ℕ → ℝ) : raiseRow D p e 0 = p 0 := by
  simp [raiseRow]

@[simp] theorem raiseRow_last (D : ℕ) (p e : ℕ → ℝ) :
    raiseRow D p e (D+1) = p D + e D := by
  simp [raiseRow, div_self (show (D : ℝ) + 1 ≠ 0 by positivity)]

variable {D : ℕ} {u : ℝ}

private theorem succ_weight (hu : u ∈ Icc (0:ℝ) 1) (i : Fin (D+1)) :
    (bernstein (D+1) u hu.1 hu.2).val i.succ * (i.succ.val / ((D : ℝ) + 1)) =
      u * (bernstein D u hu.1 hu.2).val i := by
  have hc : ((D+1).choose (i.val+1) : ℝ) * (i.val + 1 : ℝ) =
      ((D : ℝ) + 1) * D.choose i.val := by
    exact_mod_cast (Nat.add_one_mul_choose_eq D i.val).symm
  simp only [bernstein, Fin.val_succ, Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one]
  rw [← mul_div_assoc, mul_assoc _ (_ : ℝ) ((i.val : ℝ) + 1), hc]
  field_simp

private theorem castSucc_weight (hu : u ∈ Icc (0:ℝ) 1) (i : Fin (D+1)) :
    (bernstein (D+1) u hu.1 hu.2).val i.castSucc * (1 - i.castSucc.val / ((D : ℝ) + 1)) =
      (1-u) * (bernstein D u hu.1 hu.2).val i := by
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq D i.val).symm
  rw [Nat.cast_mul, Nat.cast_sub i.isLt.le, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
  simp only [bernstein, Fin.val_castSucc, show D+1-i.val = D-i.val+1 by omega, pow_succ]
  rw [one_sub_div (show (D : ℝ) + 1 ≠ 0 by positivity), ← mul_div_assoc, mul_assoc _ _
    ((D : ℝ) + 1 - i.val), hc]
  field_simp

/-- Split the two contributions at opposite endpoints before aligning their indices. -/
theorem mean_raiseRow (D : ℕ) (p e : ℕ → ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    (bernstein (D+1) u hu.1 hu.2).mean (fun i => raiseRow D p e i.val) =
      (bernstein D u hu.1 hu.2).mean (fun i => p i.val) +
      u * (bernstein D u hu.1 hu.2).mean (fun i => e i.val) := by
  unfold raiseRow
  rw [Weights.mean_add]
  unfold Weights.mean
  conv_lhs =>
    lhs; rw [Fin.sum_univ_succ]
  conv_lhs =>
    rhs; rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_div,
    zero_mul, mul_zero, zero_add, div_self (show (D : ℝ) + 1 ≠ 0 by positivity), sub_self, add_zero]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, succ_weight hu, ← mul_assoc _ _ (p _), castSucc_weight hu]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel]
  ring

variable {s : Strip} {W V : ℝ} {p e j : ℕ → ℝ}

/-- Average the supporting inequalities, allowing zero weights and signed controls. -/
theorem oriented_mean (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∀ k ≤ D, Oriented s (p k) W V (j k) 0) :
    Oriented s ((bernstein D u hu.1 hu.2).mean (fun i => p i.val)) W V
      ((bernstein D u hu.1 hu.2).mean (fun i => j i.val)) 0 := by
  let w := bernstein D u hu.1 hu.2
  have hp : 0 ≤ w.mean (fun i => p i.val) := by
    simpa only [w.mean_const] using w.mean_mono (fun i => (h i.val (Nat.le_of_lt_succ i.isLt)).nonneg)
  have hs (k : ℕ) (hk : k ≤ D) :=
    (oriented_iff (h k hk).nonneg (h k hk).weight).mp (h k hk)
  have avg {a σ : ℝ} {f : ℕ → ℝ} (hf : ∀ k ≤ D, Supports a (p k) W σ (f k)) :
      Supports a (w.mean (fun i => p i.val)) W σ (w.mean (fun i => f i.val)) := by
    intro r hr
    simpa only [Weights.mean_add, Weights.mean_mul, Weights.mean_const] using
      w.mean_mono (fun i => hf i.val (Nat.le_of_lt_succ i.isLt) r hr)
  refine (oriented_iff hp (h 0 (Nat.zero_le D)).weight).mpr ⟨?_, ?_, ?_, ?_⟩
  · simpa only [w.mean_const] using avg (f := fun _ => V) (fun k hk => (hs k hk).1)
  · simpa only [w.mean_const] using avg (f := fun _ => V) (fun k hk => (hs k hk).2.1)
  · exact avg (fun k hk => (hs k hk).2.2.1)
  · simpa only [w.mean_const] using avg (f := fun _ => 0) (fun k hk => (hs k hk).2.2.2)

/-- Test both rows at the higher degree, then recover the affine correction in the price. -/
theorem oriented_raiseRow (hu : u ∈ Icc (0:ℝ) 1)
    (h : ∀ k ≤ D+1, Oriented s (raiseRow D p e k) W V (raiseRow D j 0 k) 0) :
    Oriented s ((bernstein D u hu.1 hu.2).mean (fun i => p i.val) +
      u * (bernstein D u hu.1 hu.2).mean (fun i => e i.val)) W V
      ((bernstein D u hu.1 hu.2).mean (fun i => j i.val)) 0 := by
  simpa only [mean_raiseRow D p e hu, mean_raiseRow D j 0 hu, Pi.zero_apply,
    Weights.mean_const, mul_zero, add_zero] using oriented_mean hu h

/-- A common upper control bounds either orientation; the price can only increase. -/
theorem oriented_mono {p j P jp jm : ℝ} (h : Oriented s p W V j 0)
    (hp : p ≤ P) (hjp : jp ≤ j) (hjm : jm ≤ j) : Oriented s P W V jp jm := by
  have bound (a : ℝ) (ha : 0 ≤ a) : a*p*W ≤ a*P*W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha) h.weight
  refine ⟨h.nonneg.trans hp, h.weight, h.first.trans (bound _ (by cases s <;> norm_num [Strip.b])),
    le_trans ?_ (h.second.trans (bound _ (by cases s <;> norm_num [Strip.b])))⟩
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl ((max_le hjp hjm).trans (le_max_left _ _))) 2

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left

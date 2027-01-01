module

public import PromiseGuardTensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

variable {G A : Type} {J : G → Type} [Fintype G] [Fintype A] [∀ i, Fintype (J i)]

structure Series (G : Type) where
  support : Finset (G → ℕ)
  coeff : (G → ℕ) → ℝ

def Series.value (P : Series G) (t : G → ℝ) :=
  ∑ α ∈ P.support, P.coeff α * mon α t

def Series.mass (P : Series G) := ∑ α ∈ P.support, |P.coeff α|

omit [Fintype G] in
lemma Series.mass_nn (P : Series G) : 0 ≤ P.mass := sum_nonneg fun _ _ => abs_nonneg _

/-- Weighted Cauchy first, then interchange the two finite sums. -/
lemma energy (P : Series G) (t : A → G → ℝ)
    (mom : ∀ α ∈ P.support, ∑ a, mon α (t a)^2 ≤ 2) :
    ∑ a, P.value (t a)^2 ≤ 2 * P.mass^2 := by
  let f := fun α a => |P.coeff α| * mon α (t a)^2
  have step (a : A) : P.value (t a)^2 ≤ P.mass * ∑ α ∈ P.support, f α a := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul P.support (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro α _
    rw [mul_pow,← mul_assoc,← sq,sq_abs]
  apply (sum_le_sum (s:=univ) (fun a _ => step a)).trans
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ P.mass * ∑ α ∈ P.support, |P.coeff α| * 2 := by
      apply mul_le_mul_of_nonneg_left _ P.mass_nn
      apply sum_le_sum
      intro α h
      unfold f
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mom α h) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; unfold Series.mass; ring

def radius (B v : ℕ) : ℝ := (2:ℝ)^(-((B:ℝ)*v)/4)

lemma payment (v α : G → ℕ) {B L n : ℕ}
    (floor : 8*n ≤ B*L) (order : L ≤ ∑ i, v i * α i) :
    ((2:ℝ)^n) * ∏ i, (radius B (v i))^α i ≤ 1 := by
  have e (i : G) : (radius B (v i))^α i =
      (2:ℝ)^((-((B:ℝ)*v i)/4)*(α i:ℝ)) :=
    (Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) _ _).symm
  simp_rw [e]
  rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast (2:ℝ) n,
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2)
  have cost : 8*(n:ℝ) ≤ (B:ℝ) * ∑ i, (v i:ℝ)*(α i:ℝ) := by
    exact_mod_cast floor.trans (Nat.mul_le_mul_left B order)
  have scale : ∑ i, -((B:ℝ)*v i)/4*(α i:ℝ) =
      (-(B:ℝ)/4) * ∑ i, (v i:ℝ)*(α i:ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [scale]
  linarith only [cost,Nat.cast_nonneg (α:=ℝ) n]

theorem coded_energy [∀ i, Nonempty (J i)] (P : Series G) (v : G → ℕ)
    (c : ∀ i, A → Cube (J i)) (y : ∀ i, J i → ℝ) {B L n : ℕ}
    (size : Fintype.card A = 2^n) (floor : 8*n ≤ B*L)
    (order : ∀ α ∈ P.support, L ≤ ∑ i, v i * α i)
    (coh : ∀ i a b, a ≠ b → |corr (word (c i) a) (word (c i) b)| ≤ radius B (v i))
    (unit : ∀ i j, |y i j| ≤ 1) :
    ∑ a, P.value (scores c y a)^2 ≤ 2 * P.mass^2 := by
  apply energy
  intro α h
  apply gram α c y unit (δ:=fun i => radius B (v i)) (fun i => by unfold radius; positivity) coh
  rw [size,Nat.cast_pow,Nat.cast_ofNat]
  exact payment v α floor (order α h)

end PartialComposition.PromiseGuard

module

public import PromiseGuardUniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard
open Unbounded.PromiseCode
open Finset
open scoped Classical

open Polynomial

/-- Apply endpoint Markov to a translated half-interval, with the sign
chosen for the one-sided drop needed by the guard. -/
lemma tangent {n : ℕ} (P : ℝ[X]) (deg : P.natDegree ≤ n)
    (unit : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x| ≤ 4/3) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    -(4*(n:ℝ)^2) ≤ P.derivative.eval x := by
  let L : ℝ[X] := C x + C (1/2:ℝ)*(X-1)
  let Q := C (-1/2:ℝ) * P.comp L
  have ld : L.natDegree ≤ 1 := by
    unfold L
    apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have dq : Q.degree ≤ n := by
    apply degree_le_natDegree.trans
    apply WithBot.coe_le_coe.mpr
    exact (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
      ((mul_le_of_le_one_right (Nat.zero_le _) ld).trans deg))
  have cap (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |Q.eval t| ≤ 1 := by
    have eq : L.eval t = x + (1/2)*(t-1) := by simp [L]
    have inside : L.eval t ∈ Set.Icc (-1:ℝ) 1 := by
      rw [eq]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [show Q = C (-1/2:ℝ)*P.comp L from rfl,eval_mul,eval_C,eval_comp,abs_mul,
      abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
    linarith only [unit _ inside]
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k:=1) le_rfl dq cap
  rw [Function.iterate_one,Chebyshev.derivative_T_eval_one,Int.cast_natCast] at h
  have e : L.eval 1 = x := by simp [L]
  have der : L.derivative.eval 1 = 1/2 := by simp [L]
  unfold Q at h
  rw [derivative_C_mul,derivative_comp,eval_mul,eval_C,eval_mul,eval_comp,e,der] at h
  linarith only [h]

theorem drop {d : ℕ} (P : ℝ[X]) (deg : P.natDegree ≤ 10*d)
    (unit : ∀ x ∈ Set.Icc (-1:ℝ) 1, |P.eval x| ≤ 4/3)
    (big : 200 ≤ d) (high : 49/50 ≤ P.eval 0) : 19/20 ≤ P.eval (2/(d:ℝ)^4) := by
  have h : (200:ℝ) ≤ d := by exact_mod_cast big
  let t := 2/(d:ℝ)^4
  have pos : (0:ℝ) < d := by linarith
  have tp : 0 < t := by unfold t; positivity
  have ds : 40000 ≤ (d:ℝ)^2 := by nlinarith
  have hi : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope P.eval (fun z => P.derivative.eval z)
    tp P.continuous.continuousOn (fun z _ => P.hasDerivAt z)
  have l := tangent P deg unit hx.1.le (hx.2.le.trans hi)
  rw [eq,sub_zero,le_div_iff₀ tp] at l
  push_cast at l
  have cap : -(3/100:ℝ) ≤ -(4*(10*(d:ℝ))^2)*t := by
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ds (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  change 19/20 ≤ P.eval t
  linarith only [high,l,cap]

end PartialComposition.PromiseGuard

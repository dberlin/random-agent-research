module

public import PromiseSuffixOrder
public import Mathlib.Analysis.Complex.PhragmenLindelof

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Endpoint
open scoped Classical

lemma expI (z : ℂ) : ‖Complex.exp (z*Complex.I)‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp,Complex.mul_I_re]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

lemma circle_pair (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| ∧
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have a := expI z
  have b := expI (-z)
  rw [Complex.neg_im,abs_neg] at b
  constructor
  · rw [Complex.cos,norm_div,Complex.norm_ofNat]
    linarith only [norm_add_le (Complex.exp (z*Complex.I)) (Complex.exp (-z*Complex.I)),a,b]
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  linarith only [norm_sub_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I)),a,b]

lemma cheap (i : ℤ) (d : ℕ) (h : i.natAbs ≤ d) (z : ℂ) :
    |((i:ℂ)*z).im| ≤ d * |z.im| := by
  have hi : |i| ≤ (d:ℤ) := abs_le.mpr ⟨by omega,by omega⟩
  have le : |(i:ℝ)| ≤ d := by exact_mod_cast hi
  rw [show (i:ℂ) = ((i:ℝ):ℂ) by simp,Complex.im_ofReal_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

structure ExtendsPhase (d : ℕ) (f : ℝ → ℝ) (F : ℂ → ℂ) (C : ℝ) : Prop where
  entire : Differentiable ℂ F
  trace : ∀ x : ℝ, F x = f x
  nonneg : 0 ≤ C
  bound : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (d * |z.im|)

lemma extend_phase {d : ℕ} {f : ℝ → ℝ} (h : Trig d f) : ∃ F C, ExtendsPhase d f F C := by
  induction h with
  | @const d a =>
    refine ⟨fun _ => (a:ℂ),|a|,differentiable_const _,fun _ => rfl,abs_nonneg _,?_⟩
    intro z
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  | @cos d i cost =>
    refine ⟨fun z => Complex.cos (i*z),1,by fun_prop,fun x => by simp,zero_le_one,?_⟩
    intro z
    rw [one_mul]
    exact (circle_pair _).1.trans (Real.exp_le_exp.mpr (cheap i d cost z))
  | @sin d i cost =>
    refine ⟨fun z => Complex.sin (i*z),1,by fun_prop,fun x => by simp,zero_le_one,?_⟩
    intro z
    rw [one_mul]
    exact (circle_pair _).2.trans (Real.exp_le_exp.mpr (cheap i d cost z))
  | add _ _ ea eb =>
    obtain ⟨F,A,a⟩ := ea
    obtain ⟨G,B,b⟩ := eb
    refine ⟨fun z => F z + G z,A+B,a.entire.add b.entire,
      fun x => by rw [a.trace,b.trace,Complex.ofReal_add],add_nonneg a.nonneg b.nonneg,?_⟩
    intro z
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (a.bound z) (b.bound z))
  | @mul d i j f g _ _ le ea eb =>
    obtain ⟨F,A,a⟩ := ea
    obtain ⟨G,B,b⟩ := eb
    refine ⟨fun z => F z * G z,A*B,a.entire.mul b.entire,
      fun x => by rw [a.trace,b.trace,Complex.ofReal_mul],mul_nonneg a.nonneg b.nonneg,?_⟩
    intro z
    rw [norm_mul]
    have h := mul_le_mul (a.bound z) (b.bound z) (norm_nonneg _) ((norm_nonneg _).trans (a.bound z))
    rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,← Nat.cast_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (abs_nonneg _))) (mul_nonneg a.nonneg b.nonneg))

end PartialComposition.Suffix

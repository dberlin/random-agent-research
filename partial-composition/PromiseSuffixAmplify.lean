module

public import PromiseSuffixOrdinary
public import Rounding

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Real
open scoped Classical
variable {ι : Type} {p : (ι → ℝ) → ℝ} {F : (ι → ℂ) → ℂ}
  {rule : Finset ι → ℕ → Prop} {L : ℝ}

private lemma complex_cubic_bound {C R : ℝ} (cn : 0 ≤ C) (one : 1 ≤ R)
    {z : ℂ} (h : ‖z‖ ≤ C*R) :
    ‖z*((3-z^2)/2)‖ ≤ (C*(3+C^2))*R^3 := by
  have rp : 0 ≤ R := zero_le_one.trans one
  have mid : ‖3-z^2‖ ≤ (3+C^2)*R^2 := by
    apply (norm_sub_le (3:ℂ) (z^2)).trans
    rw [Complex.norm_ofNat,norm_pow,add_mul]
    refine add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ one)) ?_
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_mul,norm_div,Complex.norm_ofNat]
  have small : ‖3-z^2‖ / 2 ≤ (3+C^2)*R^2 := by linarith only [mid,norm_nonneg (3-z^2)]
  exact (mul_le_mul h small (by positivity) (by positivity)).trans_eq (by ring)

/-- Factoring out the original score preserves every imposed analytic
order, including a zero of infinite order and an empty required set. -/
lemma AnalyticTest.amplify (cert : AnalyticTest rule p L F) (lp : 0 ≤ L) :
    AnalyticTest rule (fun x => Round.cubic (p x)) (3*L)
      (fun z => F z * ((3-F z^2)/2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    rw [cert.trace,Round.cubic]
    push_cast
    ring
  · intro a X h
    have t := cert.analytic X h
    let f := fun w => F (fun i => X i w)
    have an : AnalyticAt ℂ f a := t
    change AnalyticAt ℂ (fun w => f w * ((3-f w^2)/2)) a
    fun_prop
  · intro a k A X req h kill
    let f := fun w => F (fun i => X i w)
    have an : AnalyticAt ℂ f a := cert.analytic X h
    have aux : AnalyticAt ℂ (fun w => (3-f w^2)/2) a := by fun_prop
    change (k:ℕ∞) ≤ analyticOrderAt (fun w => f w * ((3-f w^2)/2)) a
    rw [analyticOrderAt_fun_mul an aux]
    exact (cert.zeros X req h kill).trans le_self_add
  obtain ⟨C,cn,cap⟩ := cert.bound
  refine ⟨C*(3+C^2),by positivity,?_⟩
  intro z M mp bound
  have e : exp (3*L*M) = exp (L*M)^3 := by
    rw [mul_assoc,show (3:ℝ)*(L*M) = (↑(3:ℕ):ℝ)*(L*M) by norm_num,Real.exp_nat_mul]
  rw [e]
  exact complex_cubic_bound cn (one_le_exp (mul_nonneg lp mp)) (cap z M mp bound)

lemma AnalyticTest.iterate (cert : AnalyticTest rule p L F) (lp : 0 ≤ L) (t : ℕ) :
    ∃ H, AnalyticTest rule (fun x => Round.iter t (p x)) (3^t*L) H := by
  induction t with
  | zero => simp only [Round.iter,pow_zero,one_mul]; exact ⟨F,cert⟩
  | succ t ih =>
    obtain ⟨H,ok⟩ := ih
    simp only [Round.iter,pow_succ',mul_assoc]
    exact ⟨_,ok.amplify (by positivity)⟩

lemma reach_peak {τ : ℝ} (pos : 0 < τ) : ∃ t : ℕ, ∀ y : ℝ, τ ≤ y → y ≤ 1 →
    3/8 ≤ Round.iter t y := by
  obtain ⟨t,small⟩ := exists_pow_lt_of_lt_one (show 0 < τ/2 by positivity)
    (by norm_num : (2/3:ℝ) < 1)
  refine ⟨t,fun y lo hi => ?_⟩
  have yp := pos.trans_le lo
  have u := (Round.bounded yp.le hi t).2
  have a := Round.convergence yp.le hi t
  have b := mul_le_of_le_one_right (mul_nonneg (by positivity : (0:ℝ) ≤ (2/3:ℝ)^t)
    (sub_nonneg.mpr hi)) u
  have c := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (2/3:ℝ)^t)
    (show 1-y ≤ 1 by linarith)
  have e := a.trans (b.trans c)
  apply le_of_mul_le_mul_left _ yp
  nlinarith only [e,small,lo,yp]

end PartialComposition.Suffix

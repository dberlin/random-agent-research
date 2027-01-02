module

public import ExteriorConeGuideModel

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Horner
open Finset

variable {a x : ℝ}

/-- Extend a polynomial `f` to `t * f t + c`, tracking the value and slope
at `a` and the second divided difference at `x` without dividing by `x-a`. -/
def step (a x c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a*p.1+c, a*p.2.1+p.1, x*p.2.2+p.2.1)

/-- Reverse Horner evaluation of the coefficients of degrees below `d`. -/
def eval (a x : ℝ) (c : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | d+1 => step a x (c 0) (eval a x (fun i => c (i+1)) d)

lemma step_eq (hne : x ≠ a) (c : ℝ) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f a) :
    step a x c (f a, deriv f a, diffAt a (diffAt a f) x) =
      let g := fun t => t*f t+c
      (g a, deriv g a, diffAt a (diffAt a g) x) := by
  let g := fun t => t*f t+c
  have hg : deriv g a = a*deriv f a+f a := by
    refine (((hasDerivAt_id' a).mul hf.hasDerivAt).add_const c).deriv.trans ?_
    ring
  have h₁ : diffAt a g x = x*diffAt a f x+f a := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [diffAt_mul,mul_add,mul_left_comm (x-a) x,diffAt_mul]
    unfold g
    ring
  refine Prod.ext rfl (Prod.ext hg.symm ?_)
  change x*diffAt a (diffAt a f) x+deriv f a = diffAt a (diffAt a g) x
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_add,mul_left_comm (x-a) x,diffAt_mul,diffAt_mul,h₁,
    show diffAt a f a = deriv f a by simp [diffAt],
    show diffAt a g a = deriv g a by simp [diffAt],hg]
  ring

lemma eval_eq (hne : x ≠ a) (c : ℕ → ℝ) (d : ℕ) :
    eval a x c d =
      let f := fun t : ℝ => ∑ i ∈ range d, c i*t^i
      (f a, deriv f a, diffAt a (diffAt a f) x) := by
  induction d generalizing c with
  | zero => simp [eval,diffAt,hne]
  | succ d ih =>
    have he : (fun t : ℝ => ∑ i ∈ range (d+1), c i*t^i) =
        fun t => t*(∑ i ∈ range d, c (i+1)*t^i)+c 0 := by
      funext t
      rw [sum_range_succ',pow_zero,mul_one,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    rw [eval,ih,he]
    exact step_eq hne (c 0) (f := fun t => ∑ i ∈ range d, c (i+1)*t^i) (by fun_prop)

lemma series_eq (hne : x ≠ a) (n m j : ℕ) :
    eval a x (C14.coef n m j) 362 =
      let f := C14.series n m j 362
      (f a, deriv f a, diffAt a (diffAt a f) x) :=
  eval_eq hne (C14.coef n m j) 362

lemma Gseries_eq (hne : x ≠ a) (n : ℕ) :
    eval a x (fun i => (Gcoef (C14.invDim n) i : ℝ)) 362 =
      let f := Gseries n 362
      (f a, deriv f a, diffAt a (diffAt a f) x) :=
  eval_eq hne (fun i => (Gcoef (C14.invDim n) i : ℝ)) 362

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Horner

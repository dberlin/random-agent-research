module

public import AngularRootMiddle
public import AngularRootPolynomial

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Exterior.C16.Cone Finset

/-- A simultaneous enclosure at one point and its first two divided
values. The differentiability requirements apply only at the moving axis. -/
def Fit (r x : ℝ) (f g : ℝ → ℝ) (e : ℝ) : Prop :=
  DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r ∧ |f x-g x| ≤ e ∧
  |diffAt r f x-diffAt r g x| ≤ e ∧ |diffAt r (diffAt r f) x-diffAt r (diffAt r g) x| ≤ e

namespace Fit
variable {r x e d : ℝ} {f g u v : ℝ → ℝ}

theorem mono (h : Fit r x f g e) (he : e ≤ d) : Fit r x f g d :=
  ⟨h.1,h.2.1,h.2.2.1.trans he,h.2.2.2.1.trans he,h.2.2.2.2.trans he⟩

private lemma linear (hf : DifferentiableAt ℝ f r) (hu : DifferentiableAt ℝ u r)
    (a : ℝ) (x : ℝ) : diffAt r (fun y => f y + a*u y) x = diffAt r f x + a*diffAt r u x := by
  by_cases h : x = r
  · subst x
    simp only [diffAt,ite_true]
    exact (hf.hasDerivAt.add (hu.hasDerivAt.const_mul a)).deriv
  simp only [diffAt,ite_eq_right h]
  ring

private lemma twice (hf : DifferentiableAt ℝ f r) (hu : DifferentiableAt ℝ u r)
    (a : ℝ) (hne : x ≠ r) : diffAt r (diffAt r (fun y => f y + a*u y)) x =
      diffAt r (diffAt r f) x + a*diffAt r (diffAt r u) x := by
  have quot (w : ℝ → ℝ) : diffAt r w x = (w x-w r)/(x-r) := by
    rw [diffAt,ite_eq_right hne]
  rw [quot,linear hf hu,linear hf hu,quot (diffAt r f),quot (diffAt r u)]
  ring

private lemma triangle {a p q b c : ℝ} (h : |p-q| ≤ e) (h' : |b-c| ≤ d) :
    |p+a*b-(q+a*c)| ≤ e + |a| *d := by
  rw [show p+a*b-(q+a*c) = p-q+a*(b-c) by ring]
  exact (abs_add_le _ _).trans (add_le_add h (by rw [abs_mul]; gcongr))

theorem add_scale (h : Fit r x f g e) (h' : Fit r x u v d) (hne : x ≠ r) (a : ℝ) :
    Fit r x (fun y => f y + a*u y) (fun y => g y + a*v y) (e + |a| *d) := by
  refine ⟨h.1.add (h'.1.const_mul a),h.2.1.add (h'.2.1.const_mul a),triangle h.2.2.1 h'.2.2.1,?_,?_⟩
  · rw [linear h.1 h'.1,linear h.2.1 h'.2.1]
    exact triangle h.2.2.2.1 h'.2.2.2.1
  rw [twice h.1 h'.1 a hne,twice h.2.1 h'.2.1 a hne]
  exact triangle h.2.2.2.2 h'.2.2.2.2

lemma zero (r x : ℝ) : Fit r x (fun _ => 0) (fun _ => 0) 0 := by
  simp [Fit,differentiableAt_const]

theorem scale (h : Fit r x f g e) (hne : x ≠ r) (a : ℝ) :
    Fit r x (fun y => a*f y) (fun y => a*g y) (|a| *e) := by
  simpa only [zero_add] using (zero r x).add_scale h hne a

theorem sub (h : Fit r x f g e) (h' : Fit r x u v d) (hne : x ≠ r) :
    Fit r x (fun y => f y-u y) (fun y => g y-v y) (e+d) := by
  simpa only [neg_one_mul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] using h.add_scale h' hne (-1)

theorem sum {ι : Type*} {u v : ι → ℝ → ℝ} {a : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Fit r x (u i) (v i) (a i)) (hne : x ≠ r) :
    Fit r x (fun y => ∑ i ∈ s, u i y) (fun y => ∑ i ∈ s, v i y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero r x
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    simpa only [one_mul,abs_one] using h₁.add_scale h₂ hne 1

private lemma shift_first (hf : DifferentiableAt ℝ f r) (x : ℝ) :
    diffAt r (fun y => (y-r)*f y) x = f x := by
  by_cases h : x = r
  · subst x
    rw [diffAt,ite_eq_left rfl]
    refine (((hasDerivAt_id' r).sub_const r).mul hf.hasDerivAt).deriv.trans ?_
    ring
  simp only [diffAt,ite_eq_right h,sub_self,zero_mul,sub_zero]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)

/-- In the shifted coordinate the linear factor cancels before bounding
any error. This does not introduce an inverse distance near coincidence. -/
theorem shift (h : Fit r x f g e) (hx : |x-r| ≤ 7) :
    Fit r x (fun y => (y-r)*f y) (fun y => (y-r)*g y) (7*e) := by
  have he := le_mul_of_one_le_left ((abs_nonneg _).trans h.2.2.1) (by norm_num : (1:ℝ) ≤ 7)
  have hd := ((hasDerivAt_id' r).sub_const r).differentiableAt
  refine ⟨hd.mul h.1,hd.mul h.2.1,?_,?_,?_⟩
  · rw [← mul_sub,abs_mul]
    exact mul_le_mul hx h.2.2.1 (abs_nonneg _) (by norm_num)
  · rw [shift_first h.1,shift_first h.2.1]; exact h.2.2.1.trans he
  rw [funext (shift_first h.1),funext (shift_first h.2.1)]
  exact h.2.2.2.1.trans he

end Fit
end SphericalCovering.AngularLoss.AngularRoot.Cell

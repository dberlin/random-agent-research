module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section

/-- Map the entire unit interval `[-1,1]` onto `[a,1]`. The preimage of
    zero is then exactly `2*a/(1-a)` beyond the left endpoint. -/
theorem line_bound {k : ℕ} {h : Polynomial ℝ} (deg : h.natDegree ≤ k)
    {a r : ℝ} (ha : 0 ≤ a) (hm : a ≤ 1/2) (hr : 1 < r)
    (reach : 2*a ≤ (1-a)*((r-1)^2/(2*r)))
    (unit : ∀ p : ℝ, a ≤ p → p ≤ 1 → |h.eval p| ≤ 1) : |h.eval 0| ≤ r^k := by
  let s := (1-a)/2
  let b := (1+a)/2
  let u := fun t : ℝ => s*t+b
  let V : Scalar := fun _ w => (s:ℂ)*w ()+(b:ℂ)
  have linear : Simple 1 V := by
    unfold Simple
    exact (Form.slot () (Form.scalar (Deg.const s))).add
      ((Form.scalar (Deg.const b)).mono (Nat.zero_le 1) le_rfl)
  have monomial (c : ℝ) (i : ℕ) : Simple i (fun z w => (c:ℂ)*V z w^i) := by
    induction i with
    | zero =>
      simp only [pow_zero,mul_one]
      exact Form.scalar (Deg.const c)
    | succ i ih =>
      simp only [pow_succ,← mul_assoc]
      exact Form.mul ih linear
  let F : Scalar := fun z w => ∑ i ∈ range (h.natDegree+1), (h.coeff i:ℂ)*V z w^i
  have form : Simple k F := by
    unfold Simple
    apply Form.sum
    intro i hi
    exact Form.mono (monomial (h.coeff i) i) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans deg) le_rfl
  have eval (w : Unit → ℝ) : F () (fun i => w i) = ((h.eval (u (w ())):ℝ):ℂ) := by
    simp only [F,V,u,Polynomial.eval_eq_sum_range,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_add]
  have pos : 0 < 1-a := by linarith
  let z := -1-2*a/(1-a)
  have bound := Ellipse.growth form () (by
    intro w hw
    rw [eval,Complex.norm_real,Real.norm_eq_abs]
    have hw' := abs_le.mp (hw ())
    apply unit <;> unfold u s b <;> nlinarith) r hr (fun _ => (z:ℂ)) (fun _ => -1)
    (by simp) (by
      intro i
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show z - -1 = -(2*a/(1-a)) by unfold z; ring,abs_neg,abs_of_nonneg (by positivity),
        div_le_iff₀ pos,mul_comm _ (1-a)]
      exact reach)
  have root : u z = 0 := by unfold u s b z; field_simp; ring
  rw [eval (fun _ => z),root,Complex.norm_real,Real.norm_eq_abs] at bound
  exact bound

#check line_bound
#print axioms line_bound
end
end PartialComposition.Secret.Linear.Slot

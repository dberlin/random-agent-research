module

public import ExteriorConeMiddle
public import BernsteinCone

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open BernsteinCone

/-- The two closed quadratic constraints of the middle test. -/
def Feasible (s : Strip) (A W V J : ℝ) : Prop :=
  0 ≤ A ∧ 0 ≤ W ∧ V^2 ≤ s.b.av*A*W ∧ J^2 ≤ s.b.aj*A*W

/-- Reserve the uniform approximation error before mixing the controls. -/
def Robust (s : Strip) (ε A W V J : ℝ) : Prop :=
  Feasible s (A-ε) (W-ε) (|V|+ε) (|J|+ε)

variable {s : Strip} {ε : ℝ} {ι : Type*} [Fintype ι]

private lemma coefficients (s : Strip) : 0 ≤ s.b.av ∧ 0 ≤ s.b.aj := by
  cases s <;> norm_num [Strip.b]

lemma Feasible.widen {A W V J a w v j : ℝ} (h : Feasible s A W V J)
    (ha : A ≤ a) (hw : W ≤ w) (hv : |v| ≤ V) (hj : |j| ≤ J) : Feasible s a w v j := by
  have prod := mul_le_mul ha hw h.2.1 (h.1.trans ha)
  have bound {c x X : ℝ} (hc : 0 ≤ c) (hx : |x| ≤ X) (hX : X^2 ≤ c*A*W) :
      x^2 ≤ c*a*w := by
    rw [mul_assoc] at hX ⊢
    exact (sq_le_sq.mpr (hx.trans (le_abs_self _))).trans
      (hX.trans (mul_le_mul_of_nonneg_left prod hc))
  exact ⟨h.1.trans ha,h.2.1.trans hw,bound (coefficients s).1 hv h.2.2.1,
    bound (coefficients s).2 hj h.2.2.2⟩

/-- Weighted Cauchy--Schwarz, including controls on the boundary where
one or both positive fields vanish. -/
lemma Feasible.mean (w : Weights ι) {A W V J : ι → ℝ}
    (h : ∀ i, Feasible s (A i) (W i) (V i) (J i)) :
    Feasible s (w.mean A) (w.mean W) (w.mean V) (w.mean J) := by
  have bound {c : ℝ} {X : ι → ℝ} (hc : 0 ≤ c) (hx : ∀ i, X i^2 ≤ c*A i*W i) :
      w.mean X^2 ≤ c*w.mean A*w.mean W := by
    rw [← w.mean_mul c A]
    unfold Weights.mean
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (w.nonneg i) (mul_nonneg hc (h i).1))
      (fun i _ => mul_nonneg (w.nonneg i) (h i).2.1) ?_
    intro i _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (hx i) (sq_nonneg (w.val i))).trans_eq (by ring)
  exact ⟨(w.mean_const 0).symm.le.trans (w.mean_mono fun i => (h i).1),
    (w.mean_const 0).symm.le.trans (w.mean_mono fun i => (h i).2.1),
    bound (coefficients s).1 (fun i => (h i).2.2.1),
    bound (coefficients s).2 (fun i => (h i).2.2.2)⟩

/-- A single averaging step preserves the same error allowance. Iterating
along the four axes therefore charges the allowance only once. -/
theorem Robust.mean (w : Weights ι) (hε : 0 ≤ ε) {A W V J : ι → ℝ}
    (h : ∀ i, Robust s ε (A i) (W i) (V i) (J i)) :
    Robust s ε (w.mean A) (w.mean W) (w.mean V) (w.mean J) := by
  have hx (X : ι → ℝ) : |(|w.mean X|+ε)| ≤ w.mean (fun i => |X i|+ε) := by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hε),w.mean_add,w.mean_const]
    exact add_le_add_left (w.abs_mean_le X) _
  unfold Robust at h ⊢
  apply (Feasible.mean w h).widen _ _ (hx V) (hx J) <;> rw [w.mean_sub,w.mean_const]

/-- Pass from a robust polynomial model to the four actual middle fields. -/
theorem Robust.transfer {A W V J a w v j : ℝ} (h : Robust s ε A W V J)
    (ha : |a-A| ≤ ε) (hw : |w-W| ≤ ε) (hv : |v-V| ≤ ε) (hj : |j-J| ≤ ε) :
    Feasible s a w v j := by
  have up {x X : ℝ} (hx : |x-X| ≤ ε) : |x| ≤ |X|+ε := by
    linarith only [abs_sub_abs_le_abs_sub x X,hx]
  exact Feasible.widen h (by linarith only [(abs_le.mp ha).1])
    (by linarith only [(abs_le.mp hw).1]) (up hv) (up hj)

end SphericalCovering.AngularLoss.Exterior.C16.Cone

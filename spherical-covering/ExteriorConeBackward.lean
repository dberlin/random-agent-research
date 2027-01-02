module

public import ExteriorConeChebLift

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward
open Finset Hermite

/-- Ordinary Chebyshev coefficients: positive frequencies are not doubled. -/
def series (n : ℕ) (c : ℕ → ℝ) (z : ℝ) :=
  c 0 + ∑ k ∈ range n, c (k+1) * mode (k+1) z

/-- The last summand vanishes by the first terminal condition. -/
def reduced (n : ℕ) (b : ℕ → ℝ) (z : ℝ) :=
  b 1 + 2 * ∑ k ∈ range n, b (k+2) * mode (k+1) z

structure Rec (n : ℕ) (a : ℝ) (c b : ℕ → ℝ) : Prop where
  step (k : ℕ) : 1 ≤ k → k ≤ n →
    b k = c k + 2 * ((a-0.5)/2.75) * b (k+1) - b (k+2)
  end₁ : b (n+1) = 0
  end₂ : b (n+2) = 0

variable {n : ℕ} {a x : ℝ} {c b e : ℕ → ℝ}

private lemma telescope (hb : Rec n a c b) (x : ℝ) :
    series n c x = c 0 + b 1 * ((a-0.5)/2.75) - b 2 + (x-a) * reduced n b x / 2.75 := by
  let F := fun k : ℕ => b (k+2) * mode k x - b (k+1) * mode (k+1) x
  have h : ∑ k ∈ range n, (c (k+1) * mode (k+1) x -
      2 * ((x-a)/2.75) * (b (k+2) * mode (k+1) x)) = F n - F 0 := by
    rw [← sum_range_sub F n]
    refine sum_congr rfl fun k hk => ?_
    unfold F
    rw [hb.step (k+1) (by omega) (mem_range.mp hk)]
    simp only [mode_eq, cheb]
    ring
  rw [sum_sub_distrib, ← mul_sum, show F n = 0 by simp [F, hb.end₁, hb.end₂],
    show F 0 = b 2 - b 1 * ((x-0.5)/2.75) by simp [F, mode_eq, cheb]] at h
  unfold series reduced
  rw [sub_eq_iff_eq_add.mp h]
  ring

private lemma difference (hb : Rec n a c b) (x : ℝ) :
    series n c x - series n c a = (x-a) * (reduced n b x / 2.75) := by
  rw [telescope hb x, telescope hb a]
  ring

/-- The polynomial identity also determines the derivative at the axis. -/
theorem Rec.first (hb : Rec n a c b) (x : ℝ) :
    diffAt a (series n c) x = reduced n b x / 2.75 := by
  by_cases hne : x = a
  · subst x
    have hd : Differentiable ℝ (reduced n b) :=
      (Differentiable.fun_sum (u := range n) fun k _ =>
        (mode_differentiable (k+1)).const_mul (b (k+2))).const_mul 2 |>.const_add (b 1)
    have he : series n c = fun z => (z-a) * (reduced n b z / 2.75) + series n c a :=
      funext fun z => sub_eq_iff_eq_add.mp (difference hb z)
    rw [show diffAt a (series n c) a = deriv (series n c) a by simp [diffAt]]
    have h := (((hasDerivAt_id' a).sub_const a).mul
      ((hd a).hasDerivAt.div_const 2.75)).add_const (series n c a)
    rw [he]
    exact h.deriv.trans (by ring)
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) ((diffAt_mul a x _).trans (difference hb x))

theorem Rec.second (hb : Rec n a c b) (he : Rec n a (fun k => 2*b (k+1)) e) (hne : x ≠ a) :
    diffAt a (diffAt a (series n c)) x = reduced n e x / 2.75^2 := by
  have h : reduced n b x - reduced n b a = (x-a) * (reduced n e x / 2.75) := by
    rw [← difference he x]
    simp only [series, reduced, mul_assoc, ← mul_sum]
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [diffAt_mul, hb.first, hb.first, ← sub_div, h]
  ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward

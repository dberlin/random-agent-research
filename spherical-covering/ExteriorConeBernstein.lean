module

public import BernsteinCone
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open BernsteinCone Finset Set

private def expansion (D : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (D + 1), x ^ k * (1 - x) ^ (D - k) * D.choose k * f k

private theorem mean_eq_expansion (D : ℕ) (f : ℕ → ℝ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (bernstein D x hx.1 hx.2).mean (fun i => f i.val) = expansion D f x :=
  Fin.sum_univ_eq_sum_range (fun k => x ^ k * (1 - x) ^ (D - k) * D.choose k * f k) _

/-- Split the two product-rule terms before shifting the first sum. This avoids
any division by the parameter or its complement. -/
private theorem expansion_deriv (D : ℕ) (f : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (expansion D f)
      (expansion (D - 1) (fun k => (D:ℝ) * (f (k + 1) - f k)) u) u := by
  let a (k : ℕ) := u ^ (k - 1) * (1 - u) ^ (D - k) * ((D.choose k : ℝ) * k) * f k
  let b (k : ℕ) := u ^ k * (1 - u) ^ (D - k - 1) * ((D.choose k : ℝ) * (D - k : ℕ)) * f k
  have h : HasDerivAt (expansion D f) (∑ k ∈ range (D + 1), (a k - b k)) u := by
    unfold expansion
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hx := hasDerivAt_id' u
    refine ((((hx.fun_pow k).fun_mul ((hx.const_sub 1).fun_pow (D - k))).mul_const
      (D.choose k : ℝ)).mul_const (f k)).congr_deriv ?_
    dsimp [a, b]
    ring
  refine h.congr_deriv ?_
  rw [sum_sub_distrib, sum_range_succ' a, sum_range_succ b,
    show a 0 = 0 by simp [a], show b D = 0 by simp [b], add_zero, add_zero, ← sum_sub_distrib]
  cases D with
  | zero => simp [expansion]
  | succ n =>
    simp only [Nat.succ_sub_one, expansion]
    refine sum_congr rfl fun k _ => ?_
    have ha : ((n + 1).choose (k + 1) : ℝ) * (k + 1 : ℕ) =
        ((n + 1 : ℕ) : ℝ) * n.choose k := by exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    have hb : ((n + 1).choose k : ℝ) * (n + 1 - k : ℕ) =
        (n.choose k : ℝ) * (n + 1 : ℕ) := by exact_mod_cast (Nat.choose_mul_succ_eq n k).symm
    dsimp [a, b]
    rw [ha, hb, Nat.add_sub_add_right, show n + 1 - k - 1 = n - k by omega]
    ring

variable {D : ℕ} {f : ℕ → ℝ} {g : ℝ → ℝ} {u : ℝ}

/-- Agreement on the closed interval suffices even at the endpoints: the
one-sided derivative uniquely determines the derivative of `g` there. -/
theorem hasDerivAt_bernstein_mean (hg : Differentiable ℝ g)
    (he : ∀ x (hx : x ∈ Icc (0:ℝ) 1), g x = (bernstein D x hx.1 hx.2).mean (fun i => f i.val))
    (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt g ((bernstein (D - 1) u hu.1 hu.2).mean
      (fun i => (D:ℝ) * (f (i.val + 1) - f i.val))) u := by
  have he' : EqOn g (expansion D f) (Icc 0 1) :=
    fun x hx => (he x hx).trans (mean_eq_expansion D f x hx)
  have hd := (expansion_deriv D f u).hasDerivWithinAt.congr (s := Icc 0 1)
    (fun _ hx => he' hx) (he' hu)
  rw [mean_eq_expansion (D - 1) (fun k => (D:ℝ) * (f (k + 1) - f k)) u hu]
  apply (hg u).hasDerivAt.congr_deriv
  exact (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _ (hg u).hasDerivAt.hasDerivWithinAt hd

/-- Bounds on the scaled forward differences enclose the derivative throughout `[0,1]`. -/
theorem deriv_bernstein_bounds {lo hi : ℝ} (hD : 0 < D) (hg : Differentiable ℝ g)
    (he : ∀ x (hx : x ∈ Icc (0:ℝ) 1), g x = (bernstein D x hx.1 hx.2).mean (fun i => f i.val))
    (hc : ∀ k < D, (D:ℝ) * (f (k + 1) - f k) ∈ Icc lo hi) (hu : u ∈ Icc (0:ℝ) 1) :
    deriv g u ∈ Icc lo hi := by
  rw [(hasDerivAt_bernstein_mean hg he hu).deriv]
  let w := bernstein (D - 1) u hu.1 hu.2
  have h (i : Fin (D - 1 + 1)) := hc i.val (by omega)
  exact ⟨(w.mean_const lo).symm.trans_le (w.mean_mono fun i => (h i).1),
    (w.mean_mono fun i => (h i).2).trans_eq (w.mean_const hi)⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left

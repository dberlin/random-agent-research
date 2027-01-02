module

public import ExteriorConeChebElevation

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Tensor
open BernsteinCone Finset
open Set (Icc)

variable {dR dt dT dx r t u v : ℕ}

/-- Embed a smaller rectangular head in the target degree box, with zero
coefficients outside the head. Axis order is R, t, T, x throughout. -/
def pad (dR dt dT dx : ℕ) (C : Tensor r t u v) : Tensor dR dt dT dx := fun i j k l =>
  if h : i.val < r+1 ∧ j.val < t+1 ∧ k.val < u+1 ∧ l.val < v+1 then
    C ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2.1⟩ ⟨l,h.2.2.2⟩
  else 0

/-- Chebyshev series on the four local coordinates, each rescaled to `[-1,1]`. -/
def chebSum (p : Point) (C : Tensor dR dt dT dx) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, C i j k l * cheb (2*(p.R:ℝ)-1) i * cheb (2*(p.t:ℝ)-1) j *
    cheb (2*(p.T:ℝ)-1) k * cheb (2*(p.x:ℝ)-1) l

/-- Exact tensor product of the four one-dimensional changes of basis. -/
def elevate (C : Tensor dR dt dT dx) : Tensor dR dt dT dx := fun a b c e =>
  ∑ i, ∑ j, ∑ k, ∑ l, C i j k l * (chebControl dR i a:ℝ) * (chebControl dt j b:ℝ) *
    (chebControl dT k c:ℝ) * (chebControl dx l e:ℝ)

private lemma restrict_sum {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ)
    (hz : ∀ i, ¬ i.val < m → f i = 0) :
    ∑ i, f i = ∑ i : Fin m, f (Fin.castLE h i) := by
  rw [← sum_image (Fin.castLE_injective h).injOn]
  symm
  refine sum_subset (subset_univ _) fun i _ hi => hz i ?_
  exact fun hm => hi (mem_image.mpr ⟨⟨i,hm⟩,mem_univ _,rfl⟩)

theorem chebSum_pad (p : Point) (C : Tensor r t u v)
    (hr : r ≤ dR) (ht : t ≤ dt) (hu : u ≤ dT) (hv : v ≤ dx) :
    chebSum p (pad dR dt dT dx C) = chebSum p C := by
  unfold chebSum
  rw [restrict_sum (Nat.succ_le_succ hr)]
  · refine sum_congr rfl fun i _ => ?_
    rw [restrict_sum (Nat.succ_le_succ ht)]
    · refine sum_congr rfl fun j _ => ?_
      rw [restrict_sum (Nat.succ_le_succ hu)]
      · refine sum_congr rfl fun k _ => ?_
        rw [restrict_sum (Nat.succ_le_succ hv)]
        · refine sum_congr rfl fun l _ => ?_
          rw [pad,dite_eq_left ⟨i.isLt,j.isLt,k.isLt,l.isLt⟩]
          rfl
        · intro l hl; simp [pad,hl]
      · intro k hk; simp [pad,hk]
    · intro j hj; simp [pad,hj]
  · intro i hi; simp [pad,hi]

private lemma mean_sum {ι κ : Type} [Fintype ι] [Fintype κ] (w : Weights ι) (f : ι → κ → ℝ) :
    w.mean (fun i => ∑ j, f i j) = ∑ j, w.mean (fun i => f i j) := by
  simp only [Weights.mean,mul_sum]
  rw [sum_comm]

private lemma mean_mul_right {ι : Type} [Fintype ι] (w : Weights ι) (f : ι → ℝ) (b : ℝ) :
    w.mean (fun i => f i * b) = w.mean f * b := by
  simp only [Weights.mean,sum_mul,mul_assoc]

private lemma mean_mode {d : ℕ} (x : Icc (0:ℝ) 1) (j : Fin (d+1)) :
    (bernstein d x x.2.1 x.2.2).mean (fun i => (chebControl d j i:ℝ)) = cheb (2*(x:ℝ)-1) j :=
  mean_chebControl (Nat.le_of_lt_succ j.isLt) x.2

theorem eval_elevate (p : Point) (C : Tensor dR dt dT dx) :
    eval p (elevate C) = chebSum p C := by
  unfold elevate
  simp only [eval,chebSum,mean_sum,Weights.mean_mul,mean_mul_right,mean_mode]

private lemma abs_mode (a : ℝ) (x : Icc (0:ℝ) 1) (j : ℕ) :
    |a * cheb (2*(x:ℝ)-1) j| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bound
    (abs_le.mpr ⟨by linarith [x.2.1],by linarith [x.2.2]⟩) j)

/-- The absolute coefficient mass bounds any discarded tensor on the whole box. -/
theorem abs_chebSum_le (p : Point) (C : Tensor dR dt dT dx) :
    |chebSum p C| ≤ ∑ i, ∑ j, ∑ k, ∑ l, |C i j k l| := by
  unfold chebSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  exact (abs_mode _ p.x l).trans ((abs_mode _ p.T k).trans
    ((abs_mode _ p.t j).trans (abs_mode _ p.R i)))

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Tensor

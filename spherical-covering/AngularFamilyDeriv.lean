module

public import AngularFamily
public import AngularBandsDiagonal

/-! The second angular residual in the common radial chart. Differentiate
in x with r fixed, then put x = r. Only the subsequent total derivative
moves the two arguments together. No regularity in K is required. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands.Family
open Exterior Exterior.Diagonal Finset Real Set Filter Topology
open AngularRoot.Cell.Expansion (speed)

variable (F : Family) {n : ℕ} {K r T x : ℝ} {R : Band}

/-- The x derivative is again one ordinary moment, two rows higher. -/
def momentX (n : ℕ) (x : ℝ) (m j : ℕ) :=
  -(1+(m:ℝ)/n)*moment n x (m+2) (j+1)

def Jx (n : ℕ) (K r x : ℝ) (q k : ℕ) :=
  ∑ j ∈ range (k+1), w n K k j * r^(k-j) * momentX n x (k+q) j

def Yx (n : ℕ) (K r x : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), w n K k j * r^(k-j) * momentX n x (k+1) (j+1)

lemma J_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (K r : ℝ) (q k : ℕ) :
    HasDerivAt (fun y => J n K r y q k) (Jx n K r x q k) x := by
  unfold J Jx momentX
  refine HasDerivAt.fun_sum fun j hj => ?_
  have := mem_range.mp hj
  exact (moment_deriv hn hx (by omega : j ≤ k+q)).const_mul _

lemma Y_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (K r : ℝ) (k : ℕ) :
    HasDerivAt (fun y => Y n K r y k) (Yx n K r x k) x := by
  unfold Y Yx momentX
  refine HasDerivAt.fun_sum fun j hj => ?_
  have := mem_range.mp hj
  exact (moment_deriv hn hx (by omega : j+1 ≤ k+1)).const_mul _

/-- The external factor `-x cₖ` contributes `-cₖ J₁,ₖ` in addition to the
moment derivatives. This term must not disappear at coincidence. -/
def rawUx (n : ℕ) (K r x : ℝ) :=
  F.L K * Gx n x + moment n x 2 1 + ∑ k ∈ range (F.degree+1),
    ((K-1)*F.h K k*Yx n K r x k - F.c K k*J n K r x 1 k +
      (r*(F.c K k-F.h K k)-x*F.c K k)*Jx n K r x 1 k)

private lemma rad_pos (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) :
    0 < 1-x^2/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  exact sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (SignedTangent.rad_pos hp hx)))

theorem rawU_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (K r : ℝ) :
    HasDerivAt (F.rawU n K r) (F.rawUx n K r x) x := by
  unfold rawU rawUx
  refine HasDerivAt.fun_add ?_ (HasDerivAt.fun_sum fun k _ => ?_)
  · exact (((C16.G_deriv (rad_pos hn hx)).const_mul (F.L K)).fun_sub
      (M_deriv hn hx)).congr_deriv (sub_neg_eq_add _ _)
  have h := ((hasDerivAt_id' x).mul_const (F.c K k)).const_sub (r*(F.c K k-F.h K k))
  refine (((Y_deriv hn hx K r k).const_mul ((K-1)*F.h K k)).fun_add
    (h.fun_mul (J_deriv hn hx K r 1 k))).congr_deriv ?_
  ring

/-- One binomial summand after setting x = r; the common factor w r^(k-j)
is kept separate so that the radial derivative also works at r = 0. -/
def uxTerm (n : ℕ) (K : ℝ) (k j : ℕ) (r : ℝ) :=
  (K-1)*F.h K k*momentX n r (k+1) (j+1) - r*F.h K k*momentX n r (k+1) j -
    F.c K k*moment n r (k+1) j

def axisUx (n : ℕ) (K r : ℝ) :=
  F.L K * Gx n r + moment n r 2 1 + ∑ k ∈ range (F.degree+1), ∑ j ∈ range (k+1),
    w n K k j * r^(k-j) * F.uxTerm n K k j r

theorem rawUx_axis (n : ℕ) (K r : ℝ) : F.rawUx n K r r = F.axisUx n K r := by
  unfold rawUx axisUx
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Yx,J,Jx,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold uxTerm
  ring

/-- Explicit normalized formula for the actual second residual. The
hypothesis only requires that the axis lie in the open spherical band. -/
theorem ux_eq_raw (hr : R.Covers n K) (hx : axis n K T ∈ SignedTangent.band n) :
    (F.data n K).ux n K T = F.axisUx n K (axis n K T) := by
  have hn : 3 < (n:ℝ) := by linarith only [hr.bounds.1]
  have hk : 0 < K := by linarith only [hr.bounds.2.1]
  have hd : HasDerivAt ((F.data n K).U n K T) ((F.data n K).ux n K T) (axis n K T) :=
    second_exact hn hk hx _ _ _ _
  rw [funext (F.U_eq_raw hr T)] at hd
  exact (hd.unique (F.rawU_deriv hn hx K _)).trans (F.rawUx_axis ..)

/-- The second moment derivative used when the common axis moves. -/
def momentXX (n : ℕ) (x : ℝ) (m j : ℕ) :=
  -(1+(m:ℝ)/n)*momentX n x (m+2) (j+1)

private lemma momentX_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    {m j : ℕ} (hj : j ≤ m) :
    HasDerivAt (fun y => momentX n y m j) (momentXX n x m j) x :=
  (moment_deriv hn hx (by omega : j+1 ≤ m+2)).const_mul _

def Gxx (n : ℕ) (x : ℝ) :=
  let p := -((n:ℝ)-1)/2
  let a := 1-x^2/(n:ℝ)
  p * ((p-1) * a^(p-1-1) * (-(2*x)/n)^2 + a^(p-1)*(-2/n))

private lemma guide_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) :
    HasDerivAt (Gx n) (Gxx n x) x := by
  have h : HasDerivAt (fun y : ℝ => 1-y^2/(n:ℝ)) (-(2*x)/n) x := by
    refine ((((hasDerivAt_id' x).pow 2).div_const (n:ℝ)).const_sub 1).congr_deriv ?_
    norm_num
    ring
  have hp := (h.rpow_const (p := -((n:ℝ)-1)/2-1) (.inl (rad_pos hn hx).ne')).const_mul
    (-((n:ℝ)-1)/2)
  refine (hp.fun_mul ((((hasDerivAt_id' x).const_mul 2).neg).div_const (n:ℝ))).congr_deriv ?_
  simp only [Gxx,Pi.neg_apply]
  ring

def uxTermR (n : ℕ) (K : ℝ) (k j : ℕ) (r : ℝ) :=
  (K-1)*F.h K k*momentXX n r (k+1) (j+1) - r*F.h K k*momentXX n r (k+1) j -
    (F.h K k+F.c K k)*momentX n r (k+1) j

private lemma uxTerm_deriv (hn : 3 < (n:ℝ)) (hx : r ∈ SignedTangent.band n)
    (K : ℝ) {k j : ℕ} (hj : j ≤ k) :
    HasDerivAt (F.uxTerm n K k j) (F.uxTermR n K k j r) r := by
  have h₁ := (momentX_deriv hn hx (by omega : j+1 ≤ k+1)).const_mul ((K-1)*F.h K k)
  have h₂ := ((hasDerivAt_id' r).mul_const (F.h K k)).fun_mul
    (momentX_deriv hn hx (by omega : j ≤ k+1))
  have h₃ := (moment_deriv hn hx (by omega : j ≤ k+1)).const_mul (F.c K k)
  refine ((h₁.fun_sub h₂).fun_sub h₃).congr_deriv ?_
  unfold uxTermR momentX
  ring

/-- Total r derivative of the second residual. The power derivative uses
natural subtraction, never division by r, including the j = k column. -/
def axisUxR (n : ℕ) (K r : ℝ) :=
  F.L K * Gxx n r + momentX n r 2 1 + ∑ k ∈ range (F.degree+1), ∑ j ∈ range (k+1),
    w n K k j * (((k-j:ℕ):ℝ) * r^(k-j-1) * F.uxTerm n K k j r +
      r^(k-j) * F.uxTermR n K k j r)

theorem axisUx_deriv (hn : 3 < (n:ℝ)) (hx : r ∈ SignedTangent.band n) (K : ℝ) :
    HasDerivAt (F.axisUx n K) (F.axisUxR n K r) r := by
  unfold axisUx axisUxR
  refine HasDerivAt.fun_add (((guide_deriv hn hx).const_mul _).fun_add
    (moment_deriv hn hx (by decide : 1 ≤ 2))) (HasDerivAt.fun_sum fun k _ =>
      HasDerivAt.fun_sum fun j hj => ?_)
  have hd := F.uxTerm_deriv hn hx K (Nat.le_of_lt_succ (mem_range.mp hj))
  refine ((((hasDerivAt_id' r).pow (k-j)).const_mul (w n K k j)).fun_mul hd).congr_deriv ?_
  rw [Pi.pow_apply]
  ring

/-- The `T` derivative in `Data.Budgets.partialX` carries one factor b.
Neighborhood equality rather than equality on [0,1] handles both endpoints. -/
theorem ux_deriv (hr : R.Covers n K) (ht : T ∈ Icc (0:ℝ) 1) :
    HasDerivAt ((F.data n K).ux n K) (F.axisUxR n K (axis n K T) * speed n K) T := by
  have hx := (axis_bounds hr ht).2.2.2
  have hd : HasDerivAt (axis n K) (speed n K) T :=
    (hasDerivAt_id' T).const_mul ((n:ℝ)*regularA n K/√K)
  refine ((F.axisUx_deriv (by linarith only [hr.bounds.1]) hx K).comp T hd).congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (isOpen_Ioo.eventually_mem hx)] with t h
  exact F.ux_eq_raw hr h

/-- The true-field bounds from the initial radial chart, after multiplying
the node tests by 14 and adding the interpolation and replacement charge,
suffice for the second of the three angular residual tests. -/
theorem partialX (hr : Band.initial.Covers n K)
    (h : ∀ r ∈ Icc (0:ℝ) 2.33, |F.axisUx n K r| ≤ 14*8e-18+3e-18 ∧
      |F.axisUxR n K r| ≤ 14*1e-15+3e-18) :
    Slope.One ((F.data n K).ux n K) 1.2e-16 2.5e-13 := by
  refine ⟨?_,fun t ht => (F.ux_deriv hr ht).differentiableAt,?_⟩
  · intro t ht
    rw [F.ux_eq_raw hr (axis_bounds hr ht).2.2.2]
    exact (h _ (axis_initial hr ht)).1.trans (by norm_num)
  intro t ht
  have hb : speed n K ∈ Icc (0:ℝ) 2.33 := axis_initial hr (right_mem_Icc.mpr zero_le_one)
  rw [(F.ux_deriv hr ht).deriv,abs_mul,abs_of_nonneg hb.1]
  exact (mul_le_mul (h _ (axis_initial hr ht)).2 hb.2 hb.1 (by norm_num)).trans (by norm_num)

end SphericalCovering.AngularLoss.AngularBands.Family

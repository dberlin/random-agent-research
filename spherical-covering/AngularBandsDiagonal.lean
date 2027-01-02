module

public import AngularBandsMass
public import ExteriorDiagonal
import all ExteriorSlope
import all ExteriorDiagonal
import all ExteriorTransport

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands
open Exterior Exterior.Slope Exterior.Diagonal Real Set Filter Topology

variable {n : ℕ} {K : ℝ} {R : Band}
local notation "I" => Icc (0 : ℝ) 1

/-- Coefficients in powers of `S`, after undoing the strip's `V=bS` scaling.
`L` is the coefficient of `G₀`, not the multiplier of the chamber price. -/
structure Data where
  degree : ℕ
  H : ℕ → ℝ
  C : ℕ → ℝ
  B : ℕ → ℝ
  L : ℝ

namespace Data
variable (p : Data)

def c (n : ℕ) := p.L / (2 * angularM n 0)

def U (n : ℕ) (K T x : ℝ) := numerator n K p.L T 1 p.degree p.H p.C x

def V (n : ℕ) (K T x : ℝ) :=
  third n K T x p.degree p.C p.B + theta * rayV n K T x * expansion n K T x p.degree p.C 1 0

def u (n : ℕ) (K T : ℝ) := p.U n K T (axis n K T)
def ux (n : ℕ) (K T : ℝ) := second n K p.L T 1 p.degree p.H p.C
def v (n : ℕ) (K T : ℝ) := p.V n K T (axis n K T)

/-- The partial derivative is taken *before* restricting to `x = bT`. -/
theorem partial_deriv (hr : R.Covers n K) {T : ℝ} (hT : T ∈ I) :
    HasDerivAt (p.U n K T) (p.ux n K T) (axis n K T) :=
  second_exact (by linarith [hr.bounds.1]) (by linarith [hr.bounds.2.1])
    (axis_bounds hr hT).2.2.2 p.H p.C _ _

/-- A common allowance for the three sets of node tests including interpolation
errors. All derivatives here use `T`, so include the factor `b` per derivative. -/
structure Budgets (n : ℕ) (K : ℝ) : Prop where
  price : Two (p.u n K) 1.5e-17 8e-15 8.5e-12
  partialX : One (p.ux n K) 1.2e-16 2.5e-13
  balance : One (p.v n K) 3.2e-17 8e-14

def error (n : ℕ) (K T : ℝ) := p.u n K T / M n K T
def g (n : ℕ) (K T : ℝ) :=
  (p.ux n K T - Mx n K T * p.error n K T) / (√K * N n K T)
def j (n : ℕ) (K T : ℝ) := p.v n K T / M n K T

variable {p}

/-- Recover the three regular fields, including the small partial-price
correction `M' (F-1)`. The stronger value estimates also apply to the tails. -/
theorem Budgets.bounds (h : p.Budgets n K) (hr : R.Covers n K) :
    Two (p.error n K) 1e-16 6e-14 6e-11 ∧ One (p.g n K) 8e-16 2e-12 ∧
    One (p.j n K) 2e-16 6e-13 := by
  obtain ⟨hm,hnear,h₂,hn,hx⟩ := mass hr
  have hp (t : ℝ) (ht : t ∈ I) : ∀ᶠ z in 𝓝 t, M n K z ≠ 0 :=
    (hm.diff t ht).continuousAt.eventually_ne (hm.pos.trans_le (hm.val t ht)).ne'
  have he : Two (p.error n K) 1e-16 6e-14 6e-11 := by
    refine Slope.two (fun _ => rfl) hm (transport_two ?_ h.price) hnear h₂
      (by norm_num) (by norm_num) (by norm_num)
    intro t ht
    filter_upwards [hp t ht] with z hz
    exact mul_div_cancel₀ _ hz
  refine ⟨he,?_,?_⟩
  · have hs : 2 ≤ √K := le_sqrt_of_sq_le (by linarith [hr.bounds.2.1])
    have h₀ : Lower (fun T => √K * N n K T) 0.32 34 := by
      refine ⟨by norm_num,fun t ht => ?_,fun t ht => (hn.diff t ht).const_mul _,fun t ht => ?_⟩
      · exact le_trans (by norm_num : (0.32:ℝ) ≤ 2*0.16)
          (mul_le_mul hs (hn.val t ht) (by norm_num) (sqrt_nonneg _))
      rw [deriv_const_mul _ (hn.diff t ht),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
      exact (mul_le_mul (speed_bounds hr).2.2.1 (hn.slope t ht) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hprod : One (fun t => √K * N n K t * p.g n K t + Mx n K t * p.error n K t)
        1.2e-16 2.5e-13 := by
      refine transport_one ?_ h.partialX
      intro t ht
      filter_upwards [(h₀.diff t ht).continuousAt.eventually_ne (h₀.pos.trans_le (h₀.val t ht)).ne']
        with z hz
      simp only [g,mul_div_cancel₀ _ hz,sub_add_cancel]
    exact Slope.one (fun _ => rfl) h₀ (subtractProduct hprod hx he.toOne) (by norm_num) (by norm_num)
  refine Slope.one (fun _ => rfl) hm (transport_one ?_ h.balance) (by norm_num) (by norm_num)
  intro t ht
  filter_upwards [hp t ht] with z hz
  exact mul_div_cancel₀ _ hz

lemma lip {a b : ℝ} {f : ℝ → ℝ} (h : One f a b) (hb : b ≤ eps)
    (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : |f x-f y| ≤ eps*|x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    h.diff (fun t ht => (Real.norm_eq_abs _).le.trans ((h.slope t ht).trans hb)) hy hx

lemma continuous_clip {f : ℝ → ℝ} (h : ∀ t ∈ I, DifferentiableAt ℝ f t) :
    Continuous (fun t => f (Kernel.clip t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h _ (Kernel.clip_mem t)).continuousAt.comp Kernel.clip_continuous.continuousAt

lemma lower {f : ℝ → ℝ} (h : Two f 1e-16 6e-14 6e-11)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x + deriv f x * (y-x) - eps/2 * (y-x)^2 ≤ f y := by
  let F := fun t => f (Kernel.clip t) + eps/2 * t^2
  let a := fun t => deriv f t + eps*t
  have hf : Continuous F := (continuous_clip h.diff).add (by fun_prop)
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (a t) t := by
    have he : F =ᶠ[𝓝 t] fun u => f u + eps/2 * u^2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      simp only [F,Kernel.clip_eq (Ioo_subset_Icc_self hu)]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    refine ((h.diff t (Ioo_subset_Icc_self ht)).hasDerivAt.add
      (((hasDerivAt_id' t).pow 2).const_mul _)).congr_deriv ?_
    norm_num [a]
    ring
  have ha : MonotoneOn a I := by
    have dh (t : ℝ) (ht : t ∈ I) : HasDerivAt a (deriv (deriv f) t + eps*1) t :=
      (h.diff₂ t ht).hasDerivAt.add ((hasDerivAt_id' t).const_mul eps)
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dh t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(dh t (interior_subset ht)).deriv]
    unfold eps
    linarith only [(abs_le.mp (h.slope₂ t (interior_subset ht))).1]
  have hline := Fields.support_line hf hd ha hy hx
  simp only [F,a,Kernel.clip_eq hx,Kernel.clip_eq hy] at hline
  linarith only [hline]

variable (p)

def shift (n : ℕ) (K : ℝ) := regularExitAverage n K (fun t => p.j n K (Kernel.clip t))

/-- The shift is the regular expectation of `j₀`, not an input to the certificate. -/
def fields (hr : R.Covers n K) (h : p.Budgets n K) : DiagonalFields n K (p.shift n K) := by
  have he := (h.bounds hr).1
  have hg := (h.bounds hr).2.1
  have hj := (h.bounds hr).2.2
  have hm := (continuous_clip hj.diff).measurable
  refine {
    f := fun t => p.error n K (Kernel.clip t) + eps
    f' := fun t => deriv (p.error n K) (Kernel.clip t)
    g := fun t => p.g n K (Kernel.clip t)
    j := fun t => p.j n K (Kernel.clip t) - p.shift n K
    mf := ((continuous_clip he.diff).add continuous_const).measurable
    mf' := (continuous_clip he.diff₂).measurable
    mg := (continuous_clip hg.diff).measurable
    mj := hm.sub measurable_const
    bf := ?_, bf' := ?_, bg := ?_, bj := ?_, lf := ?_, lg := ?_, lj := ?_, lower := ?_
    centered := regularExitAverage_center hr hm (fun t _ => (hj.val _ (Kernel.clip_mem t)).trans
      (by norm_num [eps]))
  }
  · intro t ht
    rw [Kernel.clip_eq ht]
    unfold eps
    constructor <;> linarith only [(abs_le.mp (he.val t ht)).1,(abs_le.mp (he.val t ht)).2]
  · intro t _
    exact (he.slope _ (Kernel.clip_mem t)).trans (by norm_num [eps])
  · intro t _
    exact (hg.val _ (Kernel.clip_mem t)).trans (by norm_num [eps])
  · intro t _
    rw [sub_add_cancel]
    exact (hj.val _ (Kernel.clip_mem t)).trans (by norm_num [eps])
  · intro x hx y hy
    rw [Kernel.clip_eq hx,Kernel.clip_eq hy,add_sub_add_right_eq_sub]
    exact lip he.toOne (by norm_num [eps]) x hx y hy
  · intro x hx y hy
    rw [Kernel.clip_eq hx,Kernel.clip_eq hy]
    exact lip hg (by norm_num [eps]) x hx y hy
  · intro x hx y hy
    rw [Kernel.clip_eq hx,Kernel.clip_eq hy,sub_sub_sub_cancel_right]
    exact lip hj (by norm_num [eps]) x hx y hy
  intro x hx y hy
  rw [Kernel.clip_eq hx,Kernel.clip_eq hy]
  linarith only [lower he hx hy]

end Data
end SphericalCovering.AngularLoss.AngularBands

module

public import PowerCurvature
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Weighted power loss on one damaged constraint. We use the dual form of
Cauchy so that no inverse of a zero cover weight is required. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset

variable {ι : Type*} {s h x y r : ℝ}

private def remainder (s r x y : ℝ) := r * (y ^ s - x ^ s + s * x ^ (s-1) * (x-y))

private theorem growth (hs : 1 < s) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ y ^ s - x ^ s + s * x ^ (s-1) * (x-y) := by
  rcases hxy.eq_or_lt with rfl | lt
  · simp
  have d := Real.hasDerivAt_rpow_const (x := x) (p := s) (Or.inr hs.le)
  have bound := (convexOn_rpow hs.le).le_slope_of_hasDerivAt
    (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans lt.le)) lt d
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr lt)] at bound
  linarith only [bound]

private theorem remainder_nonneg (hs : 1 < s) (hs' : s ≤ 2) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ remainder s r x y := by
  apply mul_nonneg hr.le
  rcases le_total x y with hxy | hyx
  · exact growth hs hx hxy
  · apply le_trans _ (decrease hs hs' hy hyx)
    have : 0 ≤ s-1 := by linarith
    positivity

/-- The pointwise quadratic inequality with a common dual parameter.
Increasing coordinates may have a negative contribution on the left. -/
private theorem dual_bound (hs : 1 < s) (hs' : s ≤ 2) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    let C := s*(s-1)/2
    2*C*t*(x-y) ≤ remainder s r x y + C*t^2*(x^(2-s)/r) := by
  let C := s*(s-1)/2
  let q := x^(2-s)/r
  have hp : 0 < s-1 := by linarith
  have hc : 0 ≤ C := by unfold C; positivity
  change 2*C*t*(x-y) ≤ remainder s r x y + C*t^2*q
  rcases le_or_gt x y with hxy | hyx
  · have hq : 0 ≤ q := by unfold q; positivity
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hxy)).trans
      (add_nonneg (remainder_nonneg hs hs' hr hx hy) (by positivity))
  have px := hy.trans_lt hyx
  have hq : 0 < q := by unfold q; positivity
  have low : C*(x-y)^2 ≤ remainder s r x y * q := by
    have bound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (decrease hs hs' hy hyx.le) hr.le) hq.le
    refine le_trans (le_of_eq ?_) bound
    have inv : x^(s-2)*x^(2-s) = 1 := by
      rw [← Real.rpow_add px,show s-2+(2-s) = 0 by ring,Real.rpow_zero]
    calc C*(x-y)^2 = C*(x-y)^2*(x^(s-2)*x^(2-s)) := by rw [inv,mul_one]
         _ = _ := by unfold q C; field_simp
  apply le_of_mul_le_mul_right _ hq
  linarith only [low,mul_nonneg hc (sq_nonneg (x-y-t*q))]

private theorem factor (hr : 0 < r) (hs : 1 < s) (hx : 0 ≤ x) :
    let u := r^(-1/(s-1))
    u * (x/u)^(2-s) = x^(2-s)/r := by
  let u := r^(-1/(s-1))
  have hu : 0 < u := Real.rpow_pos_of_pos hr _
  have id : u^(2-s) = u*r := by
    have hr' : u^(1-s) = r := by
      unfold u
      rw [← Real.rpow_mul hr.le,show (-1/(s-1))*(1-s) = 1 by
        have : s-1 ≠ 0 := by linarith
        field_simp; ring,Real.rpow_one]
    rw [show 2-s = 1+(1-s) by ring,Real.rpow_add hu,hr',Real.rpow_one]
  change u * (x/u)^(2-s) = _
  rw [Real.div_rpow hx hu.le,id]
  field_simp

private theorem small_power (a : Finset ι) (u x : ι → ℝ) (hu : ∀ i ∈ a, 0 ≤ u i)
    (total : ∑ i ∈ a, u i = 1) (hx : ∀ i ∈ a, 0 ≤ x i) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ i ∈ a, u i * (x i)^p) ≤ (∑ i ∈ a, u i * x i)^p := by
  rcases hp.eq_or_lt with rfl | pos
  · simp [total]
  have pow (z : ℝ) (hz : 0 ≤ z) : (z^p)^(1/p) = z := by
    rw [← Real.rpow_mul hz,mul_one_div_cancel pos.ne',Real.rpow_one]
  have j := Real.rpow_arith_mean_le_arith_mean_rpow a u (fun i => (x i)^p) hu total
    (fun i hi => Real.rpow_nonneg (hx i hi) _) ((one_le_div pos).mpr hp')
  have eq : ∑ i ∈ a, u i * ((x i)^p)^(1/p) = ∑ i ∈ a, u i*x i :=
    sum_congr rfl fun i hi => congrArg (u i * ·) (pow _ (hx i hi))
  rw [eq] at j
  have nn := sum_nonneg fun i hi => mul_nonneg (hu i hi) (Real.rpow_nonneg (hx i hi) p)
  have bound := Real.rpow_le_rpow (Real.rpow_nonneg nn _) j pos.le
  rw [← Real.rpow_mul nn,div_mul_cancel₀ _ pos.ne',Real.rpow_one] at bound
  exact bound

/-- Weighted Hölder, including exponent zero on the w terms when s=2.
The rescaling uses only the positive axis multipliers. -/
theorem loss_holder (a : Finset ι) (ρ w : ι → ℝ) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ i ∈ a, 0 < ρ i) (hw : ∀ i ∈ a, 0 ≤ w i) :
    (∑ i ∈ a, (w i)^(2-s)/ρ i) ≤
      (∑ i ∈ a, w i)^(2-s) * (∑ i ∈ a, (ρ i)^(-1/(s-1)))^(s-1) := by
  let u := fun i => (ρ i)^(-1/(s-1))
  let B := ∑ i ∈ a, u i
  let S := ∑ i ∈ a, w i
  have hu (i : ι) (hi : i ∈ a) : 0 < u i := Real.rpow_pos_of_pos (hr i hi) _
  have sp : 0 < s-1 := by linarith
  rcases a.eq_empty_or_nonempty with rfl | ne
  · simp [Real.zero_rpow sp.ne']
  have hB : 0 < B := sum_pos hu ne
  have hS : 0 ≤ S := sum_nonneg hw
  have weights : ∑ i ∈ a, u i/B = 1 := by rw [← Finset.sum_div]; exact div_self hB.ne'
  have mean : ∑ i ∈ a, (u i/B) * (w i/u i) = S/B := by
    unfold S
    rw [Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have := hu i hi
    field_simp
  have lhs : ∑ i ∈ a, (u i/B) * (w i/u i)^(2-s) = (∑ i ∈ a, (w i)^(2-s)/ρ i)/B := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [div_mul_eq_mul_div]
    exact congrArg (· / B) (factor (hr i hi) hs (hw i hi))
  have j := small_power a (fun i => u i/B) (fun i => w i/u i)
    (fun i hi => div_nonneg (hu i hi).le hB.le) weights
    (fun i hi => div_nonneg (hw i hi) (hu i hi).le) (by linarith : 0 ≤ 2-s) (by linarith)
  rw [mean,lhs] at j
  apply ((div_le_iff₀ hB).mp j).trans_eq
  change (S/B)^(2-s)*B = S^(2-s)*B^(s-1)
  have cancel : B^(2-s)*B^(s-1) = B := by
    rw [← Real.rpow_add hB,show 2-s+(s-1) = 1 by ring,Real.rpow_one]
  rw [Real.div_rpow hS hB.le,div_mul_eq_mul_div,div_eq_iff (Real.rpow_pos_of_pos hB _).ne',
    mul_assoc,mul_comm (B^(s-1)),cancel]

/-- The entire cost of one damaged constraint, with no assumptions about
optimality, tightness of the old edge, or coordinatewise monotonicity. -/
theorem loss_edge (a : Finset ι) (ρ w v : ι → ℝ) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ i ∈ a, 0 < ρ i) (hw : ∀ i ∈ a, 0 ≤ w i) (hv : ∀ i ∈ a, 0 ≤ v i)
    (cover : 1 ≤ ∑ i ∈ a, w i) (deficit : ∑ i ∈ a, v i ≤ 1-h) (hh : 0 ≤ h) :
    let B := ∑ i ∈ a, (ρ i)^(-1/(s-1))
    let D := s * ∑ i ∈ a, ρ i * (w i)^(s-1) * (w i-v i)
    let Δ := ∑ i ∈ a, ρ i * ((w i)^s-(v i)^s)
    s*(s-1)*h^2/(2*B^(s-1)) ≤ D-Δ := by
  let S := ∑ i ∈ a, w i
  let B := ∑ i ∈ a, (ρ i)^(-1/(s-1))
  let P := B^(s-1)
  let C := s*(s-1)/2
  let t := h/P
  have ne : a.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty,sum_empty] at cover
    norm_num at cover
  have hB : 0 < B := sum_pos (fun i hi => Real.rpow_pos_of_pos (hr i hi) _) ne
  have hP : 0 < P := Real.rpow_pos_of_pos hB _
  have ht : 0 ≤ t := div_nonneg hh hP.le
  have hc : 0 ≤ C := by
    unfold C
    have : 0 ≤ s-1 := by linarith
    positivity
  have gap : h*S ≤ ∑ i ∈ a, (w i-v i) := by
    rw [sum_sub_distrib]
    have h1 : h ≤ 1 := by linarith only [deficit,sum_nonneg hv]
    have g := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr cover)
    unfold S; linarith only [g,deficit]
  have q : (∑ i ∈ a, (w i)^(2-s)/ρ i) ≤ S*P := by
    refine (loss_holder a ρ w hs hs' hr hw).trans (mul_le_mul_of_nonneg_right ?_ hP.le)
    exact (Real.rpow_le_rpow_of_exponent_le cover (show 2-s ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)
  have ca : 2*C*t*(h*S) ≤ (∑ i ∈ a, remainder s (ρ i) (w i) (v i)) + C*t^2*(S*P) := by
    apply (mul_le_mul_of_nonneg_left gap (show 0 ≤ 2*C*t by positivity)).trans
    have point := sum_le_sum (s := a) fun i hi =>
      dual_bound hs hs' (hr i hi) (hw i hi) (hv i hi) ht
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at point
    exact point.trans (add_le_add_right (mul_le_mul_of_nonneg_left q (by positivity)) _)
  have sumC : C*h^2/P ≤ ∑ i ∈ a, remainder s (ρ i) (w i) (v i) := by
    calc
      C*h^2/P ≤ C*h^2/P*S := le_mul_of_one_le_right (by positivity) cover
      _ = 2*C*t*(h*S) - C*t^2*(S*P) := by unfold t; field_simp; ring
      _ ≤ _ := sub_le_iff_le_add.mpr ca
  dsimp only
  rw [show s*(s-1)*h^2/(2*B^(s-1)) = C*h^2/P by unfold C P; ring]
  refine sumC.trans_eq ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold remainder; ring

/-- An affected tuple uses one coordinate per axis. D and Δ here range
over *all* coordinates. Coordinates outside the tuple contribute a
nonnegative remainder, even where the new weights increase. -/
theorem loss_axes {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
    (ρ : ι → ℝ) (w v : ∀ i, X i → ℝ) (e : ∀ i, X i) (hs : 1 < s) (hs' : s ≤ 2)
    (hr : ∀ i, 0 < ρ i) (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, 0 ≤ v i j)
    (cover : 1 ≤ ∑ i, w i (e i)) (deficit : ∑ i, v i (e i) ≤ 1-h) (hh : 0 ≤ h) :
    let B := ∑ i, (ρ i)^(-1/(s-1))
    let D := s * ∑ i, ∑ j, ρ i * (w i j)^(s-1) * (w i j-v i j)
    let Δ := ∑ i, ∑ j, ρ i * ((w i j)^s-(v i j)^s)
    s*(s-1)*h^2/(2*B^(s-1)) ≤ D-Δ := by
  classical
  have edge := loss_edge univ ρ (fun i => w i (e i)) (fun i => v i (e i)) hs hs'
    (fun i _ => hr i) (fun i _ => hw i _) (fun i _ => hv i _) cover deficit hh
  refine edge.trans ?_
  rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,← sum_sub_distrib]
  refine single_le_sum (f := fun j => s*(ρ i*(w i j)^(s-1)*(w i j-v i j)) -
    ρ i*((w i j)^s-(v i j)^s)) (fun j _ => ?_) (mem_univ (e i))
  have p := remainder_nonneg hs hs' (hr i) (hw i j) (hv i j)
  unfold remainder at p
  linarith only [p]

#check loss_holder
#print axioms loss_holder
#check loss_edge
#print axioms loss_edge
#check loss_axes
#print axioms loss_axes
end SliceCore.TensorTransport.Power

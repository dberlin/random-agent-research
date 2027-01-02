module

public import ExteriorConePrice
public import ExteriorConeAux
public import ExteriorConeCurvature
import ExteriorDefect

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set Filter Topology ConeTransfer Slope Diagonal

variable {s : Strip} {n : ℕ} {K T x t : ℝ}

/-! The middle interval uses three tables with the same indices: the moments,
their first divided differences, and their second divided differences. Contract
the signed entries before bounding the result. -/
namespace Divide

def expand (n : ℕ) (K T : ℝ) (k : ℕ) (f : ℕ → ℝ) (a b : ℕ) (M : FieldCost.Moments) :=
  ∑ i ∈ Finset.range (k+1), f i * ∑ j ∈ Finset.range (i+1),
    ((i.choose j:ℝ)*T^(i-j)*(√K/n)^j) * M (i+a+b) (j+b)

lemma expand_moment (n : ℕ) (K T x : ℝ) (k : ℕ) (f : ℕ → ℝ) (a b : ℕ) :
    expand n K T k f a b (moment n x) = expansion n K T x k f a b := rfl

def hShift (hs : s.Covers n K) (t : ℝ) :=
  ((profile hs).complete hs).hShift n K (centerPrice s n K) (reference n K t)

def cShift (hs : s.Covers n K) (t : ℝ) :=
  ((profile hs).complete hs).cShift n K (centerPrice s n K) (reference n K t)

/-- `L G₀ - [(S-Y)H] - F M`, including the constant shift of H. -/
def basePrice (hs : s.Covers n K) (t T G : ℝ) (M : FieldCost.Moments) :=
  let E := expand n K T (degree s) (C16.H s n K)
  let r := (1-1/(n:ℝ))*√K
  L s n K * G - (T * E 1 0 M - r * E 0 1 M) -
    hShift hs t * (T * M 1 0 - r * M 1 1) - (actual hs t).F T * M 0 0

/-- `[Z C]` includes the C shift, but not the exit slope. -/
def column (hs : s.Covers n K) (t T : ℝ) (M : FieldCost.Moments) :=
  expand n K T (degree s) (C16.C s n K) 1 0 M + cShift hs t * M 1 0

def linearPrice (hs : s.Covers n K) (t T : ℝ) (M : FieldCost.Moments) :=
  column hs t T M + (actual hs t).g T * M 1 0

/-- `[Y C-B] - j₀ M`; the constant shift of C now sees the Y moment. -/
def baseAux (hs : s.Covers n K) (t T : ℝ) (M : FieldCost.Moments) :=
  √K * expand n K T (degree s) (C16.C s n K) 0 1 M -
    expand n K T (degree s) (C16.B s n K) 0 0 M +
    √K * cShift hs t * M 1 1 - (actual hs t).j T * M 0 0

end Divide
open Divide

theorem retainedC_moments (hs : s.Covers n K) (t T x : ℝ) :
    retainedC hs t T x = Divide.column hs t T (moment n x) := by
  rw [Divide.column,retained]; rfl

theorem priceLinear_moments (hs : s.Covers n K) (t T x : ℝ) :
    priceLinear hs t T x = linearPrice hs t T (moment n x) := by
  rw [priceLinear,retainedC_moments,linearPrice,retained]

theorem priceBase_moments (hs : s.Covers n K) (t T : ℝ) (hx : x ∈ SignedTangent.band n) :
    priceBase hs t T x = basePrice hs t T (angularG₀ n x) (moment n x) := by
  have he : angularM n x * (actual hs t).cost n K (centerPrice s n K) T x =
      priceNumerator n K (L s n K) T ((actual hs t).F T) ((actual hs t).g T)
        (degree s) (C16.H s n K) (C16.C s n K) (hShift hs t) (cShift hs t) x := price_exact hs t T hx
  have hv : √K*x-n*regularA n K*T = rayV n K T x := by
    unfold rayV
    rw [mul_sub,← mul_assoc (√K) _ T,mul_div_cancel₀ _ (sqrt_pos.mpr (zero_lt_one.trans hs.2.1)).ne']
  rw [priceBase,he,priceNumerator,Diagonal.numerator,hv,priceLinear_moments]
  simp only [basePrice,linearPrice,Divide.column,expand_moment,Diagonal.correction,retained,base]
  ring

theorem auxBase_moments (hs : s.Covers n K) (t T : ℝ) (hx : x ∈ SignedTangent.band n) :
    auxBase hs t T x = baseAux hs t T (moment n x) := by
  have he : angularM n x * (actual hs t).aux s n K T x =
      auxNumerator s n K T x (degree s) (C16.C s n K) (C16.B s n K) (cShift hs t) 0
        ((actual hs t).j T) := corrected_aux_exact hs hx
  rw [auxBase,he,auxNumerator,retainedC_moments,Divide.column,baseAux,Diagonal.third]
  simp only [expand_moment,zero_add]
  ring

/-- The two constant terms vanish and the remaining linear coefficient of
`basePrice` is exactly the axis value of the transverse term. -/
theorem moment_endpoints (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (t : ℝ) :
    let a := axis n K T
    let P := fun y => basePrice hs t T (angularG₀ n y) (moment n y)
    P a = 0 ∧ HasDerivAt P (√K * linearPrice hs t T (moment n a)) a ∧
      baseAux hs t T (moment n a) = 0 := by
  intro a P
  have ha := (axis_band hs hT).2
  have hv : rayV n K T a = 0 := by unfold rayV a axis; ring
  obtain ⟨hp,_,hj⟩ := diagonal hs hT t
  refine ⟨?_,?_,?_⟩
  · unfold P
    rw [← priceBase_moments hs t T ha,priceBase,hv,zero_mul,add_zero]
    exact mul_eq_zero_of_right _ hp
  · rw [← priceLinear_moments]
    apply (base_deriv hs hT t).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy
    exact (priceBase_moments hs t T hy).symm
  · rw [← auxBase_moments hs t T ha,auxBase,hv,mul_zero,zero_mul,sub_zero]
    exact mul_eq_zero_of_right _ hj

namespace Divide

def first (n : ℕ) (a x : ℝ) : FieldCost.Moments := fun m j => diffAt a (fun y => moment n y m j) x

def second (n : ℕ) (a x : ℝ) : FieldCost.Moments := fun m j =>
  diffAt a (diffAt a (fun y => moment n y m j)) x

/-- Track both signed differences by linear identities. Only the derivative
at the axis is needed, not differentiability on the entire segment. -/
private structure Pair (a x : ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop where
  value : f x - f a = (x-a)*u
  slope : HasDerivAt f (u - (x-a)*v) a

variable {a u v w z : ℝ} {f g : ℝ → ℝ}

private lemma pair_of_diff (x : ℝ) (hf : DifferentiableAt ℝ f a) :
    Pair a x f (diffAt a f x) (diffAt a (diffAt a f) x) := by
  refine ⟨(diffAt_mul a x f).symm,hf.hasDerivAt.congr_deriv ?_⟩
  rw [diffAt_mul,sub_sub_cancel]
  simp only [diffAt,↓reduceIte]

private lemma Pair.add (p : Pair a x f u v) (q : Pair a x g w z) :
    Pair a x (fun y => f y + g y) (u+w) (v+z) := by
  refine ⟨?_,(p.slope.add q.slope).congr_deriv (by ring)⟩
  rw [add_sub_add_comm,p.value,q.value,mul_add]

private lemma Pair.sub (p : Pair a x f u v) (q : Pair a x g w z) :
    Pair a x (fun y => f y - g y) (u-w) (v-z) := by
  refine ⟨?_,(p.slope.sub q.slope).congr_deriv (by ring)⟩
  rw [sub_sub_sub_comm,p.value,q.value,mul_sub]

private lemma Pair.scale (p : Pair a x f u v) (c : ℝ) :
    Pair a x (fun y => c * f y) (c*u) (c*v) := by
  refine ⟨?_,(p.slope.const_mul c).congr_deriv (by ring)⟩
  rw [← mul_sub,p.value,mul_left_comm]

private lemma pair_sum {I : Finset ℕ} {F : ℕ → ℝ → ℝ} {U V : ℕ → ℝ}
    (h : ∀ i ∈ I, Pair a x (F i) (U i) (V i)) :
    Pair a x (fun y => ∑ i ∈ I, F i y) (∑ i ∈ I, U i) (∑ i ∈ I, V i) := by
  constructor
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).value
  · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact HasDerivAt.fun_sum fun i hi => (h i hi).slope

private lemma Pair.on_band (p : Pair a x f u v) (ha : a ∈ SignedTangent.band n)
    (hx : x ∈ SignedTangent.band n) (he : ∀ y ∈ SignedTangent.band n, g y = f y) :
    Pair a x g u v := by
  refine ⟨by rw [he x hx,he a ha,p.value],p.slope.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy
  exact he y hy

private lemma Pair.eq (p : Pair a x f u v) (hne : x ≠ a) :
    diffAt a f x = u ∧ diffAt a (diffAt a f) x = v := by
  have hu := mul_left_cancel₀ (sub_ne_zero.mpr hne) ((diffAt_mul a x f).trans p.value)
  refine ⟨hu,mul_left_cancel₀ (sub_ne_zero.mpr hne) ?_⟩
  rw [diffAt_mul,hu,show diffAt a f a = u - (x-a)*v by simp [diffAt,p.slope.deriv],sub_sub_cancel]

private lemma pair_moment (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n) (x : ℝ)
    {m j : ℕ} (hj : j ≤ m) :
    Pair a x (fun y => moment n y m j) (first n a x m j) (second n a x m j) :=
  pair_of_diff x (moment_deriv hn ha hj).differentiableAt

private lemma pair_expand (hn : 3 < (n:ℝ)) (ha : a ∈ SignedTangent.band n) (x K T : ℝ)
    (k : ℕ) (h : ℕ → ℝ) (b c : ℕ) :
    Pair a x (fun y => expand n K T k h b c (moment n y))
      (expand n K T k h b c (first n a x)) (expand n K T k h b c (second n a x)) := by
  unfold expand
  apply pair_sum
  intro i _
  apply Pair.scale
  apply pair_sum
  intro j hj
  apply Pair.scale
  exact pair_moment hn ha x (by have := Finset.mem_range.mp hj; omega)

end Divide

/-- Signed middle-interval factors, with division performed on individual
moments before the finite H, C and B contractions. -/
theorem factors_moments (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band n) (hne : x ≠ axis n K T) (t : ℝ) :
    let a := axis n K T
    let D := Divide.first n a x
    let D₂ := Divide.second n a x
    priceFactor hs t T x = basePrice hs t T (diffAt a (diffAt a (angularG₀ n)) x) D₂ -
      √K * linearPrice hs t T D ∧
    auxFactor hs t T x = baseAux hs t T D + s.b.theta * √K * Divide.column hs t T (moment n x) := by
  intro a D D₂
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have ha : a ∈ SignedTangent.band n := (axis_band hs hT).2
  have E := pair_expand hn ha x K T (degree s)
  have m₀ := pair_moment hn ha x (show 0 ≤ 0 by decide)
  have m₁ := pair_moment hn ha x (show 0 ≤ 1 by decide)
  have mY := pair_moment hn ha x (show 1 ≤ 1 by decide)
  have G := pair_of_diff x (Seed.G_deriv hn ha).differentiableAt
  let r := (1-1/(n:ℝ))*√K
  have p := (((G.scale (L s n K)).sub (((E (C16.H s n K) 1 0).scale T).sub
    ((E (C16.H s n K) 0 1).scale r))).sub (((m₁.scale T).sub (mY.scale r)).scale
      (hShift hs t))).sub (m₀.scale ((actual hs t).F T))
  have l := ((E (C16.C s n K) 1 0).add (m₁.scale (cShift hs t))).add (m₁.scale ((actual hs t).g T))
  have b := ((((E (C16.C s n K) 0 1).scale (√K)).sub (E (C16.B s n K) 0 0)).add
    (mY.scale (√K * cShift hs t))).sub (m₀.scale ((actual hs t).j T))
  have hp := ((p.on_band ha hx (g := priceBase hs t T)
    (fun _ hy => priceBase_moments hs t T hy)).eq hne).2
  have hl := ((l.on_band ha hx (g := priceLinear hs t T)
    (fun y _ => priceLinear_moments hs t T y)).eq hne).1
  have hb := ((b.on_band ha hx (g := auxBase hs t T)
    (fun _ hy => auxBase_moments hs t T hy)).eq hne).1
  exact ⟨congrArg₂ (fun u v => u - √K * v) hp hl,
    congrArg₂ (fun u v => u + s.b.theta * √K * v) hb (retainedC_moments hs t T x)⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone

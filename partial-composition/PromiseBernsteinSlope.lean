module

public import PromiseBernsteinEllipse
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace PartialComposition.Endpoint.Bernstein
open Real Filter Suffix
open scoped Topology

private lemma vertical {F : ℂ → ℂ} {x : ℝ} {a : ℂ} (h : HasDerivAt F a (x:ℂ)) :
    HasDerivAt (fun y : ℝ => (F (x + y*Complex.I)).im) a.re 0 := by
  let T := fun z : ℂ => (x:ℂ)+z*Complex.I
  have dt : HasDerivAt T Complex.I ((0:ℝ):ℂ) := by
    simpa only [T,one_mul] using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const Complex.I).const_add (x:ℂ))
  have h0 : HasDerivAt F a (T ((0:ℝ):ℂ)) := by simpa [T] using h
  have d : HasDerivAt (fun z => -(F (T z) * Complex.I)) a ((0:ℝ):ℂ) := by
    have q := ((h0.comp _ dt).mul_const Complex.I).neg
    rw [mul_assoc a,Complex.I_mul_I,mul_neg_one,neg_neg] at q
    exact q
  simpa only [T,Complex.neg_re,Complex.mul_I_re,neg_neg] using d.real_of_complex

lemma Band.slope {L : ℝ} {F : ℂ → ℂ} (a : Band L F) (lp : 0 ≤ L) (x : ℝ) :
    (deriv F (x:ℂ)).re ≤ L := by
  have v := vertical (x:=x) (a.entire (x:ℂ)).hasDerivAt
  have s : HasDerivAt (fun y : ℝ => sinh (L*y)) L 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul L).sinh)
  apply le_of_tendsto_of_tendsto v.tendsto_slope_zero_right s.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with y hy
  have pos : 0 < y := hy
  have b := a.sinh_bound lp ((x:ℂ)+(y:ℂ)*Complex.I)
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_add,abs_of_pos pos] at b
  simp only [smul_eq_mul,zero_add,Complex.ofReal_zero,zero_mul,add_zero,(a.axis x).1,
    sub_zero,mul_zero,sinh_zero]
  exact mul_le_mul_of_nonneg_left b (inv_nonneg.mpr pos.le)

/-- A one-sided Bernstein chord bound suffices for the two endpoint
fibres; subtracting a merely pointwise bounded analytic prefactor would
not give this sharp constant. -/
theorem chord {d : ℕ} {f : ℝ → ℝ} (p : Trig d f) (unit : ∀ x, |f x| ≤ 1)
    {T : ℝ} (tp : 0 < T) : f T - f 0 ≤ d*T := by
  obtain ⟨F,C,e⟩ := extend_phase p
  have a : Band d F := by
    refine ⟨e.entire,fun x => ?_,C,e.nonneg,e.bound⟩
    rw [e.trace,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,unit x⟩
  let g := fun y : ℝ => (F y).re
  let g' := fun y : ℝ => (deriv F (y:ℂ)).re
  have df (x : ℝ) : HasDerivAt g (g' x) x := (e.entire (x:ℂ)).hasDerivAt.real_of_complex
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨x,_,eq⟩ := exists_hasDerivAt_eq_slope g g' tp cont.continuousOn (fun x _ => df x)
  have cap : g' x ≤ d := a.slope (by positivity) x
  rw [eq,sub_zero,div_le_iff₀ tp] at cap
  simpa only [g,e.trace,Complex.ofReal_re] using cap

end PartialComposition.Endpoint.Bernstein

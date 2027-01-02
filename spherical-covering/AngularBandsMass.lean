module

public import ExteriorAxis
import all ExteriorAxis

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands
open Exterior Exterior.Slope Exterior.Axis Real Set Filter Topology
open SignedTangent hiding speed

variable {n : ℕ} {K x m : ℝ} {R : Band}
local notation "I" => Icc (0 : ℝ) 1

lemma speed_bounds (hr : R.Covers n K) :
    0 ≤ speed n K ∧ speed n K ≤ √K ∧ √K ≤ 5.5 ∧ 4*K ≤ n := by
  obtain ⟨hn,hk,hk',hd,_,_,he⟩ := hr.bounds
  have hp : 0 < K := by linarith
  have ha : 0 < regularA n K := div_pos (by linarith) (by linarith)
  have hl : 4/5 * ((n:ℝ)-1) ≤ n-K := (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp hd
  refine ⟨by unfold speed; positivity,?_,sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩,by linarith⟩
  rw [speed,div_le_iff₀ (sqrt_pos.mpr hp),mul_self_sqrt hp.le]
  linarith

lemma axis_bounds (hr : R.Covers n K) {T : ℝ} (hT : T ∈ I) :
    0 ≤ axis n K T ∧ axis n K T ≤ 5.5 ∧ 0.75*n ≤ rad n (axis n K T) ∧
      axis n K T ∈ band n := by
  obtain ⟨hs,hb,hu,hk⟩ := speed_bounds hr
  have hp : 0 < (n:ℝ) := by linarith [hr.bounds.1]
  have hv : 0 ≤ axis n K T := mul_nonneg hs hT.1
  have hm : axis n K T ≤ √K := (mul_le_of_le_one_right hs hT.2).trans hb
  have hq := (pow_le_pow_left₀ hv hm 2).trans_eq (sq_sqrt (by linarith [hr.bounds.2.1] : 0 ≤ K))
  refine ⟨hv,hm.trans hu,by unfold rad; linarith, (neg_neg_of_pos (sqrt_pos.mpr hp)).trans_le hv,?_⟩
  exact hm.trans_lt (sqrt_lt_sqrt (by linarith [hr.bounds.2.1]) (by linarith))

/-- Beyond the exterior axis cut, the rational Mills bound and `x R ≤ 1`
control both the mass and its second derivative. -/
private lemma kernel (hn : 46 ≤ (n:ℝ)) (hm : (n:ℝ)-1 ≤ m) (hu : m ≤ n)
    (hz : 0 ≤ x) (hmax : x ≤ 5.5) (hr : 0.75*n ≤ rad n x) (hx : x ∈ band n) :
    0.16 ≤ SignedTangent.R n m x/(m/n) ∧ |rate n m x| ≤ 1.1 ∧ |bend n m x| ≤ 2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm' : 2 < m := by linarith
  have hm₀ : 0 < m := by linarith
  by_cases hs : x ≤ 2.11
  · obtain ⟨hl,hv,h₁,h₂⟩ := Exterior.Axis.bounds (by linarith) hm hu hx hz hs
    refine ⟨?_,h₁,h₂⟩
    by_contra! h
    have hsq := pow_le_pow_left₀ hv.le h.le 2
    linarith only [hl,hsq,mul_le_mul hs h.le hv.le (by norm_num)]
  have hx' : 2 ≤ x := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos.mpr hp),sqrt_pos.mpr hp⟩
  have hd := div_pos hm₀ hp
  have hl := R_lower hp hm' hx
  have hj := J_pos hp hm' hx
  have he : x*SignedTangent.R n m x ≤ 1 := by
    rw [SignedTangent.R,← mul_div_assoc,div_le_iff₀ hj]
    have ha := A_pos hp hm' hx
    unfold A at ha
    linarith
  have hv : 0 < SignedTangent.R n m x := div_pos (q_pos hp hm' hx) hj
  refine ⟨(le_div_iff₀ hd).mpr ?_,?_,?_⟩
  · refine le_trans (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.16) ((div_le_one hp).mpr hu)) ?_
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+(m+1)*x^2 by positivity)
    linarith only [hl, mul_le_mul_of_nonneg_left hmax (show 0 ≤ (m+1)*x by positivity),
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ m+1 by positivity),hm,hz,hm₀.le]
  · have h := Rp_mono hp hm' h₀ hx hz
    rw [show Rp n m 0 = -(m/n) by simp [Rp,rad,neg_div]] at h
    rw [rate,abs_of_neg (div_neg_of_neg_of_pos (Rp_neg hp hm' hx) hd),← neg_div,div_le_iff₀ hd]
    linarith
  rw [bend,abs_of_nonneg (div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hl)) (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_pos (rad_pos hp hx))]
  have hu' : SignedTangent.R n m x ≤ 0.5 := by
    linarith only [he,mul_le_mul_of_nonneg_right hx' hv.le]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ)*(m+1)*x by positivity),
    mul_le_mul_of_nonneg_left hu' (sq_nonneg (n:ℝ)),pow_le_pow_left₀ (by positivity) hr 2,
    mul_nonneg hp.le hz,sq_nonneg (n:ℝ)]

private lemma estimates (hr : R.Covers n K) (hm : (n:ℝ)-1 ≤ m) (hu : m ≤ n)
    {F : ℝ → ℝ} (he : ∀ x ∈ band n, F x = SignedTangent.R n m x/(m/n)) :
    Lower (fun t => F (axis n K t)) 0.16 6.05 ∧
    (∀ x ∈ I, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t => F (axis n K t)) u) ∧
    (∀ x ∈ I, DifferentiableAt ℝ (deriv (fun t => F (axis n K t))) x ∧
      |deriv (deriv (fun t => F (axis n K t))) x| ≤ 60.5) ∧
    One (fun t => deriv F (axis n K t)) 1.1 11 := by
  have hn := hr.bounds.1
  have hp : 0 < (n:ℝ) := by linarith
  have hm' : 2 < m := by linarith
  obtain ⟨hs,hk,hu',_⟩ := speed_bounds hr
  have hb := hk.trans hu'
  have hx (x : ℝ) (h : x ∈ I) := (axis_bounds hr h).2.2.2
  have h₀ (x : ℝ) (h : x ∈ I) := kernel hn hm hu (axis_bounds hr h).1
    (axis_bounds hr h).2.1 (axis_bounds hr h).2.2.1 (hx x h)
  let f := fun t => F (axis n K t)
  have hf (x : ℝ) (h : axis n K x ∈ band n) :
      HasDerivAt f (rate n m (axis n K x)*speed n K) x :=
    (Axis.first hp hm' he h).comp x (axis_deriv x)
  have hdf (x : ℝ) (h : x ∈ I) := (Axis.second hp hm' he (hx x h)).comp x (axis_deriv x)
  have hnbr (x : ℝ) (h : x ∈ I) : ∀ᶠ u in 𝓝 x, axis n K u ∈ band n :=
    (axis_deriv x).continuousAt.eventually (isOpen_Ioo.mem_nhds (hx x h))
  have hv (x : ℝ) (h : x ∈ I) : |bend n m (axis n K x)*speed n K| ≤ 11 := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul (h₀ x h).2.2 hb hs (by norm_num)).trans (by norm_num)
  refine ⟨⟨by norm_num,?_,fun x h => (hf x (hx x h)).differentiableAt,?_⟩,
    fun x h => (hnbr x h).mono fun u hu => (hf u hu).differentiableAt,?_,
    ⟨?_,fun x h => (hdf x h).differentiableAt,?_⟩⟩
  · intro x h
    rw [he _ (hx x h)]
    exact (h₀ x h).1
  · intro x h
    change |deriv f x| ≤ _
    rw [(hf x (hx x h)).deriv,abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul (h₀ x h).2.1 hb hs (by norm_num)).trans (by norm_num)
  · intro x h
    have h' : deriv f =ᶠ[𝓝 x] fun u => deriv F (axis n K u)*speed n K := by
      filter_upwards [hnbr x h] with u hu
      rw [(hf u hu).deriv,(Axis.first hp hm' he hu).deriv]
    have hg := ((hdf x h).mul_const (speed n K)).congr_of_eventuallyEq h'
    refine ⟨hg.differentiableAt,?_⟩
    change |deriv (deriv f) x| ≤ _
    rw [hg.deriv,abs_mul,abs_of_nonneg hs]
    exact (mul_le_mul (hv x h) hb hs (by norm_num)).trans (by norm_num)
  · intro x h
    rw [(Axis.first hp hm' he (hx x h)).deriv]
    exact (h₀ x h).2.1
  intro x h
  change |deriv (deriv F ∘ axis n K) x| ≤ _
  rw [(hdf x h).deriv]
  exact hv x h

/-- Uniform diagonal bounds in the original `T` coordinate, covering all six strips. -/
theorem mass (hr : R.Covers n K) :
    Lower (M n K) 0.16 6.05 ∧
    (∀ x ∈ I, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (M n K) u) ∧
    (∀ x ∈ I, DifferentiableAt ℝ (deriv (M n K)) x ∧ |deriv (deriv (M n K)) x| ≤ 60.5) ∧
    Lower (N n K) 0.16 6.05 ∧ One (Mx n K) 1.1 11 := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := estimates hr le_rfl (by linarith) (fun _ => mass_eq hn)
  have he (x : ℝ) (hx : x ∈ band n) : angularN n x = SignedTangent.R n n x / ((n:ℝ)/n) := by
    rw [div_self hp.ne',div_one,retained_eq hn hx]
  exact ⟨h₁,h₂,h₃,(estimates hr (by linarith) le_rfl he).1,h₄⟩

end SphericalCovering.AngularLoss.AngularBands

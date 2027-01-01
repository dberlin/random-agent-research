module

public import PlackettPublic

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Filter MeasureTheory Finset
open scoped Matrix.Norms.Operator Topology
variable {κ : Type} [Fintype κ]

def shifted (m : κ → ℝ) (f : (κ → ℝ) → ℝ) := ∫ x, mask true (x+m)*f x

lemma shift_meas (m : κ → ℝ) : Measurable (fun x => mask true (x+m)) :=
  (mask_meas true).comp (measurable_id.add measurable_const)

lemma shift_int (m : κ → ℝ) {f : (κ → ℝ) → ℝ} (h : Integrable f) :
    Integrable (fun x => mask true (x+m)*f x) := by
  refine h.mono ((shift_meas m).aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  exact .of_forall fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (mask_bound true _)

lemma shift_sum (m : κ → ℝ) (f : κ → (κ → ℝ) → ℝ) (h : ∀ i, Integrable (f i)) :
    shifted m (fun x => ∑ i, f i x) = ∑ i, shifted m (f i) := by
  simp only [shifted,mul_sum]
  exact integral_finsetSum _ fun i _ => shift_int m (h i)

lemma shift_const (m : κ → ℝ) (r : ℝ) (f : (κ → ℝ) → ℝ) :
    shifted m (fun x => r*f x) = r*shifted m f := by
  unfold shifted
  simp_rw [mul_left_comm (mask true _) r]
  exact integral_const_mul _ _

lemma shift_add (m : κ → ℝ) {f g : (κ → ℝ) → ℝ} (hf : Integrable f) (hg : Integrable g) :
    shifted m (fun x => f x+g x) = shifted m f+shifted m g := by
  simp only [shifted,mul_add,integral_add (shift_int m hf) (shift_int m hg)]

def shiftRate (m : κ → ℝ) (P H : Matrix κ κ ℝ) :=
  shifted m (fun x => quad (P*H*P) x*bell P x)/2

variable [DecidableEq κ] {A : ℝ → Matrix κ κ ℝ} {H : Matrix κ κ ℝ} {t : ℝ}

theorem shifted_deriv (m : κ → ℝ) (path : ∀ s, HasDerivAt A H s) (pd : (A t).PosDef) :
    HasDerivAt (fun s => shifted m (bell (A s)⁻¹)) (shiftRate m (A t)⁻¹ H) t := by
  let P := fun s => (A s)⁻¹
  let R := fun s => P s*H*P s
  let F := fun s x => mask true (x+m)*bell (P s) x
  let D := fun s x => mask true (x+m)*(quad (R s) x/2*bell (P s) x)
  have hu : ∀ᶠ s in 𝓝 t, IsUnit (A s) := by
    have hA : Continuous A := continuous_iff_continuousAt.mpr fun s => (path s).continuousAt
    filter_upwards [hA.matrix_det.continuousAt.eventually_ne pd.det_pos.ne'] with s hs
    exact ((A s).isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hs)
  have hp : ContinuousAt P t := (inverse_deriv (path t) pd.isUnit).continuousAt
  have hr : ContinuousAt R t := (hp.mul continuousAt_const).mul hp
  obtain ⟨c,hc,lo⟩ := coercive pd.inv
  obtain ⟨C,hC,hi⟩ := dominated (R t)
  let U := {s | IsUnit (A s) ∧ (∀ x, c*energy x ≤ quad (P s) x) ∧ (∀ x, |quad (R s) x| ≤ C*energy x)}
  have hU : U ∈ 𝓝 t := hu.and ((hp.tendsto.eventually lo).and (hr.tendsto.eventually hi))
  have hF (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    ((shift_meas m).mul (bell_cont (P s)).measurable).aestronglyMeasurable
  have q : Continuous (quad (R t)) := quad_cont.comp (continuous_const.prodMk continuous_id)
  have hD : AEStronglyMeasurable (D t) volume :=
    ((shift_meas m).mul ((q.div_const 2).mul (bell_cont (P t))).measurable).aestronglyMeasurable
  let G := fun x : κ → ℝ => C*(4/c)*Real.exp (-(c/4)*energy x)
  have bound : ∀ᵐ x ∂volume, ∀ s ∈ U, ‖D s x‖ ≤ G x := by
    refine .of_forall fun x s hs => ?_
    have h := score_bound hc hC hs.2.1 hs.2.2 x
    dsimp only [D]
    rw [div_mul_eq_mul_div,norm_mul,norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (mul_le_of_le_one_left (by positivity) (mask_bound true _)).trans
      ((half_le_self (norm_nonneg _)).trans h)
  have diff : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (F · x) (D s x) s :=
    .of_forall fun x s hs => (bell_deriv (path s) hs.1 x).const_mul (mask true (x+m))
  have integ : Integrable G := (radial (by positivity : 0 < c/4)).const_mul _
  have he : shiftRate m (A t)⁻¹ H = ∫ x, D t x := by
    simp only [shiftRate,shifted,D,P,R,div_mul_eq_mul_div,← mul_div_assoc,integral_div]
  rw [he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU (.of_forall hF)
    (shift_int m (bell_integrable pd.inv)) hD bound integ diff).2

end PachSelection.Orthant.Flux

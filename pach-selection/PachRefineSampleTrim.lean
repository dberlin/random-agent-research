module

public import PachRefineSampleTilt
public import PachRayTransport
import all PachLight

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix MeasureTheory WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  {P : ∀ i, Pack (X i) (p i) r} {ρ : ∀ i, (P i).I → ℝ}
  {s : Fin d → ℝ} {a b c t α ε : ℝ}
  {Q : ∀ i : Fin d, Set (ShiftSpace i)} {H : Fin d → ℝ}
  {A : ∀ i, (P i).I → Set (EuclideanSpace ℝ (Fin d))}

structure Trim (d : ℕ) (a b c t ε : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  small : d*c < 1
  gap : d*b + b + 2*d*c*((1+d*a)/(1-d*c)) < 1
  mean : d*a*t ≤ c/2
  tail : 2*d*exp (-(c/2)^2/(2*(d*(a^2)^2))) ≤ ε
  total : d*(1/(2*d)+3*ε) < 1

omit [∀ i, Fintype (Ω i)] in
lemma scaled_det (hs : ∀ i, 0 < s i) (det : ∀ J, (matrix X J).det ≠ 0) (J : (∀ l, Ω l)) :
    (matrix (capRescale X s) J).det ≠ 0 := by
  have e : (matrix (capRescale X s) J).det = (∏ i, (s i)⁻¹)*(matrix X J).det := Matrix.det_mul_column _ _
  rw [e]
  exact mul_ne_zero (prod_pos fun i _ => inv_pos.mpr (hs i)).ne' (det J)

lemma Sampling.retain (S : Sampling P s a b t α Q H A)
    (hd : 0 < d) (hp : ∀ i j, 0 ≤ p i j) (mix : law ρ)
    (scale : ∀ i, 0 < s i) (det : ∀ J, (matrix X J).det ≠ 0)
    (trim : Trim d a b c t ε) (hα : 0 < α)
    (hq : ∀ i, IsCompact (Q i)) (box : ∀ i z, z ∈ Q i → lightBox i a b (lightPad i z))
    (pos : 0 < capZ (packMix P ρ) (capRescale X s) 2)
    (risk : ∀ i, (2*d:ℝ)*(∑ J, capWeight (packMix P ρ) (capRescale X s) 2 J*S.risk J i) ≤
      capZ (packMix P ρ) (capRescale X s) 2) :
    ∃ T : ∀ i, Finset (Ω i), (∀ i, α/2 ≤ ∑ j ∈ T i, p i j) ∧ HasCommonRay X T := by
  let v := capRescale X s
  let q := packMix P ρ
  let W := capWeight q v 2
  let μ := fun (J : (∀ l, Ω l)) i => (S.draw J i).μ
  let : ∀ J i, IsProbabilityMeasure (μ J i) := fun J i => (S.draw J i).prob
  let ν := fun J => Measure.pi (μ J)
  let F := fun J i => lightFail (matrix v J) i (v i) (p i) a b c α
  have nn (J) : 0 ≤ W J := capWeight_nonneg (fun l => (packMix_sub P mix l).1) J
  have eps : 0 ≤ ε := le_trans (by positivity) trim.tail
  have pad (J i) : ∀ᵐ z ∂μ J i, lightBox i a b (lightPad i z) :=
    (S.draw J i).support.mono fun z hz => box i z hz.1
  have int (J i) : Integrable (fun z => z) (μ J i) := by
    obtain ⟨R,hr⟩ := (hq i).isBounded.exists_norm_le
    exact (integrable_const R).mono' aestronglyMeasurable_id
      ((S.draw J i).support.mono fun z hz => hr z hz.1)
  have tail (J i) (u) (hu : lightBox i a b u) : (ν J).real {z | ¬ lightTrim c u z} ≤ ε :=
    lightTrim_tail (μ J) (pad J) (int J) (fun l => (S.draw J l).mean) trim.ha trim.hc trim.mean trim.tail
      (fun j => (hu.2.1 j).1)
  have fail (J i) : (ν J).real (F J i) ≤ S.risk J i + 3*ε :=
    light_failure_le (μ J) (hp i) hα eps (hq i).measurableSet (S.draw J i).measurable
      ((S.draw J i).support.mono fun z hz => ⟨hz.1,hz.2,box i z hz.1⟩) (tail J i)
  have joint (i) : (∑ J, W J*(ν J).real (F J i)) ≤ (∑ J, W J)*(1/(2*d)+3*ε) := by
    refine (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (fail J i) (nn J)).trans ?_
    simp only [mul_add,sum_add_distrib,← sum_mul]
    apply add_le_add_left
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact risk i
  obtain ⟨J,z,good⟩ := light_simultaneous W ν F nn pos trim.total joint
  obtain ⟨T,mass,common⟩ := light_of_success hd trim.ha trim.hb trim.hc trim.small trim.gap
    (scaled_det scale det J) good
  exact ⟨T,mass,HasCommonRay.of_scale (a:=fun i _ => (s i)⁻¹) common
    (fun i _ => inv_pos.mpr (scale i)) (fun _ _ => rfl)⟩

end PachSelection.Refine

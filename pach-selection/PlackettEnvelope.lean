module

public import PlackettSphere

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology
variable {κ : Type} [Fintype κ]

lemma radial {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : κ → ℝ => exp (-c * energy x)) := by
  have h := Integrable.fintype_prod (μ := fun _ : κ => volume)
    (f := fun _ : κ => fun t : ℝ => exp (-c * t^2)) (fun _ => integrable_exp_neg_mul_sq hc)
  simp only [← Real.exp_sum,← Finset.mul_sum,← energy_eq] at h
  exact h

lemma tail_bound {P : Matrix κ κ ℝ} {c : ℝ} (low : ∀ x, c * energy x ≤ quad P x)
    (x : κ → ℝ) : bell P x ≤ exp (-(c/2) * energy x) := by
  apply exp_le_exp.mpr
  linarith only [low x]

lemma bell_integrable {P : Matrix κ κ ℝ} (hp : P.PosDef) : Integrable (bell P) := by
  obtain ⟨c,hc,h⟩ := coercive hp
  refine (radial (half_pos hc)).mono' (bell_cont P).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < bell P x from exp_pos _)]
  exact tail_bound h.self_of_nhds x

lemma absorb {c v : ℝ} (hc : 0 < c) :
    v * exp (-(c/2)*v) ≤ (4/c) * exp (-(c/4)*v) := by
  calc
    _ = 4/c * ((c/4*v) * exp (-(c/2)*v)) := by field_simp
    _ ≤ 4/c * (exp (c/4*v) * exp (-(c/2)*v)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (by positivity)
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    _ = _ := by rw [← exp_add]; congr 2; ring

lemma score_bound {P R : Matrix κ κ ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (low : ∀ x, c * energy x ≤ quad P x) (high : ∀ x, |quad R x| ≤ C * energy x) (x : κ → ℝ) :
    ‖quad R x * bell P x‖ ≤ (C * (4/c)) * exp (-(c/4)*energy x) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < bell P x from exp_pos _)]
  refine (mul_le_mul (high x) (tail_bound low x) (exp_pos _).le
    (mul_nonneg hC.le (energy_nonneg x))).trans ?_
  rw [mul_assoc,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (absorb hc) hC.le

lemma score_integrable {P : Matrix κ κ ℝ} (hp : P.PosDef) (R : Matrix κ κ ℝ) :
    Integrable (fun x => quad R x * bell P x) := by
  obtain ⟨c,hc,lo⟩ := coercive hp
  obtain ⟨C,hC,hi⟩ := dominated R
  have h : Continuous (quad R) := quad_cont.comp (continuous_const.prodMk continuous_id)
  refine ((radial (by positivity : 0 < c/4)).const_mul (C*(4/c))).mono'
    (h.mul (bell_cont P)).aestronglyMeasurable ?_
  exact .of_forall (score_bound hc hC lo.self_of_nhds hi.self_of_nhds)

end PachSelection.Orthant.Flux

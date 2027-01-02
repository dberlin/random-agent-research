module

public import ExteriorConeProjectionSum
public import ExteriorConeHomogeneousLift

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Finset Cone Set

variable {s w : ℕ} {b : Laurent s w} {u : ℂ} {a x : ℝ} {f : ℝ → ℝ}

/-- This charge only depends on the packed residual and its maximum
frequency in z. It is independent of the radius, the axis and the strip. -/
def cost (b : Laurent s w) := b.charge * Hermite.gain (order b)

private lemma sum_bound {ι : Type*} (hne : x ≠ a) (l : Finset ι) (g : ι → ℝ → ℝ)
    (hd : ∀ i ∈ l, DifferentiableAt ℝ (g i) a) :
    (hermite a x (fun z => ∑ i ∈ l, g i z)).norm ≤ ∑ i ∈ l, (hermite a x (g i)).norm := by
  rw [hermite_sum hne l g hd]
  exact Hermite.norm_sum_le _ _

theorem Rep.bound (h : Rep u b f) (hu : ‖u‖ = 1) (ha : a ∈ Icc (-2.25:ℝ) 3.25)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ a) :
    (hermite a x f).norm ≤ (cost b : ℝ) := by
  obtain ⟨p,hp,rfl⟩ := h.expansion
  let c := coeff b p u
  let g := fun j i z => c j i * Hermite.mode (frequency b j) z
  have hd (j i : ℕ) : Differentiable ℝ (g j i) :=
    (Hermite.mode_differentiable _).const_mul _
  let G := (Hermite.gain (order b):ℝ)
  have hG : 0 ≤ G := by unfold G Hermite.gain; positivity
  have hb (j : ℕ) (hj : j ∈ range b.data.rows) (i : ℕ) :
      (hermite a x (g j i)).norm ≤ |(((p.coeff j).coeff i : ℤ):ℝ)| / b.den * G := by
    unfold g
    rw [hermite_scale hne (Hermite.mode_differentiable _ a),Hermite.norm_smul]
    refine mul_le_mul (abs_coeff hu b p j i) ((Hermite.mode_bound ha hx _).trans ?_)
      (Hermite.norm_nonneg _) (by positivity)
    unfold G
    exact_mod_cast Hermite.gain_mono (frequency_le b (mem_range.mp hj))
  refine (sum_bound hne (range b.data.rows) (fun j z => ∑ i ∈ range b.data.cols, g j i z)
    (fun j _ => (Differentiable.fun_sum fun i _ => hd j i) a)).trans ?_
  refine le_trans (sum_le_sum fun j hj => (sum_bound hne (range b.data.cols) (g j)
    (fun i _ => hd j i a)).trans (sum_le_sum fun i _ => hb j hj i)) ?_
  simp only [← sum_mul,← sum_div]
  unfold cost charge
  push_cast
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp.abs_sum (by positivity)) hG

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z

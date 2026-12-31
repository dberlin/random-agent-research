module

public import PachCoreAverage

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness.Symmetry
open MeasureTheory Filter
open scoped Convolution
variable {d : ℕ} {f g h : V d → ℝ} {A B : ℝ}
local notation "L" => ContinuousLinearMap.mul ℝ ℝ

private lemma pair (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (hb : ∀ x, ‖h x‖ ≤ A) :
    (∫ x, h x * (f ⋆[L] g) x) = ∫ u, f u * ∫ x, h x * g (x-u) := by
  have hi : Integrable (fun p : V d × V d => h p.1 * (f p.2 * g (p.1-p.2)))
      (volume.prod volume) :=
    (hf.convolution_integrand L hg).bdd_mul hh.aestronglyMeasurable.comp_fst
      (c:=A) (Eventually.of_forall fun p => hb p.1)
  calc
    _ = ∫ x, ∫ u, h x * (f u * g (x-u)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [convolution_mul,integral_const_mul]
    _ = ∫ u, ∫ x, h x * (f u * g (x-u)) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

private lemma expansion (hf : Integrable f) (hg : Integrable g) (hb : ∀ x, ‖g x‖ ≤ B)
    (hc : ∀ x, ‖(f ⋆[L] g) x‖ ≤ A) :
    (∫ x, (f ⋆[L] g) x ^ 2) = ∫ u, f u * ∫ v, f v * ∫ x, g (x-u)*g (x-v) := by
  simp only [sq]
  rw [pair hf hg (hf.integrable_convolution L hg) hc]
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (fun t => f u * t)
  exact (integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)).trans
    (pair hf hg (hg.comp_sub_right u) (fun x => hb (x-u)))

/-- Additive energy of two summands equals additive energy of their
    difference. The final change of variables is `x ↦ u+v−x`. -/
theorem energy (hf : Integrable f) (hg : Integrable g) (hb : ∀ x, ‖g x‖ ≤ B)
    (hc : ∀ x, ‖(f ⋆[L] g) x‖ ≤ A) (hn : ∀ x, ‖(f ⋆[L] (fun z => g (-z))) x‖ ≤ A) :
    (∫ x, (f ⋆[L] g) x ^ 2) = ∫ x, (f ⋆[L] (fun z => g (-z))) x ^ 2 := by
  have hi : Integrable (fun z => g (-z)) := by simpa using hg.comp_sub_left 0
  rw [expansion hf hg hb hc,expansion hf hi (fun z => hb (-z)) hn]
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (fun t => f u * t)
  apply integral_congr_ae
  filter_upwards with v
  apply congrArg (fun t => f v * t)
  rw [← integral_sub_left_eq_self _ volume (u+v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [show u+v-x-u = -(x-v) by abel,show u+v-x-v = -(x-u) by abel,mul_comm]

end PachSelection.OrthantWitness.Symmetry

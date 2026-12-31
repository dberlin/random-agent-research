module

public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def loss (b : I → ℝ) (p : Cube I → ℝ) := unifAvg (fun x => |p x - prodDensity b x|)

def box (b : I → ℝ) (r : ℝ) :=
  Set.Icc (fun x => prodDensity b x - Fintype.card (Cube I)*r)
    (fun x => prodDensity b x + Fintype.card (Cube I)*r)

lemma loss_continuous (b : I → ℝ) : Continuous (loss b) := by
  unfold loss unifAvg
  fun_prop

lemma bounded_sublevel {b : I → ℝ} {p : Cube I → ℝ} {r : ℝ} (h : loss b p ≤ r) : p ∈ box b r := by
  rw [loss,unifAvg,smul_eq_mul,inv_mul_le_iff₀ (card_cube_pos I)] at h
  have e (x) : |p x - prodDensity b x| ≤ Fintype.card (Cube I)*r :=
    le_trans (single_le_sum (f:=fun x => |p x-prodDensity b x|) (fun _ _ => abs_nonneg _)
      (mem_univ x)) h
  exact ⟨fun x => by linarith only [(abs_le.mp (e x)).1],
    fun x => by linarith only [(abs_le.mp (e x)).2]⟩

lemma closed_class (w : I → ℝ) (d : ℝ) (c : Convention) :
    IsClosed {p : Cube I → ℝ | Feasible c w d p} := by
  have deg : IsClosed {p : Cube I → ℝ | HasWeightedDeg w d p} := by
    simp only [HasWeightedDeg,Set.ofPred_forall]
    refine isClosed_iInter fun S => isClosed_iInter fun _ => ?_
    exact isClosed_eq (show Continuous (fun p : Cube I → ℝ => walshCoeff p S) by
      unfold walshCoeff unifAvg; fun_prop) continuous_const
  have pos : IsClosed {p : Cube I → ℝ | ∀ x, 0 ≤ p x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  have mass : IsClosed {p : Cube I → ℝ | unifAvg p = 1} :=
    isClosed_eq (show Continuous (fun p : Cube I → ℝ => unifAvg p) by unfold unifAvg; fun_prop)
      continuous_const
  cases c with
  | unconstrained => simpa only [Feasible,and_true] using deg
  | nonneg => exact deg.inter pos
  | massOne => exact deg.inter mass
  | prob => exact deg.inter (pos.inter mass)

end PartialComposition.ProductLaw.Finite

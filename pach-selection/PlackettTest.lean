module

public import PlackettEnvelope

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter MeasureTheory Finset
variable {κ : Type} [Fintype κ]

def mask (b : Bool) (x : κ → ℝ) : ℝ := if b then positiveMask x else 1

def test (b : Bool) (f : (κ → ℝ) → ℝ) := ∫ x, mask b x * f x

lemma mask_meas (b : Bool) : Measurable (mask (κ:=κ) b) := by
  cases b
  · exact measurable_const
  · exact positiveMask_measurable _

lemma mask_bound (b : Bool) (x : κ → ℝ) : ‖mask b x‖ ≤ 1 := by
  cases b
  · exact norm_one.le
  · change ‖positiveMask x‖ ≤ 1
    rw [positiveMask,norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by split <;> simp

lemma masked (b : Bool) {f : (κ → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (fun x => mask b x * f x) := by
  refine hf.mono ((mask_meas b).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact .of_forall fun x => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (mask_bound b x)

lemma test_const (b : Bool) (r : ℝ) (f : (κ → ℝ) → ℝ) :
    test b (fun x => r * f x) = r * test b f := by
  unfold test
  simp_rw [mul_left_comm (mask b _) r]
  exact integral_const_mul _ _

lemma test_add (b : Bool) {f g : (κ → ℝ) → ℝ} (hf : Integrable f) (hg : Integrable g) :
    test b (fun x => f x + g x) = test b f + test b g := by
  simp only [test,mul_add,integral_add (masked b hf) (masked b hg)]

lemma test_sum {ι : Type} [Fintype ι] (b : Bool) (f : ι → (κ → ℝ) → ℝ)
    (hf : ∀ i, Integrable (f i)) :
    test b (fun x => ∑ i, f i x) = ∑ i, test b (f i) := by
  simp only [test,mul_sum]
  exact integral_finsetSum _ fun i _ => masked b (hf i)

lemma full (f : (κ → ℝ) → ℝ) : test false f = ∫ x, f x := by simp [test,mask]

end PachSelection.Orthant.Flux

module

public import PachGaussianDirection

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Orthant Matrix Finset MeasureTheory ProbabilityTheory WithLp
variable {ι κ : Type} [DecidableEq ι] [Fintype κ]

def gram (u : ι → κ → ℝ) : ArrayOn ι := fun i j => u i ⬝ᵥ u j

def mask (I : Finset ι) (u : ι → κ → ℝ) (x : κ → ℝ) :=
  ∏ i ∈ I, if 0 < u i ⬝ᵥ x then (1:ℝ) else 0

/-- The definition via rows extends continuously to degenerate systems
as long as each row is nonzero. -/
def chance (I : Finset ι) (u : ι → κ → ℝ) := ∫ x, mask I u x ∂iid κ

omit [DecidableEq ι] in
lemma mask_measurable (I : Finset ι) (u : ι → κ → ℝ) : Measurable (mask I u) := by
  have he : mask I u = fun x => positiveMask (fun i : ↥I => u i.val ⬝ᵥ x) := by
    funext x
    exact (Finset.prod_coe_sort (s := I) (f := fun i => if 0 < u i ⬝ᵥ x then (1:ℝ) else 0)).symm
  rw [he]
  exact (positiveMask_measurable _).comp (show Measurable (fun x : κ → ℝ => fun i : ↥I =>
    u i.val ⬝ᵥ x) by unfold dotProduct; fun_prop)

omit [DecidableEq ι] in
lemma mask_le (I : Finset ι) (u : ι → κ → ℝ) (x : κ → ℝ) : ‖mask I u x‖ ≤ 1 := by
  unfold mask
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => by split <;> simp)

omit [DecidableEq ι] in
lemma gram_positive (I : Finset ι) {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) :
    Positive I (gram u) := by
  refine ⟨fun i _ j _ => dotProduct_comm _ _,?_⟩
  rintro a ⟨j,hj,hne⟩
  let z := ∑ i ∈ I, a i • u i
  have hz : z ≠ 0 := fun he => hne ((linearIndependent_iff'.mp hu) I a he j hj)
  have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  convert hp using 1
  unfold z gram
  simp only [sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dotProduct_comm (u j) (u i)]
  ring

theorem chance_eq (I : Finset ι) {u : ι → κ → ℝ} {A : ArrayOn ι}
    (hp : Positive I A) (he : gram u = A) : chance I u = probability I A := by
  let U : Matrix (↥I) κ ℝ := Matrix.of fun i => u i.val
  have hU : U * Uᵀ = block I A := by
    subst A
    ext i j
    rfl
  have hme : Measurable (fun x : EuclideanSpace ℝ κ => positiveMask (U *ᵥ x.ofLp)) :=
    ((positiveMask_measurable _).comp (PiLp.continuous_ofLp 2
      (fun _ : ↥I => ℝ)).measurable).comp (continuous_projectRows U).measurable
  rw [← projection_probability hp hU,← map_pi_eq_stdGaussian,integral_map (by fun_prop)
    hme.aestronglyMeasurable,chance]
  apply integral_congr_ae
  filter_upwards with x
  exact (Finset.prod_coe_sort (s := I) (f := fun i => if 0 < u i ⬝ᵥ x then (1:ℝ) else 0)).symm

lemma independent_chance (I : Finset ι) {u : ι → κ → ℝ} (hu : LinearIndependent ℝ u) :
    chance I u = probability I (gram u) := chance_eq I (gram_positive I hu) rfl

end PachSelection.Spherical

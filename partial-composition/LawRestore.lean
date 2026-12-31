module

public import LawUpper
import all ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Finite
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} (p : I → Prop) [DecidablePred p]

def restore (b : I → ℝ) (f : Cube {i // p i} → ℝ) (x : Cube I) :=
  f (fun i => x i.val) * prodDensity (fun i : {i // ¬p i} => b i.val) (fun i => x i.val)

lemma restore_degree (hw : ∀ i, 0 < w i) (b : I → ℝ) {D : ℝ}
    {f : Cube {i // p i} → ℝ} (d : HasWeightedDeg (fun i => w i.val) D f) :
    HasWeightedDeg w (D + ∑ i : {i // ¬p i}, w i.val) (restore p b f) := by
  intro J hJ
  rw [show restore p b f = (fun x => f (fun i => x i.val) *
      prodDensity (fun i : {i // ¬p i} => b i.val) (fun i => x i.val)) from rfl,
    walshCoeff_split p]
  have e : (∑ i ∈ J, w i) = (∑ i : {i // p i} with i.val ∈ J, w i.val) +
      ∑ i : {i // ¬p i} with i.val ∈ J, w i.val := by
    rw [show J = univ.filter (fun i => i ∈ J) by ext; simp]
    simp only [mem_filter,mem_univ,true_and,sum_filter]
    exact (Fintype.sum_subtype_add_sum_subtype p (fun i => if i ∈ J then w i else 0)).symm
  have k : (∑ i : {i // ¬p i} with i.val ∈ J, w i.val) ≤ ∑ i : {i // ¬p i}, w i.val :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => (hw i.val).le
  rw [d _ (by linarith only [e,k,hJ]),zero_mul]

lemma restore_prob (hw : ∀ i, 0 < w i) (hb : ∀ i, |b i| ≤ 1) {D : ℝ}
    {f : Cube {i // p i} → ℝ} (fit : Feasible .prob (fun i => w i.val) D f) :
    Feasible .prob w (D + ∑ i : {i // ¬p i}, w i.val) (restore p b f) := by
  have h : (∀ x, 0 ≤ f x) ∧ unifAvg f = 1 := fit.2
  refine ⟨restore_degree p hw b fit.1,fun x => mul_nonneg (h.1 _) (prodDensity_nonneg
    (b := fun i : {i // ¬p i} => b i.val) (fun i => hb i.val) _),?_⟩
  unfold restore
  rw [unifAvg_split p,h.2,unifAvg_prodDensity,one_mul]

lemma restore_error (hb : ∀ i, |b i| ≤ 1) (f : Cube {i // p i} → ℝ) :
    unifAvg (fun x => |restore p b f x-prodDensity b x|) =
      unifAvg (fun y => |f y-prodDensity (fun i => b i.val) y|) := by
  let c : {i // ¬p i} → ℝ := fun i => b i.val
  have nn := prodDensity_nonneg (b := c) (fun i => hb i.val)
  have e (x : Cube I) : |restore p b f x-prodDensity b x| =
      |f (fun i => x i.val)-prodDensity (fun i : {i // p i} => b i.val) (fun i => x i.val)| *
        prodDensity c (fun i => x i.val) := by
    rw [restore,prodDensity_split p,← sub_mul,abs_mul,abs_of_nonneg (nn _)]
  simp_rw [e]
  rw [unifAvg_split p (fun y => |f y-prodDensity (fun i => b i.val) y|) (prodDensity c),
    unifAvg_prodDensity,mul_one]

end PartialComposition.ProductLaw.Finite

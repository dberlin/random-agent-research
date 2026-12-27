module

public import InfLevel
public import CovMajority
public import CovWalsh

/-! Theorems 1–3 and Corollaries 3.1–3.2. `Inf.TalTail` is the only
external mathematical input. In particular the level bound used by the
covariance and Walsh arguments is a conclusion, not a second hypothesis. -/

@[expose] public section
namespace LevelOne
open Cov Finset Real
noncomputable section

/-- One constant works for every dimension, formula, tie rule and Walsh level.
The positive lower-bound constant is independent of the majority advantage. -/
theorem applications (tal : Inf.TalTail) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ LevelBound C ∧ ∀ {n : ℕ} (f : Formula n),
      (∀ T : Cube n → Bool, UnateOrdered T →
        |covariance (val f.eval) (val T)| ≤ 3 * C * phi f.leaves * peak T) ∧
      (∀ (w : Fin n → ℝ) (θ : ℝ) (tie : Bool),
        |covariance (val f.eval) (val (halfspace w θ tie))| ≤
          3 * C * phi f.leaves * peak (halfspace w θ tie)) ∧
      (∀ (θ : ℝ) (tie : Bool), |covariance (val f.eval) (val (threshold θ tie))| ≤
          3 * C * sqrt (f.leaves / ((n : ℝ) * ell f.leaves))) ∧
      (∀ γ : ℝ, (Odd n ∧ γ ∈ Set.Ioc (0 : ℝ) (1 / 2)) ∨ (Even n ∧ tieMass n ≤ γ) →
        1 / 2 + γ ≤ agreement f.eval majority →
        c * (γ ^ 2 * n) * ell (γ ^ 2 * n) ≤ minimumLeaves f) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (1 / sqrt (n.choose j)) * |∑ A ∈ univ.powersetCard j, walsh f.eval A| ≤
          3 * C * sqrt ((j : ℝ) * f.leaves / (n * ell f.leaves))) := by
  obtain ⟨C,hc,h⟩ := Inf.level_bound tal
  refine ⟨C,advantageConstant C,hc,advantageConstant_pos hc,h,?_⟩
  intro n f
  exact ⟨fun _ ht => unate_covariance h hc f ht, halfspace_covariance h hc f,
    threshold_covariance h hc f, fun _ hg ha => majority_minimum h hc f hg ha,
    fun _ hj hjn => normalized_walsh h hc f hj hjn⟩

end
end LevelOne

#print axioms LevelOne.Inf.variance_weighted
#print axioms LevelOne.Inf.Frag.Partition.holder
#print axioms LevelOne.Inf.Frag.decompose
#print axioms LevelOne.Inf.floor_scales
#print axioms LevelOne.Inf.decomposition
#print axioms LevelOne.Inf.light_bound
#print axioms LevelOne.Inf.read_influence
#print axioms LevelOne.Inf.level_bound
#print axioms LevelOne.Cov.transform_eval
#print axioms LevelOne.Cov.transform_leaves
#print axioms LevelOne.Cov.covariance_axes
#print axioms LevelOne.Cov.coeff_axes
#print axioms LevelOne.Cov.peak_axes
#print axioms LevelOne.Cov.restricted_level
#print axioms LevelOne.Cov.unate_covariance
#print axioms LevelOne.Cov.halfspace_covariance
#print axioms LevelOne.Cov.threshold_covariance
#print axioms LevelOne.Cov.majority_odd
#print axioms LevelOne.Cov.majority_even
#print axioms LevelOne.Cov.majority_minimum
#print axioms LevelOne.Cov.advantageConstant_pos
#print axioms LevelOne.Cov.normalized_walsh
#print axioms LevelOne.applications

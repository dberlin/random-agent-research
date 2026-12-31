module

public import PlackettPublic
public import PachLocalTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights
variable {n q : ℕ}

/-- Frobenius distance of the matrix of the actual outward normals from
    the regular Gram matrix. In particular this vanishes under every
    similarity of a regular simplex. -/
def normalDistance (T : FacetSimplex n) : ℝ :=
  frobenius (fun i j => T.u i ⬝ᵥ T.u j - regular n i j)

lemma normalDistance_zero (T : FacetSimplex n) : T.normalDistance = 0 ↔ T.Regular := by
  rw [normalDistance,← T.gram_distance]
  refine ⟨fun h => ?_,T.regular_distance_zero⟩
  by_contra hn
  exact (T.weights.distance_pos (T.nonflat hn)).ne' h

/-- Theorem 11, local form with a uniform linear deficit for the minimum
    of the Gaussian face angles. The dimension is `n+1`. -/
theorem local_deficit (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ T : FacetSimplex n, T.normalDistance < ε →
      ∀ r : ℝ, IsLeast (T.faceAngles q) r →
        c * T.normalDistance ≤ benchmark hqn - r ∧
        (r = benchmark hqn ↔ T.Regular) := by
  obtain ⟨ε,c,he,hc,bound⟩ := theorem11_local (plackett _) hq hqn
  refine ⟨ε,c,he,hc,fun T ht r hr => ?_⟩
  rw [normalDistance,← T.gram_distance] at ht ⊢
  rw [← (T.minimum_isLeast hqn).unique hr]
  have h := bound T ht
  refine ⟨h,fun eq => ?_,T.minimum_regular hqn⟩
  by_contra hn
  rw [eq,sub_self] at h
  exact (mul_pos hc (T.weights.distance_pos (T.nonflat hn))).not_ge h

/-- In a neighborhood of the regular orbit the optimal least face angle
    is attained, and its entire equality class is regular. -/
theorem local_maximin (hq : 2 ≤ q) (hqn : q ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧
      IsGreatest {r : ℝ | ∃ T : FacetSimplex n, T.normalDistance < ε ∧ IsLeast (T.faceAngles q) r}
        (benchmark hqn) ∧
      ∀ T : FacetSimplex n, T.normalDistance < ε →
        (IsLeast (T.faceAngles q) (benchmark hqn) ↔ T.Regular) := by
  obtain ⟨ε,c,he,hc,h⟩ := local_deficit hq hqn
  have attains (T : FacetSimplex n) (hr : T.Regular) :
      IsLeast (T.faceAngles q) (benchmark hqn) := by
    rw [← T.minimum_regular hqn hr]
    exact T.minimum_isLeast hqn
  obtain ⟨U,hu⟩ := regular_exists n
  refine ⟨ε,he,⟨⟨U,by rw [U.normalDistance_zero.mpr hu]; exact he,attains U hu⟩,?_⟩,
    fun T ht => ⟨fun hr => (h T ht _ hr).2.mp rfl,attains T⟩⟩
  rintro r ⟨T,ht,hr⟩
  have nonneg : 0 ≤ T.normalDistance := Real.sqrt_nonneg _
  exact sub_nonneg.mp ((mul_nonneg hc.le nonneg).trans (h T ht r hr).1)

end PachSelection.FacetSimplex

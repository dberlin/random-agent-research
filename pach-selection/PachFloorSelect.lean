module

public import PachFloorSelectAverage
public import PachFloorSelectRay
public import PachSelection

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Matrix
open scoped Classical

variable {k : ℕ}

/-- One determinant-weighted anchor, with original-law neighbor mass in all colors. -/
theorem star_anchor (hk : 0 < k) (hg : Gurvits (k+1))
    {η : Fin (k+1) → Type*} [∀ i, Fintype (η i)] [∀ i, Nonempty (η i)]
    (p : ∀ i, η i → ℝ) (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (X : ∀ i, η i → Fin (k+1) → ℝ) (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (hd : ∀ J : ∀ i, η i, (Matrix.of fun i => X i (J i)).det ≠ 0)
    (hiso : ∑ i, frameMoment (p i) (X i) = 1) :
    ∃ J : ∀ i, η i, ∀ i, alphaStar k ≤ ∑ j ∈ (frameChart X i J hd).starRows (J i), p i j := by
  have hZ := frameWeight_floor (Nat.succ_pos k) hg (fun i j => (hp i j).le) hs hu hiso
  have hn (J) : 0 ≤ frameWeight p X J :=
    mul_nonneg (prod_nonneg fun i _ => (hp i _).le) (sq_nonneg _)
  have hb : (Fintype.card (Fin (k+1)):ℝ) * (determinantFloor (k+1) / ((k:ℝ)+1)) ≤
      ∑ J, frameWeight p X J := by
    rw [Fintype.card_fin,Nat.cast_add_one]
    refine Eq.trans_le ?_ hZ
    field_simp
  obtain ⟨J,hJ⟩ := exists_good_transversal (frameWeight p X) (starFailure X hd p) hn _
    (star_failure_lt X hd p hk hu hp hs) hb
  refine ⟨J,fun i => ?_⟩
  have h : ¬ (frameChart X i J hd).starBad (p i) (J i) := hJ i
  rw [FiberChart.starBad,star_dim] at h
  exact not_lt.mp h

/-- Proposition 2, using only the stated external mixed-discriminant inequality.
Original probabilities are used both for the radial frame and for retention. -/
theorem weighted_rays_star (hk : 0 < k) (hg : Gurvits (k+1)) : WeightedRays k (alphaStar k) := by
  intro η _ _ p hp hs V hd
  refine radial_selection V p hp hs hd (fun X hnorm hdet hiso => ?_)
  have hu (i j) : X i j ⬝ᵥ X i j = 1 := by
    have h : ‖WithLp.toLp 2 (X i j)‖ ^ 2 = 1 := by rw [hnorm,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [dotProduct,sq,WithLp.ofLp_toLp] using h
  obtain ⟨J,hJ⟩ := star_anchor hk hg p hp hs X hu hdet hiso
  exact ⟨_,hJ,star_hasCommonRay X hdet hu J⟩

/-- Positive mass guarantees a retained transversal. Its nonsingularity
rules out zero as the common vector of positive recombinations. -/
theorem WeightedRays.nonzero {c : ℝ} (h : WeightedRays k c) (hc : 0 < c)
    (η : Fin (k+1) → Type) [∀ i, Fintype (η i)] [∀ i, Nonempty (η i)]
    (p : ∀ i, η i → ℝ) (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (V : ∀ i, η i → Fin (k+1) → ℝ)
    (hd : ∀ J : ∀ i, η i, (Matrix.of fun i => V i (J i)).det ≠ 0) :
    ∃ (T : ∀ i, Finset (η i)) (r : Fin (k+1) → ℝ), (∀ i, c ≤ ∑ j ∈ T i, p i j) ∧ r ≠ 0 ∧
      ∀ J : ∀ i, η i, (∀ i, J i ∈ T i) →
        ∃ w : Fin (k+1) → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => V i (J i)) = r := by
  obtain ⟨T,hT,r,hr⟩ := h η p hp hs V hd
  refine ⟨T,r,hT,?_,hr⟩
  have hn (i) : (T i).Nonempty := by
    by_contra! he
    have hi := hc.trans_le (hT i)
    simp [he] at hi
  choose J hJ using hn
  obtain ⟨w,hw,he⟩ := hr J hJ
  let D := Matrix.of fun i => V i (J i)
  have hu := (isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (hd J))
  intro hz
  have hzero : w = 0 := vecMul_injective_of_isUnit hu ((he.trans hz).trans (zero_vecMul D).symm)
  exact (hw 0).ne' (congrFun hzero 0)

#check star_anchor
#check weighted_rays_star
#check WeightedRays.nonzero
#print axioms star_anchor
#print axioms weighted_rays_star
#print axioms WeightedRays.nonzero

end PachSelection

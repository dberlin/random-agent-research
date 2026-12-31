module

public import PachFacetPair
public import PachFacetRigidity

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset FacetWeights Orthant Real

variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- A face specified by its set of incident facets. The probability is the
Gaussian formula for its normalized internal angle, using the outward Gram. -/
def internalAngle (I : Finset ι) : ℝ := probability I (fun i j => T.u i ⬝ᵥ T.u j)

lemma internalAngle_eq (I : Finset ι) : T.internalAngle I = T.weights.angle I := by
  unfold internalAngle angle
  rw [show (fun i j => T.u i ⬝ᵥ T.u j) = T.weights.covariance by funext i j; exact (T.gram i j).symm]

/-- Theorem 13, second range. The number of facets is `n+2`, the dimension
`n+1`. No nonobtuseness is imposed. -/
theorem small_angles (hP : Plackett ι) (q : ℕ) (hq : 4 ≤ q)
    (hm : ∀ i j, i ≠ j → -(T.u i ⬝ᵥ T.u j) ≤ 1 / (100 * (q : ℝ)^4)) (hn : ¬T.Regular) :
    ∃ I : Finset ι, I.card = q ∧ T.internalAngle I < regularAngle I ∧
      0 < T.weights.S I ∧ T.weights.S I / 5 ≤ π * (2 : ℝ)^q * (regularAngle I - T.internalAngle I) := by
  obtain ⟨i,j,hij,he⟩ := edge_attained T.weights.x
  have hh : T.weights.M ≤ 1 / (100 * (q : ℝ)^4) := he.symm.trans_le (hm i j hij)
  simp_rw [T.internalAngle_eq]
  exact T.weights.small_comparison hP q hq hh (T.nonflat hn)

/-- Theorem 13, third range. The branch for a large edge uses just the
threshold spike `1/(100q⁴)` rather than differentiating at a singular limit. -/
theorem nonobtuse_angles (hP : Plackett ι) (q : ℕ) (hq : 4 ≤ q) (hqn : q ≤ n)
    (hk : 400 * q^6 ≤ n+1) (hx : ∀ i j, i ≠ j → T.u i ⬝ᵥ T.u j ≤ 0) (hn : ¬T.Regular) :
    ∃ I : Finset ι, I.card = q ∧ T.internalAngle I < regularAngle I := by
  let a := 1 / (100 * (q : ℝ)^4)
  by_cases h : T.weights.M ≤ a
  · have hm (i j : ι) (hij : i ≠ j) : -(T.u i ⬝ᵥ T.u j) ≤ a :=
      (edge_le T.weights.x hij).trans h
    obtain ⟨I, hc, hlt, _⟩ := T.small_angles hP q hq hm hn
    exact ⟨I, hc, hlt⟩
  obtain ⟨i,j,hij,he⟩ := edge_attained T.weights.x
  have hi : a ≤ T.weights.x i j := (not_le.mp h).le.trans_eq he.symm
  obtain ⟨I, hsub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ ({i,j} : Finset ι))
    (show ({i,j} : Finset ι).card ≤ q by simp [hij]; omega)
    (show q ≤ (univ : Finset ι).card by simp; omega)
  have hp := T.gram_positive I (by omega)
  have hq' : 4 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 < (q : ℝ) := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hb : 2*a ≤ 1/100 := by
    unfold a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((q : ℝ)^2 - 1)]
  have hr : (I.card : ℝ)^2 * s n ≤ a / 4 := by
    have hk' : 400*(q : ℝ)^6 ≤ (n : ℝ)+1 := by exact_mod_cast hk
    rw [hc, s, show a = 1 / (100 * (q : ℝ)^4) from rfl, ← mul_div_assoc, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hk']
  have hx' (k l : ι) (hkl : k ≠ l) : 0 ≤ T.weights.x k l := neg_nonneg.mpr (hx k l hkl)
  obtain ⟨hlt, _⟩ := T.weights.pair_comparison hP hp hx' (hsub (by simp))
    (hsub (by simp)) hij ha hb hi hr
  exact ⟨I, hc, (T.internalAngle_eq I).trans_lt hlt⟩

end PachSelection.FacetSimplex

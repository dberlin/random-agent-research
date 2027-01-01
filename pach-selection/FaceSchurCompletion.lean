module

public import FaceSchurSimplex

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Spherical Real Finset MeasureTheory
variable {n m q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "τ" => Fin (m+2)

def residualLabels {I : Finset ι} (e : τ ≃ ↥(Iᶜ : Finset ι)) : τ ↪ ι :=
  ⟨fun i => e i,fun _ _ he => e.injective (Subtype.ext he)⟩

lemma residual_chance {I : Finset ι} (e : τ ≃ ↥(Iᶜ : Finset ι)) (U : FacetSimplex m)
    {p : τ → ℝ} (hp : ∀ i, 0 < p i)
    (hg : Spherical.gram (fun i => p i • T.projected I (T.u (e i))) = U.weights.covariance)
    (J : Finset τ) (hc : J.card < m+2) :
    chance (J.map (residualLabels e)) (fun i => T.projected I (T.u i)) = U.internalAngle J := by
  rw [U.internalAngle_eq,FacetWeights.angle,← chance_eq J (U.gram_positive J hc) hg]
  unfold chance
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [Spherical.mask,prod_map,Spherical.mask]
  refine prod_congr rfl fun i _ => ?_
  change (if 0 < T.projected I (T.u (e i)) ⬝ᵥ x then (1:ℝ) else 0) =
    if 0 < (p i • T.projected I (T.u (e i))) ⬝ᵥ x then 1 else 0
  simp only [smul_dotProduct,smul_eq_mul,mul_pos_iff_of_pos_left (hp i)]

/-- The completion simplex is obtained geometrically before the lower-rank
comparison is invoked. No extra feasibility hypothesis on the Schur block. -/
theorem schur_completion (hqn : q ≤ n) (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    (I : Finset ι) (hi : I.card ≤ q) :
    ∃ U : FacetSimplex (n-I.card), (∀ i j, i ≠ j → U.dihedral i j ≤ π/2) ∧
      T.minimumAngle hqn ≤ probability I T.weights.covariance *
        U.minimumAngle (Nat.sub_le_sub_right hqn I.card) := by
  have hn (i j) (h : i ≠ j) : T.u i ⬝ᵥ T.u j ≤ 0 := (T.dihedral_nonobtuse i j).mp (hd i j h)
  let e : Fin (n-I.card+2) ≃ ↥(Iᶜ : Finset ι) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin]; omega)
  obtain ⟨U,hu,p,hp,hg⟩ := T.schur_simplex (hi.trans hqn) e hn
  obtain ⟨J,hj,hmin⟩ := U.minimum_attained (Nat.sub_le_sub_right hqn I.card)
  let K := J.map (residualLabels e)
  have hdis : Disjoint I K := by
    refine disjoint_right.mpr fun j hj' => ?_
    obtain ⟨k,_,rfl⟩ := mem_map.mp hj'
    exact mem_compl.mp (e k).property
  have hc : (I ∪ K).card = q := by
    rw [card_union_of_disjoint hdis,show K.card = J.card by unfold K; rw [card_map],hj]
    omega
  have ht := T.schur_probability (by omega : (I ∪ K).card < n+2) hdis hn
  rw [show chance K (fun i => T.projected I (T.u i)) = U.internalAngle J from
    T.residual_chance e U hp hg J (by omega),hmin] at ht
  have hm := T.minimum_le hqn hc
  rw [T.internalAngle_eq] at hm
  exact ⟨U,hu,hm.trans ht⟩

end PachSelection.FacetSimplex

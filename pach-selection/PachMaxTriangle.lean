module

public import PachTripleDeficit

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- The deficit is attained at an actual triple of distinct normals. -/
lemma triple_deficit_attained (hP : Plackett ι) (hn : 3 ≤ n) :
    ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T.tripleDeficit hn =
      arcsin (T.weights.x i j)+arcsin (T.weights.x i k)+arcsin (T.weights.x j k)-3*arcsin (s n) := by
  obtain ⟨I,hc,he⟩ := T.minimum_attained hn
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hc
  refine ⟨i,j,k,hij,hik,hjk,?_⟩
  obtain ⟨U,hU⟩ := regular_exists n
  have hp : Positive {i,j,k} (regular n) := by
    rw [show regular n = U.weights.covariance by funext p q; rw [U.gram,U.normals_of_regular hU]]
    exact U.gram_positive _ (by omega)
  have h₁ := Orthant.triple_identity hP hij hik.symm hjk.symm hp (by simp [regular]) regular_symm
  have h₂ := Orthant.triple_identity hP hij hik.symm hjk.symm (T.gram_positive _ (by omega))
    (by simp [covariance]) T.weights.covariance_symm
  rw [tripleDeficit,← he,T.internalAngle_eq,angle,benchmark_eq hn hc,regularAngle]
  simp only [regular,covariance,ite_eq_right hij,ite_eq_right hik,ite_eq_right hjk,arcsin_neg] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- A triangle attaining the common upper bound on all three edges
identifies the minimum actual angle exactly. -/
theorem triple_deficit_eq (hP : Plackett ι) (hn : 3 ≤ n) {a : ℝ}
    (hu : ∀ i j, i ≠ j → -(T.u i ⬝ᵥ T.u j) ≤ a)
    (ha : ∃ i j k : ι, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      T.u i ⬝ᵥ T.u j = -a ∧ T.u i ⬝ᵥ T.u k = -a ∧ T.u j ⬝ᵥ T.u k = -a) :
    T.tripleDeficit hn = 3*(arcsin a-arcsin (s n)) := by
  have hx (i j : ι) (h : i ≠ j) : T.weights.x i j = -(T.u i ⬝ᵥ T.u j) := by
    rw [← T.gram,covariance,ite_eq_right h,neg_neg]
  apply le_antisymm
  · have h (i j : ι) (hij : i ≠ j) : arcsin (T.weights.x i j) ≤ arcsin a := by
      rw [hx i j hij]
      exact arcsin_le_arcsin (hu i j hij)
    obtain ⟨i,j,k,hij,hik,hjk,he⟩ := T.triple_deficit_attained hP hn
    linarith only [he,h i j hij,h i k hik,h j k hjk]
  · obtain ⟨i,j,k,hij,hik,hjk,h₁,h₂,h₃⟩ := ha
    have h := T.triple_deficit_ge hP hn hij hik.symm hjk.symm
    rw [hx i j hij,hx i k hik,hx j k hjk,h₁,h₂,h₃,neg_neg] at h
    linarith only [h]

end PachSelection.FacetSimplex

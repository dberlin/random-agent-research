module

public import ArcLoss
public import PachTripleSharp

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights Finset
variable {n : ℕ} (T : FacetSimplex n)

lemma loss_at_triangle (hn : 3 ≤ n) {a : ℝ}
    (cap : ∀ i j, i ≠ j → -(T.u i ⬝ᵥ T.u j) ≤ a)
    (tight : ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T.u i ⬝ᵥ T.u j = -a ∧
      T.u i ⬝ᵥ T.u k = -a ∧ T.u j ⬝ᵥ T.u k = -a) :
    T.tripleDeficit hn = 3*(arcsin a-arcsin (s n)) := by
  have e {i j} (ne : i ≠ j) : T.weights.x i j = -(T.u i ⬝ᵥ T.u j) := by
    rw [← T.gram,covariance,ite_eq_right ne,neg_neg]
  apply (T.worst_loss hn).unique
  constructor
  · obtain ⟨i,j,k,ij,ik,jk,x,y,z⟩ := tight
    refine ⟨i,j,k,ij,ik,jk,?_⟩
    rw [edgeLoss,e ij,e ik,e jk,x,y,z,neg_neg]
    ring
  · rintro _ ⟨i,j,k,ij,ik,jk,rfl⟩
    rw [edgeLoss,e ij,e ik,e jk]
    linarith only [arcsin_le_arcsin (cap i j ij),arcsin_le_arcsin (cap i k ik),arcsin_le_arcsin (cap j k jk)]

namespace Split

lemma tilted_loss (hn : 2 ≤ n) (reg : T.Regular) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hu : c^2+t^2 = 1) (h : 2*t^2 = s (n+1)) :
    (simplex T hc ht hu).tripleDeficit (by omega) = 3*(arcsin (s n)-arcsin (s (n+1))) := by
  apply loss_at_triangle _ _ (tilted_bound T reg hc hu h)
  obtain ⟨I,_,hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n+1))))
    (show 3 ≤ (univ : Finset (Fin (n+1))).card by simp; omega)
  obtain ⟨i,j,k,hij,hik,hjk,_⟩ := card_eq_three.mp hI
  have ne {a b : Fin (n+1)} (hab : a ≠ b) : a.succ.succ ≠ b.succ.succ := fun he =>
    hab (Fin.succ_injective _ (Fin.succ_injective _ he))
  exact ⟨i.succ.succ,j.succ.succ,k.succ.succ,ne hij,ne hik,ne hjk,
    unchanged T reg hij,unchanged T reg hik,unchanged T reg hjk⟩

end Split
end PachSelection.FacetSimplex

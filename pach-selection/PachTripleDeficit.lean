module

public import PachLargeTriangle
public import PachAngleMinimum

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real Finset

lemma triple_identity {ι : Type} [DecidableEq ι] {i j k : ι} (hP : Plackett ι)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {A : ArrayOn ι}
    (hp : Positive {i,j,k} A) (hd : ∀ p, A p p = 1) (hs : ∀ p q, A p q = A q p) :
    π*(8*probability {i,j,k} A - 1) = 2*(arcsin (A i j)+arcsin (A i k)+arcsin (A j k)) := by
  have hc : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hki.symm,hkj.symm]
  have he := triple hP hp hc (fun i _ => hd i)
  have hf (p q : ι) (h : p ≠ q) : arcsin (A p q - diag A p q) = arcsin (A p q) := by simp [diag,h]
  have hz (p : ι) : arcsin (A p p - diag A p p) = 0 := by simp [diag]
  rw [ratio,hc] at he
  simp only [sum_insert (show i ∉ ({j,k} : Finset ι) by simp [hij,hki.symm]),
    sum_insert (show j ∉ ({k} : Finset ι) by simp [hkj.symm]),sum_singleton,
    hf i j hij,hf j i hij.symm,hf i k hki.symm,hf k i hki,hf j k hkj.symm,hf k j hkj,
    hz] at he
  rw [hs j i,hs k i,hs k j] at he
  linarith only [he]

end PachSelection.Orthant

namespace PachSelection.FacetSimplex
open Real Finset Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma normal_range (hn : 1 ≤ n) {i j : ι} (hij : i ≠ j) : -1 < T.weights.x i j ∧ T.weights.x i j < 1 := by
  have hc : ({i,j} : Finset ι).card = 2 := by simp [hij]
  have hd := positive_pair_det (T.gram_positive {i,j} (by omega)) (i := i) (j := j)
    (by simp) (by simp) hij
  simp only [pairDet,covariance,ite_true,ite_eq_right hij,neg_sq] at hd
  constructor <;> nlinarith

/-- The normalized global stability deficit of Theorem 11. -/
def tripleDeficit (hn : 3 ≤ n) := 4*π*(benchmark hn - T.minimumAngle hn)

lemma triple_deficit_ge (hP : Plackett ι) (hn : 3 ≤ n) {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    arcsin (T.weights.x i j)+arcsin (T.weights.x i k)+arcsin (T.weights.x j k)-3*arcsin (s n)
      ≤ T.tripleDeficit hn := by
  have hc : ({i,j,k} : Finset ι).card = 3 := by simp [hij,hki.symm,hkj.symm]
  obtain ⟨U,hU⟩ := regular_exists n
  have hp : Positive {i,j,k} (regular n) := by
    rw [show regular n = U.weights.covariance by funext p q; rw [U.gram,U.normals_of_regular hU]]
    exact U.gram_positive _ (by omega)
  have h₁ := Orthant.triple_identity hP hij hki hkj hp (by simp [regular]) regular_symm
  have h₂ := Orthant.triple_identity hP hij hki hkj (T.gram_positive _ (by omega))
    (by simp [covariance]) T.weights.covariance_symm
  have hmin := T.minimum_le hn hc
  rw [T.internalAngle_eq,angle] at hmin
  rw [tripleDeficit,benchmark_eq hn hc,regularAngle]
  simp only [regular,covariance,ite_eq_right hij,ite_eq_right hki.symm,ite_eq_right hkj.symm,
    arcsin_neg] at h₁ h₂ hmin ⊢
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hmin pi_pos.le]

end PachSelection.FacetSimplex

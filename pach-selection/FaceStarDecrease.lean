module

public import FaceStarResidual
public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Finset Real Spherical FacetSimplex Matrix

variable {ι : Type} [DecidableEq ι] {i j k l : ι}

lemma compare_quad {A B : ArrayOn ι} (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (h₁ : A i i = B i i) (h₂ : A j j = B j j) (h₃ : A k k = B k k) (h₄ : A l l = B l l)
    (h₁₂ : A i j ≤ B i j) (h₁₃ : A i k ≤ B i k) (h₁₄ : A i l ≤ B i l)
    (h₂₃ : A j k ≤ B j k) (h₂₄ : A j l ≤ B j l) (h₃₄ : A k l ≤ B k l) :
    (∀ r ∈ ({i,j,k,l} : Finset ι), A r r = B r r) ∧
    ∀ r ∈ ({i,j,k,l} : Finset ι), ∀ s ∈ ({i,j,k,l} : Finset ι), A r s ≤ B r s := by
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  have hi := h₁.le
  have hj := h₂.le
  have hk := h₃.le
  have hl := h₄.le
  rintro _ (rfl|rfl|rfl|rfl) _ (rfl|rfl|rfl|rfl) <;> first | assumption | (rw [ha,hb]; assumption)

namespace Axes
variable {P : Model} (A : Axes P)

def shift (x y z : ℝ) := (-P.M) • A.projection x y z

def noise (x y z : ℝ) := √(1-P.M^2*P.q x y z)

lemma shift_norm (x y z : ℝ) : A.shift x y z ⬝ᵥ A.shift x y z = P.M^2*P.q x y z := by
  rw [shift,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,A.projection_norm]; ring

lemma entries (h : Distinct i j k l) {x y z : ℝ} (hq : P.M^2*P.q x y z < 0.465) :
    let B := Spherical.gram (A.extRows i j l (A.shift x y z) (noise (P := P) x y z))
    B i i = 1 ∧ B j j = 1 ∧ B k k = 1 ∧ B l l = 1 ∧
    B i j = -P.M ∧ B i k = -P.w ∧ B i l = -(P.M*x) ∧
    B j k = P.w ∧ B j l = -(P.M*y) ∧ B k l = -(P.M*z) := by
  obtain ⟨h₁,h₂,h₃⟩ := A.triple_eq h
  obtain ⟨hx,hy,hz⟩ := A.coordinates x y z
  have hi : A.first ⬝ᵥ A.shift x y z = -(P.M*x) := by rw [shift,dotProduct_smul,smul_eq_mul,hx,neg_mul]
  have hj : A.second ⬝ᵥ A.shift x y z = -(P.M*y) := by rw [shift,dotProduct_smul,smul_eq_mul,hy,neg_mul]
  have hk : A.third ⬝ᵥ A.shift x y z = -(P.M*z) := by rw [shift,dotProduct_smul,smul_eq_mul,hz,neg_mul]
  have hd : noise (P := P) x y z*noise (P := P) x y z+A.shift x y z ⬝ᵥ A.shift x y z = 1 := by
    rw [← sq,noise,Real.sq_sqrt (by linarith only [hq]),A.shift_norm,sub_add_cancel]
  simp only [Spherical.gram,extRows,ite_true,ite_eq_right h.li.symm,ite_eq_right h.lj.symm,
    ite_eq_right h.lk.symm,h₁,h₂,h₃,cons_dot,zero_mul,zero_add,A.first_unit,A.second_unit,A.third_unit,
    hd,A.pair₁₂,A.pair₁₃,hi,A.pair₂₃,hj,hk,and_self]

end Axes
end PachSelection.Orthant.Star

namespace PachSelection.FacetSimplex
open Finset Real Orthant Orthant.Star FacetWeights Spherical
variable {n : ℕ} (T : FacetSimplex n)

lemma angle_model {i j k l : Fin (n+2)} (h : Distinct i j k l) (hn : 4 < n+2)
    {P : Star.Model} (A : Axes P) {x y z : ℝ} (hq : P.M^2*P.q x y z < 0.465)
    (h₁ : T.weights.x i j = P.M) (h₂ : T.weights.x i k = P.w) (h₃ : |T.weights.x j k| ≤ P.w)
    (hx : P.M*x ≤ T.weights.x i l) (hy : P.M*y ≤ T.weights.x j l) (hz : P.M*z ≤ T.weights.x k l) :
    T.weights.angle {i,j,k,l} ≤ independentCut {i,j,k} (A.triple i j) (A.shift x y z) (Axes.noise (P := P) x y z) := by
  let v := A.shift x y z
  let d := Axes.noise (P := P) x y z
  let u := A.extRows i j l v d
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith only [hq])
  have hp := positive_of_solve (A.ext_solve h v hd)
  obtain ⟨hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ := A.entries h hq
  have hc := T.gram_positive {i,j,k,l} (by rw [h.card]; exact hn)
  have hs (a b : Fin (n+2)) : Spherical.gram u a b = Spherical.gram u b a := dotProduct_comm _ _
  have he (a : Fin (n+2)) : T.weights.covariance a a = 1 := by simp [covariance]
  have hpair (a b : Fin (n+2)) (hab : b ≠ a) : T.weights.covariance a b = -T.weights.x a b := ite_eq_right hab.symm
  obtain ⟨heq,hle⟩ := compare_quad T.weights.covariance_symm hs ((he i).trans hi.symm) ((he j).trans hj.symm)
    ((he k).trans hk.symm) ((he l).trans hl.symm)
    (((hpair i j h.ij.symm).trans (congrArg Neg.neg h₁)).trans hij.symm).le
    (((hpair i k h.ki).trans (congrArg Neg.neg h₂)).trans hik.symm).le
    ((hpair i l h.li).trans_le ((neg_le_neg hx).trans_eq hil.symm))
    ((hpair j k h.kj).trans_le (((neg_le_abs _).trans h₃).trans_eq hjk.symm))
    ((hpair j l h.lj).trans_le ((neg_le_neg hy).trans_eq hjl.symm))
    ((hpair k l h.lk).trans_le ((neg_le_neg hz).trans_eq hkl.symm))
  exact (probability_mono (plackett _) hc hp heq hle).trans_eq ((chance_eq _ hp rfl).symm.trans (A.chance_ext h v d))

end PachSelection.FacetSimplex

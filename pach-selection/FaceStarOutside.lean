module

public import FaceStarGradient
public import FaceStarCap
public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Orthant.Star FacetWeights Finset

variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma outside_star {i j k : ι} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {P : Model} (hg : Gradient P) (hm : P.M = T.weights.M) :
    ∃ l ∉ ({i,j,k} : Finset ι), 0 < P.a*T.weights.x i l+P.b*T.weights.x j l+P.c*T.weights.x k l := by
  let F := T.weights
  let d := P.a • T.u i + P.b • T.u j + P.c • T.u k
  have dot (r : ι) : T.u r ⬝ᵥ d = P.a*F.covariance r i+P.b*F.covariance r j+P.c*F.covariance r k := by
    simp only [d,dotProduct_add,dotProduct_smul,smul_eq_mul,T.gram,F]
  have hd (r : ι) (hr : r ∈ ({i,j,k} : Finset ι)) : T.u r ⬝ᵥ -d < 0 := by
    rw [dotProduct_neg,dot,neg_lt_zero]
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with hr|hr|hr <;> subst r
    · simp only [covariance,ite_true,ite_eq_right hij,ite_eq_right hki.symm]
      have h₁ : F.x i j ≤ P.M := (edge_le _ hij).trans_eq hm.symm
      have h₂ : F.x i k ≤ P.M := (edge_le _ hki.symm).trans_eq hm.symm
      linarith only [hg.first,mul_le_mul_of_nonneg_left h₁ hg.b.le,mul_le_mul_of_nonneg_left h₂ hg.c.le]
    · simp only [covariance,ite_true,ite_eq_right hij.symm,ite_eq_right hkj.symm]
      have h₁ : F.x j i ≤ P.M := (edge_le _ hij.symm).trans_eq hm.symm
      have h₂ : F.x j k ≤ P.M := (edge_le _ hkj.symm).trans_eq hm.symm
      linarith only [hg.second,mul_le_mul_of_nonneg_left h₁ hg.a.le,mul_le_mul_of_nonneg_left h₂ hg.c.le]
    simp only [covariance,ite_true,ite_eq_right hki,ite_eq_right hkj]
    have h₁ : F.x k i ≤ P.M := (edge_le _ hki).trans_eq hm.symm
    have h₂ : F.x k j ≤ P.M := (edge_le _ hkj).trans_eq hm.symm
    linarith only [hg.third,mul_le_mul_of_nonneg_left h₁ hg.a.le,mul_le_mul_of_nonneg_left h₂ hg.b.le]
  obtain ⟨l,hl,hl'⟩ := T.separating_facet {i,j,k} (by simp) (-d) hd
  refine ⟨l,hl,?_⟩
  simp only [mem_insert,mem_singleton,not_or] at hl
  rw [dotProduct_neg,dot] at hl'
  simp only [covariance,ite_eq_right hl.1,ite_eq_right hl.2.1,ite_eq_right hl.2.2,
    F.symm l i,F.symm l j,F.symm l k] at hl'
  change 0 < P.a*F.x i l+P.b*F.x j l+P.c*F.x k l
  linarith only [hl']

end PachSelection.FacetSimplex

namespace PachSelection.Orthant.Star

lemma balance_outside {P : Model} (hg : Gradient P) (hm : 0 < P.M)
    {a b c : ℝ} (ha : a ≤ P.M) (hb : b ≤ P.M) (hc : c ≤ P.M)
    (h : 0 < P.a*a+P.b*b+P.c*c) :
    ∃ x y z : ℝ, P.M*x ≤ a ∧ P.M*y ≤ b ∧ P.M*z ≤ c ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
      P.a*x+P.b*y+P.c*z = 0 := by
  let d := -(P.b*b+P.c*c)/P.a
  have hd : d ≤ a := (div_le_iff₀ hg.a).mpr (by linarith only [h])
  refine ⟨d/P.M,b/P.M,c/P.M,?_,?_,?_,(div_le_one hm).mpr (hd.trans ha),
    (div_le_one hm).mpr hb,(div_le_one hm).mpr hc,?_⟩
  · rwa [mul_div_cancel₀ _ hm.ne']
  · rw [mul_div_cancel₀ _ hm.ne']
  · rw [mul_div_cancel₀ _ hm.ne']
  have he : P.a*d = -(P.b*b+P.c*c) := mul_div_cancel₀ _ hg.a.ne'
  rw [← mul_div_assoc P.a d P.M,← mul_div_assoc P.b b P.M,← mul_div_assoc P.c c P.M,
    ← add_div,← add_div,he]
  ring

end PachSelection.Orthant.Star

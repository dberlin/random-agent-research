module

public import FaceStarFrame
public import FaceCutFrame

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real FacetSimplex Matrix

/-- A Euclidean factor of the model triple. -/
structure Axes (P : Model) where
  a : ℝ
  b : ℝ
  d : ℝ
  ha : 0 < a
  hb : 0 < b
  hd : 0 < d
  sa : a^2 = (1-P.M)/2
  sb : b^2 = (1+P.M)/2
  sd : d^2 = P.den

variable {P : Model}

lemma exists_axes (h₀ : 0 ≤ P.w) (h₁ : P.w ≤ P.M) (h₂ : P.M ≤ 0.374) : Nonempty (Axes P) := by
  have hp := h₀.trans h₁
  have ha : 0 < (1-P.M)/2 := by linarith only [h₂]
  have hb : 0 < (1+P.M)/2 := by positivity
  have hd : 0 < P.den := by
    unfold Model.den
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < 1+P.M)]
    nlinarith only [pow_le_pow_left₀ h₀ (h₁.trans h₂) 2,hp]
  exact ⟨⟨_,_,_,sqrt_pos.mpr ha,sqrt_pos.mpr hb,sqrt_pos.mpr hd,sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hd.le⟩⟩

namespace Axes
variable (A : Axes P)

def first : ThreeVec := ![A.a,A.b,0]
def second : ThreeVec := ![A.a,-A.b,0]
def third : ThreeVec := ![0,-P.w/A.b,A.d]

def projection (x y z : ℝ) : ThreeVec :=
  ![(x+y)/(2*A.a),(x-y)/(2*A.b),(z+P.w*(x-y)/(1+P.M))/A.d]

lemma first_unit : A.first ⬝ᵥ A.first = 1 := by
  simp [first,dotProduct,Fin.sum_univ_succ]
  linarith only [A.sa,A.sb]

lemma second_unit : A.second ⬝ᵥ A.second = 1 := by
  simp [second,dotProduct,Fin.sum_univ_succ]
  linarith only [A.sa,A.sb]

lemma third_unit : A.third ⬝ᵥ A.third = 1 := by
  have hb := A.hb
  have hd := A.sd
  unfold Model.den at hd
  rw [show 1+P.M = 2*A.b^2 by linarith only [A.sb]] at hd
  simp [third,dotProduct,Fin.sum_univ_succ]
  field_simp at hd ⊢
  linarith only [hd]

lemma pair₁₂ : A.first ⬝ᵥ A.second = -P.M := by
  simp [first,second,dotProduct,Fin.sum_univ_succ]
  linarith only [A.sa,A.sb]

lemma pair₁₃ : A.first ⬝ᵥ A.third = -P.w := by
  simp [first,third,dotProduct,Fin.sum_univ_succ,mul_div_cancel₀ _ A.hb.ne']

lemma pair₂₃ : A.second ⬝ᵥ A.third = P.w := by
  simp [second,third,dotProduct,Fin.sum_univ_succ,mul_div_cancel₀ _ A.hb.ne']

lemma coordinates (x y z : ℝ) :
    A.first ⬝ᵥ A.projection x y z = x ∧ A.second ⬝ᵥ A.projection x y z = y ∧
    A.third ⬝ᵥ A.projection x y z = z := by
  have ha := A.ha
  have hb := A.hb
  have hd := A.hd
  simp [first,second,third,projection,dotProduct,Fin.sum_univ_succ]
  rw [show 1+P.M = 2*A.b^2 by linarith only [A.sb]]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  field_simp; ring

lemma projection_norm (x y z : ℝ) : A.projection x y z ⬝ᵥ A.projection x y z = P.q x y z := by
  have ha := A.ha
  have hb := A.hb
  have hd := A.hd
  simp only [projection,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero]
  unfold Model.q
  rw [show 1-P.M = 2*A.a^2 by linarith only [A.sa],show 1+P.M = 2*A.b^2 by linarith only [A.sb],← A.sd]
  field_simp; ring

end Axes
end PachSelection.Orthant.Star

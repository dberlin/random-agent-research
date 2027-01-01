module

public import FaceRegularIteration

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.HalfNormal
open Real Finset Matrix Flux
variable {κ : Type} [Fintype κ] [DecidableEq κ] {h d : ℝ}

def regularBlock (κ : Type) [DecidableEq κ] (d : ℝ) : Matrix κ κ ℝ :=
  1-Matrix.of (fun _ _ => 1/d)

def precision (κ : Type) [DecidableEq κ] (h : ℝ) : Matrix κ κ ℝ :=
  1+Matrix.of (fun _ _ => 1/h)

lemma block_det (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℝ) :
    (regularBlock κ d).det = 1-(Fintype.card κ:ℝ)/d := by
  let A := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let D := (1 : Matrix κ κ ℝ)
  let B := Matrix.of fun (_ : Fin 1) (_ : κ) => (1:ℝ)
  let C := Matrix.of fun (_ : κ) (_ : Fin 1) => 1/d
  have he : D-C*B = regularBlock κ d := by ext i j; simp [regularBlock,D,C,B,Matrix.mul_apply]
  have he' : (A-B*C).det = 1-(Fintype.card κ:ℝ)/d := by
    rw [det_fin_one]
    simp [A,B,C,Matrix.mul_apply,div_eq_mul_inv]
  rw [← he]
  exact (Matrix.det_one_sub_mul_comm C B).trans he'

lemma block_inverse (hh : 0 < h) (hd : 0 < d) (he : h+(Fintype.card κ:ℝ) = d) :
    (regularBlock κ d)⁻¹ = precision κ h := by
  apply Matrix.inv_eq_right_inv
  let U := Matrix.of fun (_ _ : κ) => 1/d
  let V := Matrix.of fun (_ _ : κ) => 1/h
  have hv : U*V = V-U := by
    ext i j
    simp only [U,V,Matrix.mul_apply,Matrix.of_apply,sum_const,card_univ,nsmul_eq_mul,Matrix.sub_apply]
    field_simp
    linarith only [he]
  change (1-U)*(1+V) = 1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hv]
  abel

lemma precision_energy (x : κ → ℝ) (h : ℝ) :
    quad (precision κ h) x = quad 1 x+(∑ i, x i)^2/h := by
  rw [precision,quad,Matrix.add_mulVec,dotProduct_add,quad]
  congr 1
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,← mul_sum,← sum_mul]
  ring

lemma precision_weight (h : ℝ) (x : κ → ℝ) : mask true x*bell (precision κ h) x = weighted h x := by
  rw [weighted,radialWeight,mul_assoc,bell,bell,tilt,← exp_add,precision_energy]
  congr 2
  ring

end PachSelection.Orthant.HalfNormal

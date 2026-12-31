module

public import PlackettEnvelope

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter MeasureTheory
variable {κ : Type} [Fintype κ] {P : Matrix κ κ ℝ}

def gradient (P : Matrix κ κ ℝ) (j : κ) (x : κ → ℝ) := -(P *ᵥ x) j * bell P x

def mixed (P : Matrix κ κ ℝ) (i j : κ) (x : κ → ℝ) :=
  ((P *ᵥ x) i * (P *ᵥ x) j - P j i) * bell P x

omit [Fintype κ] in
lemma symmetry (hp : P.PosDef) : Pᵀ = P := by
  simpa using (show Pᴴ = P from hp.isHermitian)

lemma score_eq (hp : P.PosDef) (H : Matrix κ κ ℝ) (x : κ → ℝ) :
    quad (P * H * P) x = quad H (P *ᵥ x) := by
  rw [quad,← mulVec_mulVec,← mulVec_mulVec]
  have h := dotProduct_transpose_mulVec P x (H *ᵥ P *ᵥ x)
  rw [symmetry hp,dotProduct_comm (H *ᵥ P *ᵥ x)] at h
  exact h

lemma mixed_integrable (hp : P.PosDef) (i j : κ) : Integrable (mixed P i j) := by
  classical
  have entry (y : κ → ℝ) : quad (Matrix.single i j 1) y = y i * y j := by
    rw [quad,Matrix.single_mulVec,one_mul]
    change y ⬝ᵥ Pi.single i (y j) = y i * y j
    rw [dotProduct_single]
  have h := (score_integrable hp (P * Matrix.single i j 1 * P)).sub
    ((bell_integrable hp).const_mul (P j i))
  simp only [score_eq hp,entry] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  rw [Pi.sub_apply,mixed,sub_mul]

variable [DecidableEq κ]
def line (x : κ → ℝ) (i : κ) (s : ℝ) := x + s • Pi.single i 1

lemma component (P : Matrix κ κ ℝ) (x : κ → ℝ) (i j : κ) (s : ℝ) :
    (P *ᵥ line x i s) j = (P *ᵥ x) j + s * P j i := by
  rw [line,mulVec_add,mulVec_smul,mulVec_single_one]; rfl

lemma line_quad (hp : P.PosDef) (x : κ → ℝ) (i : κ) (s : ℝ) :
    quad P (line x i s) = quad P x + 2*s*(P *ᵥ x) i + s^2*P i i := by
  have h := dotProduct_transpose_mulVec P x (Pi.single i 1)
  rw [symmetry hp,single_one_dotProduct] at h
  rw [quad,line,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_smul,h,smul_dotProduct,single_one_dotProduct,smul_dotProduct,dotProduct_smul,
    single_one_dotProduct,mulVec_single_one]
  simp only [smul_eq_mul,col_apply,quad]
  ring

lemma first (hp : P.PosDef) (x : κ → ℝ) (i : κ) (s : ℝ) :
    HasDerivAt (fun u => bell P (line x i u)) (gradient P i (line x i s)) s := by
  have h := (((hasDerivAt_const s (quad P x)).add
    (((hasDerivAt_id' s).const_mul 2).mul_const ((P *ᵥ x) i))).add
    (((hasDerivAt_id' s).pow 2).mul_const (P i i))).neg.div_const 2
  simp only [gradient,bell,line_quad hp,component]
  refine h.exp.congr_deriv ?_
  simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply]
  ring

lemma second (hp : P.PosDef) (x : κ → ℝ) (i j : κ) (s : ℝ) :
    HasDerivAt (fun u => gradient P j (line x i u)) (mixed P i j (line x i s)) s := by
  have h : HasDerivAt (fun u => (P *ᵥ line x i u) j) (P j i) s := by
    simp only [component]
    simpa using ((hasDerivAt_id' s).mul_const (P j i)).const_add ((P *ᵥ x) j)
  refine (h.neg.mul (first hp x i s)).congr_deriv ?_
  change -(P j i) * bell P (line x i s) + (-(P *ᵥ line x i s) j) *
    gradient P i (line x i s) = mixed P i j (line x i s)
  unfold mixed gradient
  ring

end PachSelection.Orthant.Flux

module

public import PachGaussianIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real Filter
open scoped Matrix.Norms.Operator Topology
variable {κ : Type} [Fintype κ]

def quad (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)

def bell (P : Matrix κ κ ℝ) (x : κ → ℝ) : ℝ := exp (-quad P x/2)

lemma quad_smul (P : Matrix κ κ ℝ) (r : ℝ) (x : κ → ℝ) :
    quad P (r • x) = r^2 * quad P x := by
  rw [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq,quad]

lemma quad_cont : Continuous (fun p : Matrix κ κ ℝ × (κ → ℝ) => quad p.1 p.2) := by
  unfold quad mulVec dotProduct
  fun_prop

lemma bell_cont (P : Matrix κ κ ℝ) : Continuous (bell P) := by
  have h : Continuous (quad P) := quad_cont.comp (continuous_const.prodMk continuous_id)
  exact (h.neg.div_const _).rexp

private def atPoint (x : κ → ℝ) : Matrix κ κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun P => quad P x
    map_add' := fun A B => by simp only [quad,Matrix.add_mulVec,dotProduct_add]
    map_smul' := fun r A => by simp only [quad,Matrix.smul_mulVec,dotProduct_smul,RingHom.id_apply] }

variable [DecidableEq κ] {A : ℝ → Matrix κ κ ℝ} {H : Matrix κ κ ℝ} {t : ℝ}

lemma inverse_deriv (h : HasDerivAt A H t) (u : IsUnit (A t)) :
    HasDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * H * (A t)⁻¹)) t := by
  have hinv := (hasFDerivAt_ringInverse (𝕜:=ℝ) u.unit).comp_hasDerivAt t h
  simp only [Function.comp_def,_root_.neg_apply,ContinuousLinearMap.mulLeftRight_apply,
    ← Ring.inverse_unit] at hinv
  simp only [nonsing_inv_eq_ringInverse]
  exact hinv

/-- In particular no one-sided convention is needed at a positive
    endpoint: the path is differentiated in the open set of units. -/
lemma bell_deriv (h : HasDerivAt A H t) (u : IsUnit (A t)) (x : κ → ℝ) :
    HasDerivAt (fun s => bell (A s)⁻¹ x)
      (quad ((A t)⁻¹ * H * (A t)⁻¹) x / 2 * bell (A t)⁻¹ x) t := by
  have hq : HasDerivAt (fun s => quad (A s)⁻¹ x) (-quad ((A t)⁻¹ * H * (A t)⁻¹) x) t := by
    have z := (atPoint x).hasFDerivAt.comp_hasDerivAt t (inverse_deriv h u)
    have eq (P : Matrix κ κ ℝ) : quad (-P) x = -quad P x := by
      rw [quad,Matrix.neg_mulVec,dotProduct_neg,quad]
    rw [← eq]
    exact z
  rw [mul_comm]
  have z := (hq.neg.div_const 2).exp
  rw [neg_neg] at z
  exact z

end PachSelection.Orthant.Flux

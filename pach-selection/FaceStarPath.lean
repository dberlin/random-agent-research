module

public import FaceStarStationary
public import FaceCutMean

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Real Spherical FacetSimplex Finset Matrix MeasureTheory Filter Topology

def residual (v : ThreeVec) (t : ℝ) := √(1-t^2*(v ⬝ᵥ v))
def gain (v : ThreeVec) (t : ℝ) := t/residual v t

lemma gain_deriv (v : ThreeVec) : HasDerivAt (gain v) 1 0 := by
  have h := ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (v ⬝ᵥ v)).const_sub 1).sqrt (by norm_num)
  refine ((hasDerivAt_id' (0:ℝ)).div h (by norm_num)).congr_deriv ?_
  norm_num

lemma residual_pos (v : ThreeVec) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < residual v t := by
  have hc : Continuous (residual v) := by unfold residual; fun_prop
  exact hc.continuousAt.eventually (Ioi_mem_nhds (by norm_num [residual] : 0 < residual v 0))

namespace Axes
variable {P : Model} (A : Axes P)

lemma cov_path {ι : Type} [DecidableEq ι] (i j l : ι) (v : ThreeVec) {d : ℝ}
    (hd : d*d+v ⬝ᵥ v = 1) {t : ℝ} (ht : 0 < residual v t) :
    segment (A.cov i j l 0 1) (A.cov i j l v d) t = A.cov i j l (t • v) (residual v t) := by
  have he : residual v t*residual v t+(t • v) ⬝ᵥ (t • v) = 1 := by
    have hp : 0 < 1-t^2*(v ⬝ᵥ v) := Real.sqrt_pos.mp ht
    rw [← sq,residual,Real.sq_sqrt hp.le,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  funext r s
  by_cases hrs : r = s
  · subst s; rw [segment,A.initial_diag,A.cov_diag hd,A.cov_diag he]; ring
  unfold segment cov Spherical.gram extRows
  by_cases hr : r = l <;> by_cases hs : s = l
  · exact (hrs (hr.trans hs.symm)).elim
  · simp [hr,hs,cons_dot,smul_dotProduct]
  · simp [hr,hs,cons_dot,dotProduct_smul]
  simp only [ite_eq_right hr,ite_eq_right hs,cons_dot,zero_mul,zero_add]; ring

lemma ratio_path {n : ℕ} {i j k l : Fin (n+2)} (h : Distinct i j k l) (v : ThreeVec) {d : ℝ}
    (hd : d*d+v ⬝ᵥ v = 1) {t : ℝ} (ht : 0 < residual v t) :
    ratio {i,j,k,l} (segment (A.cov i j l 0 1) (A.cov i j l v d) t) =
      16*independentCut {i,j,k} (A.triple i j) (t • v) (residual v t) := by
  have hp := positive_of_solve (A.ext_solve h (t • v) ht)
  rw [A.cov_path i j l v hd ht,ratio,h.card,cov,← chance_eq _ hp rfl,A.chance_ext h]
  norm_num

end Axes

lemma independent_cdf {n : ℕ} (I : Finset (Fin (n+2))) (u : Fin (n+2) → ThreeVec)
    (v : ThreeVec) (s : ℝ) {d : ℝ} (hd : 0 < d) :
    independentCut I u (s • v) d = chance I u -
      ∫ x, success (s/d*((-v) ⬝ᵥ x))*mask I u x ∂iid (Fin 3) := by
  rw [← cut_fubini I u (-v) (s/d),independentCut]
  refine integral_congr_ae (.of_forall fun t => ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : 0 < d*t+(s • v) ⬝ᵥ x ↔ s/d*((-v) ⬝ᵥ x) < t := by
    rw [smul_dotProduct,smul_eq_mul,neg_dotProduct,div_mul_eq_mul_div,div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith only [h]
  simp only [he]

end PachSelection.Orthant.Star

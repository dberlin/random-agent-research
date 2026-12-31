module

public import PachAngleVertices

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Matrix Filter Real
open scoped Topology
variable {n : ℕ}
local notation "ι" => Fin (n+2)
local notation "V" => Fin (n+1) → ℝ

def supportRows (v : ι → V) : Matrix ι ι ℝ := of fun j => Fin.cons 1 (v j)

private def columns (T : FacetSimplex n) : Matrix ι ι ℝ :=
  of fun j i => (Fin.cons (T.b i) (-T.u i) : ι → ℝ) j / T.height i

private lemma right_inverse (T : FacetSimplex n) : supportRows T.v * columns T = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ a, (Fin.cons 1 (T.v i) : ι → ℝ) a * ((Fin.cons (T.b j) (-T.u j) : ι → ℝ) a / T.height j)) = _
  simp only [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  change (Fin.cons 1 (T.v i) ⬝ᵥ Fin.cons (T.b j) (-T.u j)) * (T.height j)⁻¹ = _
  have hd : Fin.cons 1 (T.v i) ⬝ᵥ Fin.cons (T.b j) (-T.u j) =
      1 * T.b j + T.v i ⬝ᵥ (-T.u j) := by
    simp only [dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  rw [hd,one_mul,dotProduct_neg,dotProduct_comm,T.pairing,Matrix.one_apply]
  by_cases h : i = j
  · subst i
    simp [(T.height_pos j).ne']
  · simp [h,Ne.symm h]

private lemma inverse (T : FacetSimplex n) : (supportRows T.v)⁻¹ = columns T :=
  Matrix.inv_eq_right_inv (right_inverse T)

def supportRaw (v : ι → V) (i : ι) (a : Fin (n+1)) : ℝ := -(supportRows v)⁻¹ a.succ i

private lemma raw_eq (T : FacetSimplex n) (i : ι) :
    supportRaw T.v i = (T.height i)⁻¹ • T.u i := by
  funext a
  rw [supportRaw,inverse,columns,of_apply,Fin.cons_succ,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A coordinate formula on all tuples, continuous at nondegenerate
    simplices. Its values on singular tuples will not be used. -/
def supports (v : ι → V) (i : ι) : V := (√(supportRaw v i ⬝ᵥ supportRaw v i))⁻¹ • supportRaw v i

private lemma length (T : FacetSimplex n) (i : ι) :
    √(supportRaw T.v i ⬝ᵥ supportRaw T.v i) = (T.height i)⁻¹ := by
  rw [raw_eq,smul_dotProduct,dotProduct_smul,T.unit,smul_eq_mul,smul_eq_mul,mul_one,
    ← sq,sqrt_sq (inv_pos.mpr (T.height_pos i)).le]

lemma supports_eq (T : FacetSimplex n) : supports T.v = T.u := by
  funext i
  rw [supports,length,raw_eq,inv_inv,smul_smul,mul_inv_cancel₀ (T.height_pos i).ne',one_smul]

private lemma rows_cont : Continuous (supportRows (n:=n)) := by
  apply continuous_matrix
  intro i j
  cases j using Fin.cases
  · exact continuous_const
  · rename_i a
    simp only [supportRows,of_apply,Fin.cons_succ]
    exact (continuous_apply a).comp (continuous_apply i)

theorem supports_continuous (T : FacetSimplex n) : ContinuousAt supports T.v := by
  have nz : (supportRows T.v).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (right_inverse T)).ne_zero
  have hc : ContinuousAt Ring.inverse (supportRows T.v).det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ nz
  have hi : ContinuousAt (fun v => (supportRows v)⁻¹) T.v :=
    (continuousAt_matrix_inv _ hc).comp rows_cont.continuousAt
  refine continuousAt_pi.mpr fun i => ?_
  have hr : ContinuousAt (fun v => supportRaw v i) T.v := by
    refine continuousAt_pi.mpr fun a => ?_
    have entry : Continuous (fun A : Matrix ι ι ℝ => A a.succ i) :=
      continuous_id.matrix_elem a.succ i
    exact (entry.continuousAt.comp hi).neg
  have hd : Continuous (fun x : V => x ⬝ᵥ x) := by unfold dotProduct; fun_prop
  exact (((hd.continuousAt.comp hr).sqrt).inv₀ (by
    change √(supportRaw T.v i ⬝ᵥ supportRaw T.v i) ≠ 0
    rw [length]
    exact (inv_pos.mpr (T.height_pos i)).ne')).smul hr

end PachSelection.FacetSimplex

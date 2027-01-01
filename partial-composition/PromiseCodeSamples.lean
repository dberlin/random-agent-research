module

public import PromiseCodeCenter

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical
namespace Majority

/-- Divide away the four close samples before applying a coarse-grid
finite difference. The remaining costs are summable, not harmonic. -/
lemma peel (P : ℝ[X]) (a : ℝ) (ha : P.eval a = 0) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ t, P.eval t = (t-a)*Q.eval t := by
  obtain ⟨Q,e⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
  refine ⟨Q,?_,fun t => by rw [e,eval_mul,eval_sub,eval_X,eval_C]⟩
  by_cases z : Q = 0
  · simp [z]
  rw [e,natDegree_mul (X_sub_C_ne_zero _) z]
  exact Nat.le_add_left _ _

lemma four (P : ℝ[X]) (a : P.eval 1 = 0) (b : P.eval (-1) = 0)
    (c : P.eval 9 = 0) (d : P.eval (-9) = 0) :
    ∃ R : ℝ[X], R.natDegree ≤ P.natDegree ∧ ∀ t,
      P.eval t = (t^2-1)*(t^2-81)*R.eval t := by
  obtain ⟨U,du,u⟩ := peel P 1 a
  rw [u] at b c d
  obtain ⟨V,dv,v⟩ := peel U (-1) (by linarith only [b])
  rw [v] at c d
  obtain ⟨W,dw,w⟩ := peel V 9 (by linarith only [c])
  rw [w] at d
  obtain ⟨R,dr,r⟩ := peel W (-9) (by linarith only [d])
  refine ⟨R,dr.trans (dw.trans (dv.trans du)),?_⟩
  intro t
  rw [u,v,w,r]
  ring

lemma tail {A B t z y : ℝ} (ac : |A| ≤ 2) (bc : |B| ≤ 1) (big : 100 ≤ |t|)
    (small : |z| ≤ 3/2) (eq : t*z-(A+B*t^2) = (t^2-1)*(t^2-81)*y) :
    |y| * t^2 ≤ 4 := by
  have sq : 10000 ≤ t^2 := by nlinarith [sq_abs t]
  have v : |t*z-(A+B*t^2)| ≤ 2*t^2 := by
    apply (abs_sub _ _).trans
    apply (add_le_add le_rfl (abs_add_le _ _)).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    have x := mul_le_mul_of_nonneg_left small (abs_nonneg t)
    have a := mul_le_mul_of_nonneg_right bc (sq_nonneg t)
    nlinarith [sq_abs t]
  rw [eq,abs_mul,abs_of_pos (mul_pos (by linarith : 0 < t^2-1) (by linarith : 0 < t^2-81))] at v
  have w : t^2*t^2 ≤ 2*((t^2-1)*(t^2-81)) := by nlinarith
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < t^2)).mp
  linarith only [v,mul_le_mul_of_nonneg_right w (abs_nonneg y)]

lemma obstruction {h : ℕ} (hp : 2 ≤ h) (O : ℝ[X]) (deg : O.natDegree < h)
    (odd : ∀ t, O.eval (-t) = -O.eval t)
    (good : ∀ j : ℕ, 1 ≤ j → j ≤ 100*h → 1/2 ≤ O.eval (j:ℝ) ∧ O.eval (j:ℝ) ≤ 3/2) : False := by
  let A := (81*O.eval 1 - 9*O.eval 9)/80
  let B := (9*O.eval 9 - O.eval 1)/80
  have a := good 1 le_rfl (by omega)
  have b := good 9 (by omega) (by omega)
  norm_num at a b
  have low : 1/4 ≤ A := by unfold A; linarith
  have ac : |A| ≤ 2 := abs_le.mpr (by unfold A; constructor <;> linarith)
  have bc : |B| ≤ 1 := abs_le.mpr (by unfold B; constructor <;> linarith)
  let P := X*O-(C A+C B*X^2)
  have formula (t : ℝ) : P.eval t = t*O.eval t-(A+B*t^2) := by simp [P]
  have peven (t : ℝ) : P.eval (-t) = P.eval t := by rw [formula,formula,odd]; ring
  have u : P.eval 1 = 0 := by rw [formula]; unfold A B; ring
  have v : P.eval 9 = 0 := by rw [formula]; unfold A B; ring
  obtain ⟨R,dr,e⟩ := four P u ((peven _).trans u) v ((peven _).trans v)
  have dp : P.natDegree ≤ h := by
    apply (natDegree_sub_le _ _).trans
    apply max_le (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_C_mul_le _ _).trans (by simpa using hp)
  have c : |R.eval 0| ≤ 4/2500 := by
    apply center R ((dr.trans dp).trans_lt (by omega : h < 2*h))
    intro j hj jh
    have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
    have g := good (100*j) (by omega) (by omega)
    push_cast at g
    have small : |O.eval (100*(j:ℝ))| ≤ 3/2 := abs_le.mpr ⟨by linarith,g.2⟩
    have main (t : ℝ) (eq : |t| = 100*(j:ℝ)) (s : |O.eval t| ≤ 3/2) :
        |R.eval t| ≤ 1/((j:ℝ)^2*2500) := by
      have f := tail ac bc (by rw [eq]; linarith : 100 ≤ |t|) s
        ((formula t).symm.trans (e t))
      have square : t^2 = (100*(j:ℝ))^2 := by rw [← eq,sq_abs]
      rw [square] at f
      rw [le_div_iff₀ (by positivity)]
      linarith only [f]
    exact ⟨main _ (abs_of_nonneg (by positivity)) small,
      main _ (by rw [abs_neg,abs_of_nonneg (by positivity)]) (by rw [odd,abs_neg]; exact small)⟩
  have eq := (formula 0).symm.trans (e 0)
  linarith only [low,eq,(abs_le.mp c).1]

end Majority

end PartialComposition.Unbounded.PromiseCode

module

public import PachScaling

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp
open scoped InnerProductSpace
variable {d : ℕ} {Ω : Type*} [Fintype Ω] {q : Ω → ℝ} {X : Ω → Fin d → ℝ} {r : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def bary (q : Ω → ℝ) (X : Ω → Fin d → ℝ) := ∑ j, q j • X j

lemma bary_lift (q : Ω → ℝ) (X : Ω → Fin d → ℝ) :
    toLp 2 (bary q X) = ∑ j, q j • toLp 2 (X j) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  change e (∑ j, q j • X j) = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => map_smul e _ _

lemma bary_dom (nn : ∀ j, 0 ≤ q j) (total : ∑ j, q j ≤ 1) (X : Ω → Fin d → ℝ) :
    (frameMoment q X - vecMulVec (bary q X) (bary q X)).PosSemidef := by
  let y := bary q X
  have yy : (vecMulVec y y).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star y
  have pos := (frameMoment_psd nn (fun j => X j - y)).add (yy.smul (sub_nonneg.mpr total))
  suffices frameMoment q X - vecMulVec y y = frameMoment q (fun j => X j - y) +
      (1-∑ j, q j) • vecMulVec y y by rw [show bary q X = y from rfl,this]; exact pos
  ext i k
  have first (j) : ∑ l, q l * X l j = y j := by simp [y,bary]
  have step (j) : q j * ((X j i-y i)*(X j k-y k)) = q j*(X j i*X j k) -
      q j*X j i*y k - q j*X j k*y i + q j*(y i*y k) := by ring
  simp only [frameMoment,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    vecMulVec_apply,smul_eq_mul,Pi.sub_apply,step,sum_add_distrib,sum_sub_distrib,← sum_mul,first]
  ring

lemma bary_near (nn : ∀ j, 0 ≤ q j) (total : ∑ j, q j ≤ 1) (loss : 1-∑ j, q j ≤ r)
    (hr : 0 ≤ r) {x : E} (unit : ‖x‖ = 1) (close : ∀ j, 0 < q j → ‖x-toLp 2 (X j)‖ ≤ 2*r) :
    ‖x-toLp 2 (bary q X)‖ ≤ 3*r := by
  have bound : ‖∑ j, q j • (x-toLp 2 (X j))‖ ≤ 2*r := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, q j*(2*r) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (nn j)]
        rcases (nn j).eq_or_lt with h|h
        · rw [← h,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (close j h) h.le
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) total
  have decomp : x-toLp 2 (bary q X) = (1-∑ j, q j) • x + ∑ j, q j • (x-toLp 2 (X j)) := by
    simp only [bary_lift,smul_sub,sum_sub_distrib,← sum_smul,sub_smul,one_smul]
    abel
  rw [decomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr total),unit,mul_one]
  linarith only [loss,bound]

lemma bary_norm (nn : ∀ j, 0 ≤ q j) (total : ∑ j, q j ≤ 1) (loss : 1-∑ j, q j ≤ r^2)
    (unit : ∀ j, ‖toLp 2 (X j)‖ = 1) {x : E} (hx : ‖x‖ = 1)
    (close : ∀ j, 0 < q j → ‖x-toLp 2 (X j)‖ ≤ 2*r) :
    1-6*r^2 ≤ bary q X ⬝ᵥ bary q X := by
  have dot : 1-3*r^2 ≤ ⟪x,toLp 2 (bary q X)⟫_ℝ := by
    rw [bary_lift,inner_sum]
    calc
      _ ≤ ∑ j, q j*(1-2*r^2) := by
        rw [← sum_mul]
        linarith only [loss,mul_le_mul_of_nonneg_right total (sq_nonneg r)]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        rw [real_inner_smul_right]
        rcases (nn j).eq_or_lt with e|pos
        · rw [← e,zero_mul,zero_mul]
        apply mul_le_mul_of_nonneg_left _ pos.le
        have h := pow_le_pow_left₀ (norm_nonneg _) (close j pos) 2
        rw [norm_sub_sq_real,hx,unit] at h
        linarith only [h]
  have h := sq_nonneg ‖x-toLp 2 (bary q X)‖
  have sqnorm : ‖toLp 2 (bary q X)‖^2 = bary q X ⬝ᵥ bary q X := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,ofLp_toLp]
  rw [norm_sub_sq_real,hx,sqnorm] at h
  linarith only [dot,h]

end PachSelection.Refine

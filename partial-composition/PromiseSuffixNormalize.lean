module

public import PromiseSuffixNodes
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical
variable {δ u y U : ℝ} {L : List ℝ}

lemma shoot_axis (u : ℝ) {y : ℝ} (yp : 0 < y) :
    shoot u ((y:ℂ)*Complex.I) = ((y+u^2/y:ℝ):ℂ)*Complex.I := by
  have nz : (y:ℂ) ≠ 0 := by exact_mod_cast yp.ne'
  rw [shoot,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_pow]
  field_simp
  rw [Complex.I_sq]
  ring

lemma gain_axis (u δ y : ℝ) (active : Prop) :
    gain u δ active ((y:ℂ)*Complex.I) = ((1-coeff δ active*u^2/(y^2+u^2):ℝ):ℂ) := by
  rw [gain,mul_pow,Complex.I_sq,mul_neg_one,← neg_add',div_neg,← sub_eq_add_neg]
  push_cast; ring

lemma axis_step (dp : 0 ≤ δ) (ds : δ ≤ 1) (yp : 0 < y) (small : 2*u ≤ y)
    (up : 0 < u) (active : Prop) :
    let b := 1-coeff δ active*u^2/(y^2+u^2)
    0 ≤ b ∧ b ≤ 1 ∧ y^2*(1-b) ≤ 2*u^2 := by
  intro b
  have nn : 0 ≤ coeff δ active := by unfold coeff; split <;> positivity
  have le : coeff δ active ≤ 2 := by unfold coeff; split <;> linarith
  have pos : 0 < y^2+u^2 := by positivity
  have c := mul_le_mul_of_nonneg_right le (sq_nonneg u)
  unfold b
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ pos).mpr ?_),sub_le_self _ (by positivity),?_⟩
  · nlinarith
  rw [sub_sub_cancel,← mul_div_assoc,div_le_iff₀ pos]
  nlinarith only [mul_le_mul_of_nonneg_left c (sq_nonneg y),sq_nonneg (u^2)]

lemma axis (ladder : Ladder U L) (dp : 0 ≤ δ) (ds : δ ≤ 1) (v : ℝ)
    (yp : 0 < y) (large : 2*U ≤ y) :
    ∃ c : ℝ, stack v δ L ((y:ℂ)*Complex.I) = c ∧ 0 ≤ c ∧ c ≤ 1 ∧ y^2*(1-c) ≤ 4*U^2 := by
  induction ladder generalizing y with
  | endAt U => exact ⟨1,by simp [stack],zero_le_one,le_rfl,by nlinarith [sq_nonneg U]⟩
  | @step u U L up le rest ih =>
    let Y := y+u^2/y
    have bigger : y ≤ Y := le_add_of_nonneg_right (by positivity)
    obtain ⟨a,hit,nn,hi,budget⟩ := ih (yp.trans_le bigger) (by linarith)
    let b := 1-coeff δ (u ≤ v)*u^2/(y^2+u^2)
    obtain ⟨bn,bh,bc⟩ := axis_step dp ds yp (by linarith : 2*u ≤ y) up (u ≤ v)
    refine ⟨b*a,?_,mul_nonneg bn nn,(mul_le_of_le_one_left nn bh).trans hi,?_⟩
    · rw [stack,shoot_axis _ yp,gain_axis,hit,Complex.ofReal_mul]
    have old : y^2*(1-a) ≤ 4*(u/8)^2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ yp.le bigger 2) (sub_nonneg.mpr hi)).trans budget
    have combine : 1-b*a ≤ (1-a)+(1-b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr bh)]
    apply (mul_le_mul_of_nonneg_left combine (sq_nonneg y)).trans
    change y^2 * (1 - b) ≤ 2*u^2 at bc
    nlinarith only [old,bc,pow_le_pow_left₀ up.le le 2,sq_nonneg u]

lemma bill_bound (dp : 0 ≤ δ) (L : List ℝ) :
    bill δ L ≤ (1+δ)*(1+L.length*δ)*(1+4*δ)^L.length := by
  induction L with
  | nil => simp [bill]; positivity
  | cons u L ih =>
    cases L with
    | nil => simp [bill,seed]; nlinarith
    | cons t L =>
      let n := (t::L).length
      have extra : (1+δ)*δ ≤ (1+δ)*δ*(1+4*δ)^(n+1) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      rw [bill,seed,ite_eq_right (by simp)]
      apply (add_le_add extra (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+4*δ))).trans
      change _ ≤ (1+δ)*(1+((n+1:ℕ):ℝ)*δ)*(1+4*δ)^(n+1)
      change (1+δ)*δ*(1+4*δ)^(n+1) + (1+4*δ)*((1+δ)*(1+(n:ℝ)*δ)*(1+4*δ)^n) ≤ _
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

lemma bill_small (dp : 0 ≤ δ) (ds : δ ≤ 1/4) (small : L.length*δ ≤ 1/4) : bill δ L ≤ 6 := by
  have power : (1+4*δ)^L.length ≤ 3 := by
    have h : 1+4*δ ≤ Real.exp (4*δ) := by linarith only [Real.add_one_le_exp (4*δ)]
    apply (pow_le_pow_left₀ (by positivity) h L.length).trans
    rw [← Real.exp_nat_mul]
    apply le_trans _ Real.exp_one_lt_three.le
    exact Real.exp_le_exp.mpr (by linarith only [small])
  have a : (1+δ)*(1+L.length*δ) ≤ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 1+δ),ds]
  exact (bill_bound dp L).trans ((mul_le_mul a power (by positivity) (by norm_num)).trans (by norm_num))

end PartialComposition.Suffix

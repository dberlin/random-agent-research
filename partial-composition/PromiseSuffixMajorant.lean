module

public import PromiseSuffixJensen

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset
open scoped Classical
variable {ι α β : Type} {rule : Finset ι → ℕ → Prop} {p : (ι → ℝ) → ℝ}
  {F : (ι → ℂ) → ℂ} {L : ℝ}

def potential (P : Finset α) (x a : α → ℝ) (w : ℂ) := ∑ j ∈ P, (a j:ℂ)/(w-x j)

def barrier (P : Finset α) (x M : α → ℝ) (w : ℂ) := ∑ j ∈ P, M j * w.im / ‖w-x j‖^2

variable (P : Finset α) (x M : α → ℝ)

lemma pot_analytic (a : α → ℝ) (w : ℂ) (hw : 0 < w.im) : AnalyticAt ℂ (potential P x a) w := by
  have ne (j : α) : w - (x j : ℂ) ≠ 0 := by
    intro h; rw [sub_eq_zero.mp h,Complex.ofReal_im] at hw; exact lt_irrefl _ hw
  unfold potential
  fun_prop (disch := exact ne _)

lemma pot_im (w : ℂ) : (potential P x M w).im = -barrier P x M w := by
  rw [potential,barrier,Complex.im_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,sub_zero,
    zero_mul,zero_div,zero_sub,Complex.sq_norm]

lemma barrier_nn (hm : ∀ j ∈ P, 0 ≤ M j) (w : ℂ) (hw : 0 < w.im) : 0 ≤ barrier P x M w :=
  sum_nonneg fun i hi => div_nonneg (mul_nonneg (hm i hi) hw.le) (sq_nonneg _)

lemma barrier_top (hm : ∀ j ∈ P, 0 ≤ M j) : barrier P x M Complex.I ≤ ∑ j ∈ P, M j := by
  apply sum_le_sum
  intro i hi
  rw [Complex.I_im,mul_one]
  apply div_le_self (hm _ hi)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.I_im,sub_zero,one_mul]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

lemma barrier_bound (a : α → ℝ) (h : ∀ j ∈ P, |a j| ≤ M j) (w : ℂ) (hw : 0 < w.im) :
    |(potential P x a w).im| ≤ barrier P x M w := by
  rw [pot_im,abs_neg,barrier,barrier]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro i hi
  rw [abs_div,abs_mul,abs_of_pos hw,abs_of_nonneg (sq_nonneg ‖w-(x i:ℂ)‖)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h _ hi) hw.le) (sq_nonneg _)

/-- A common majorant over all transformed coordinates. No separate
pole charge for each coordinate, even with coincident residues. -/
theorem common_budget (cert : AnalyticTest rule p L F) (unit : ∀ u, |p u| ≤ 1) (lp : 0 ≤ L)
    (base : ι → ℝ) (high : 3/8 ≤ p base) (hm : ∀ j ∈ P, 0 ≤ M j)
    (X : ι → ℂ → ℂ) (ha : ∀ w : ℂ, 0 < w.im → ∀ i, AnalyticAt ℂ (X i) w)
    (hit : ∀ i, X i Complex.I = (base i:ℂ))
    (cost : ∀ w : ℂ, 0 < w.im → ∀ i, |(X i w).im| ≤ barrier P x M w)
    (S : Finset β) (z : β → ℂ) (k : β → ℕ) (A : β → Finset ι)
    (inj : Set.InjOn z ↑S) (inside : ∀ j ∈ S, 0 < (z j).im ∧ ‖z j‖ ≤ 1)
    (req : ∀ j ∈ S, rule (A j) (k j)) (zero : ∀ j ∈ S, ∀ i ∈ A j, X i (z j) = 0) :
    ∑ j ∈ S, (k j:ℝ)*(z j).im ≤ 2*(Real.log (8/3) + L * ∑ j ∈ P, M j) := by
  let d := fun w => Complex.exp (((-L:ℝ):ℂ)*(potential P x M w * Complex.I))
  let G := fun w => F (fun i => X i w) * d w
  have ad (w : ℂ) (hw : 0 < w.im) : AnalyticAt ℂ d w := by
    have a := pot_analytic P x M w hw
    unfold d; fun_prop
  have norm (w : ℂ) : ‖G w‖ = ‖F (fun i => X i w)‖ / Real.exp (L*barrier P x M w) := by
    unfold G d
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.mul_I_re,pot_im,neg_neg,
      neg_mul,Real.exp_neg,div_eq_mul_inv]
  have schur : Schur G := by
    refine ⟨fun w hw => (cert.analytic X (ha w hw)).mul (ad w hw),?_⟩
    intro w hw
    rw [norm,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact sharp_type cert unit _ (barrier_nn P x M hm w hw) (cost w hw)
  have order (j : β) (hj : j ∈ S) : k j ≤ analyticOrderAt G (z j) := by
    have pos := (inside j hj).1
    unfold G
    rw [analyticOrderAt_fun_mul (cert.analytic X (ha _ pos)) (ad _ pos)]
    exact (cert.zeros X (req j hj) (ha _ pos) (zero j hj)).trans le_self_add
  have result := half_plane_zeros S z k inj inside schur order
  rw [norm,show (fun i => X i Complex.I) = fun i => (base i:ℂ) from funext hit,cert.trace,
    Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at result
  have low := (high.trans (le_abs_self _)).trans result
  have compare : Real.exp (-Real.log (8/3)) = 3/8 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 8/3)]
    norm_num
  rw [← compare,Real.exp_le_exp] at low
  linarith only [low,mul_le_mul_of_nonneg_left (barrier_top P x M hm) lp]

end PartialComposition.Suffix

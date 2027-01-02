module

public import SignedProductExpansion

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory Real Finset Set SignedRegularCone

/-! The one-sided cubic price. A polynomial form of the weighted L³
triangle inequality avoids any integrability assumption on the gap. -/

variable {p : ℕ} {K m : ℝ}
local notation "ν" => law p K m
local notation "π₀" => joint p K m
local notation "S₀" => S p K m
local notation "F₀" => field p K m
local notation "P" => (p:ℝ)
local notation "Ω" => (Fin p → ℝ)
local notation "Y₀" => aveY S₀ m

namespace Law
variable (g : Law p K m)
include g

lemma variance_pos : 0 < F₀ 2 0 := by
  refine div_pos ?_ g.mass
  simp only [pow_zero,mul_one]
  have hi := g.field_has 2 0
  simp only [pow_zero,mul_one] at hi
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le) hi).mpr ?_
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume
    (show (Ioi (4*m)).Nonempty from ⟨4*m+1,by simp⟩)) (measure_mono ?_)
  intro x hx
  have h : 4 < X m x := (lt_div_iff₀ g.pos).mpr hx
  have hy : 0 < Y S₀ m x := by
    unfold Y U
    nlinarith only [g.S_bounds.1,g.S_bounds.2,h,
      mul_nonneg (sub_nonneg.mpr g.S_bounds.2) (show 0 ≤ X m x by linarith)]
  exact ⟨(mul_pos (sq_pos_of_pos hy) (exp_pos _)).ne',
    lt_trans (by linarith [g.pos]) (show 4*m < x from hx)⟩

lemma M_factorial (j : ℕ) : M p K m j ≤ j.factorial := by
  induction j with
  | zero => simp [g.M_zero]
  | succ j ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact (g.M_ratio_le j).trans (mul_le_mul_of_nonneg_left ih (by positivity))

lemma U6_le : F₀ 0 6 ≤ 721 := by
  have h : F₀ 0 6 ≤ E p K m (fun x => X m x^6 + X m x^0) := by
    refine div_le_div_of_nonneg_right (integral_mono_ae (g.field_has _ _)
      ((g.M_has _).add (g.M_has _)) ?_) g.mass.le
    filter_upwards [ae_restrict_mem («μ» := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
    simp only [pow_zero,one_mul]
    have hx₀ := div_pos (show 0 < x from hx) g.pos
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rcases le_total 1 (X m x) with h|h
    · exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ zero_le_one) 6).trans
        (le_add_of_nonneg_right zero_le_one)
    have he : U m x = -(1-X m x) := by unfold U; ring
    rw [he,show (-(1-X m x))^6 = (1-X m x)^6 by ring]
    exact (pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ hx₀.le)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [E_add (g.M_has _) (g.M_has _)] at h
  change F₀ 0 6 ≤ M p K m 6 + M p K m 0 at h
  have hh := g.M_factorial 6
  norm_num [Nat.factorial] at hh
  linarith only [h,hh,g.M_zero]

lemma U3_sq : (F₀ 0 3)^2 ≤ 4 := by
  have h₁ := g.M_ratio_le 2
  have h₂ := g.convex 1
  have he := g.U_eq 3
  norm_num [g.M_one,g.M_zero,sum_range_succ] at h₁ h₂ he
  have h₃ : -2 ≤ F₀ 0 3 := by nlinarith only [he,h₂,sq_nonneg (M p K m 2-1.5)]
  have h₄ : F₀ 0 3 ≤ 2 := by linarith only [he,h₁]
  nlinarith only [h₃,h₄]

lemma U4_le : F₀ 0 4 ≤ 9 := by
  have he := g.centered_fourth
  rw [g.integral] at he
  simpa only [field,pow_zero,one_mul] using he

lemma sixth_le (hp : 399 ≤ p) : P^3*(∫ b : Ω, shift m b^6 ∂π₀) ≤ 16 := by
  have hs : 1/P ≤ 1/399 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hs₀ := one_div_pos.mpr g.hp
  have hv := sub_nonneg.mpr g.S_bounds.1
  have hv' : S₀-1 ≤ 1 := by linarith [g.S_bounds.2]
  have hm : 0 ≤ 1-1/P := by linarith
  have hm' : 0 ≤ 1-2*(1/P) := by linarith
  have hu : 15*(S₀-1)*F₀ 0 4+10*(F₀ 0 3)^2 ≤ 175 := by
    have he := mul_le_mul_of_nonneg_left g.U4_le hv
    linarith only [he,hv',g.U3_sq]
  rw [g.shift_sixth (by omega)]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left g.U6_le (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hs₀.le hm)))
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hv hv') (by positivity))) ?_
  nlinarith only [hs,hs₀,show (1/P)^2 ≤ (1/399:ℝ)^2 from pow_le_pow_left₀ hs₀.le hs 2,
    sq_nonneg (1/P)]

lemma cube_integrable : Integrable (fun b : Ω => max (-gap S₀ m b) 0 ^ 3) π₀ := by
  have hi : Integrable (fun b : Ω => gap S₀ m b ^ 3) π₀ := by
    have he : (fun b : Ω => gap S₀ m b ^ 3) = fun b =>
        ((Y₀ b ^ 3 * shift m b ^ 0 - 3*S₀*(Y₀ b ^ 2 * shift m b ^ 2)) +
          3*S₀^2*(Y₀ b ^ 1 * shift m b ^ 4)) - S₀^3*(Y₀ b ^ 0 * shift m b ^ 6) := by
      funext b; unfold gap; ring
    rw [he]
    exact ((((g.mixed 3 0).1.sub' ((g.mixed 2 2).1.const_mul _)).fun_add
      ((g.mixed 1 4).1.const_mul _))).sub' ((g.mixed 0 6).1.const_mul _)
  refine hi.abs.mono' (by unfold gap aveY shift Y U X; fun_prop) ?_
  filter_upwards with b
  rw [Real.norm_eq_abs,abs_pow,abs_pow,abs_of_nonneg (le_max_right _ _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) _

omit g in
private lemma minkowski {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ (a+b)^2*(x^3/a^2+y^3/b^2) := by
  field_simp
  linarith only [mul_nonneg (sq_nonneg (b*x-a*y))
    (show 0 ≤ (2*a*b+b^2)*x+(a^2+2*a*b)*y by positivity)]

omit g in
private lemma neg_cube {t : ℝ} (ht : 0 < t) (x : ℝ) :
    max (-x) 0 ^ 3 ≤ (t*x^2 - 2*x^3 + x^4/t)/4 := by
  rcases le_total 0 x with hx|hx
  · rw [max_eq_right (by linarith)]
    field_simp
    linarith only [sq_nonneg (x*(x-t))]
  rw [max_eq_left (by linarith)]
  field_simp
  linarith only [sq_nonneg (x*(x+t))]

private def control (p : ℕ) (K m t : ℝ) (b : Fin p → ℝ) :=
  (t*(√(p:ℝ)*aveY (S p K m) m b)^2-2*(√(p:ℝ)*aveY (S p K m) m b)^3+
    (√(p:ℝ)*aveY (S p K m) m b)^4/t)/4

private lemma ave_int (j : ℕ) : Integrable (fun b : Ω => (√P*Y₀ b)^j) π₀ := by
  simp only [mul_pow]
  simpa only [pow_zero,mul_one] using (g.mixed j 0).1.const_mul ((√P)^j)

private lemma control_has (t : ℝ) : Integrable (control p K m t) π₀ :=
  ((((g.ave_int 2).const_mul t).sub' ((g.ave_int 3).const_mul _)).fun_add
    ((g.ave_int 4).div_const _)).div_const _

private lemma control_le {m₂ : ℝ} (hp : 399 ≤ p) (h₂ : F₀ 2 0 ≤ m₂)
    (h₃ : 0 ≤ F₀ 3 0) (h₄ : F₀ 4 0 ≤ 6500) :
    ∃ t : ℝ, 0 < t ∧ (∫ b, control p K m t b ∂π₀) ≤ √(m₂*(3*m₂^2+6500/399))/2 := by
  have hn := g.hp
  have hs := sqrt_pos.mpr hn
  have hv := g.variance_pos
  have hm := hv.trans_le h₂
  have he₂ : (∫ b : Ω, (√P*Y₀ b)^2 ∂π₀) ≤ m₂ := by
    simp only [mul_pow,sq_sqrt hn.le,integral_const_mul]
    apply le_of_mul_le_mul_left _ hn
    linarith only [g.ave_second,mul_le_mul_of_nonneg_left h₂ hn.le]
  have he₃ : 0 ≤ ∫ b : Ω, (√P*Y₀ b)^3 ∂π₀ := by
    simp only [mul_pow,integral_const_mul]
    exact mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right
      (h₃.trans_eq (g.ave_third (by omega)).symm) (sq_pos_of_pos hn))
  have he₄ : (∫ b : Ω, (√P*Y₀ b)^4 ∂π₀) ≤ 3*m₂^2+6500/399 := by
    simp only [mul_pow,integral_const_mul,show (√P)^4 = P^2 by rw [show 4=2*2 from rfl,pow_mul,sq_sqrt hn.le]]
    rw [g.ave_fourth (by omega)]
    have hl : 1/P ≤ 1/399 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
    linarith only [mul_le_mul_of_nonneg_left h₄ (one_div_pos.mpr hn).le,hl,
      mul_nonneg (one_div_pos.mpr hn).le (sq_nonneg (F₀ 2 0)),pow_le_pow_left₀ hv.le h₂ 2]
  let a := √(m₂*(3*m₂^2+6500/399))
  have ha : 0 < a := by unfold a; positivity
  let t := a/m₂
  have ht : 0 < t := div_pos ha hm
  refine ⟨t,ht,?_⟩
  unfold control
  rw [integral_div,integral_add (((g.ave_int 2).const_mul _).sub' ((g.ave_int 3).const_mul _))
    ((g.ave_int 4).div_const _),integral_sub ((g.ave_int 2).const_mul _) ((g.ave_int 3).const_mul _),
    integral_const_mul,integral_const_mul,integral_div]
  have hr : (3*m₂^2+6500/399)/t = a := by
    unfold t
    field_simp
    unfold a
    rw [sq_sqrt (by positivity)]
    ring
  have hh := div_le_div_of_nonneg_right he₄ ht.le
  rw [hr] at hh
  have hu := mul_le_mul_of_nonneg_left he₂ ht.le
  rw [show t*m₂ = a from div_mul_cancel₀ _ hm.ne'] at hu
  change _ ≤ a/2
  linarith only [hu,hh,he₃]

omit g in
private lemma cube_root {x : ℝ} (hx : 0 ≤ x) : (x^((1:ℝ)/3))^3 = x := by
  simpa only [Nat.cast_ofNat,one_div] using rpow_inv_natCast_pow hx (by decide : 3 ≠ 0)

private lemma pointwise (hp : 399 ≤ p) {t A B : ℝ} (ht : 0 < t) (ha : 0 < A) (hb : 0 < B)
    (b : Ω) :
    (√P)^3 * max (-gap S₀ m b) 0 ^ 3 ≤
      (A+B)^2 * (control p K m t b / A^2 +
        ((2/√399)^3*(P^3*shift m b^6))/B^2) := by
  have hn := g.hp
  have hr := sqrt_pos.mpr hn
  have hl : √399 ≤ √P := sqrt_le_sqrt (by exact_mod_cast hp)
  let x := max (-(√P*Y₀ b)) 0
  let y := (2/√399)*(P*shift m b^2)
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := by unfold y; positivity
  have hm : √P * max (-gap S₀ m b) 0 ≤ x+y := by
    have hu : √P*S₀ ≤ 2/√399*P := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left g.S_bounds.2 hr.le) hl
        (sqrt_nonneg _) (by positivity)
      linarith only [h,sq_sqrt hn.le]
    rw [mul_max_of_nonneg _ _ hr.le,mul_zero]
    refine max_le ?_ (add_nonneg hx hy)
    unfold gap y
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (shift m b)),
      show -(√P*Y₀ b) ≤ x from le_max_left _ _]
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hr.le (le_max_right _ _)) hm 3).trans
    ((minkowski ha hb hx hy).trans ?_)
  rw [show y^3 = (2/√399)^3*(P^3*shift m b^6) by unfold y; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right (neg_cube ht _) (sq_nonneg _)) _) (sq_nonneg _)

theorem cube_le {m₂ : ℝ} (hp : 399 ≤ p) (h₂ : F₀ 2 0 ≤ m₂)
    (h₃ : 0 ≤ F₀ 3 0) (h₄ : F₀ 4 0 ≤ 6500) :
    P*product p K m (fun b => max (-gap S₀ m b) 0 ^ 3) ≤
      ((√(m₂*(3*m₂^2+6500/399))/2)^((1:ℝ)/3)+2*(16:ℝ)^((1:ℝ)/3)/√399)^3/√399 := by
  obtain ⟨t,ht,hctrl⟩ := g.control_le hp h₂ h₃ h₄
  have hn := g.hp
  have hm := g.variance_pos.trans_le h₂
  let A := (√(m₂*(3*m₂^2+6500/399))/2)^((1:ℝ)/3)
  let B := 2*(16:ℝ)^((1:ℝ)/3)/√399
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have he : (∫ b, control p K m t b ∂π₀) ≤ A^3 := by
    unfold A
    rwa [cube_root (by positivity)]
  have he' : (2/√399)^3*(P^3*(∫ b : Ω, shift m b^6 ∂π₀)) ≤ B^3 := by
    refine (mul_le_mul_of_nonneg_left (g.sixth_le hp) (by positivity)).trans (le_of_eq ?_)
    unfold B
    rw [div_pow,div_pow,mul_pow,cube_root (by norm_num)]
    ring
  have hi : Integrable (fun b : Ω => shift m b^6) π₀ := by
    simpa only [one_mul,pow_zero] using (g.mixed 0 6).1
  have h₁ := (g.control_has t).div_const (A^2)
  have h₂' := ((hi.const_mul (P^3)).const_mul ((2/√399)^3)).div_const (B^2)
  have hmain := integral_mono (g.cube_integrable.const_mul ((√P)^3))
    ((h₁.fun_add h₂').const_mul ((A+B)^2)) (g.pointwise hp ht ha hb)
  rw [integral_const_mul,integral_const_mul,integral_add h₁ h₂',integral_div,integral_div,
    integral_const_mul,integral_const_mul] at hmain
  have hl : (√P)^3 * product p K m (fun b => max (-gap S₀ m b) 0 ^ 3) ≤ (A+B)^3 := by
    rw [g.product_eq]
    refine hmain.trans ?_
    rw [pow_succ (A+B) 2]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((div_le_iff₀ (sq_pos_of_pos ha)).mpr (by linarith only [he]))
      ((div_le_iff₀ (sq_pos_of_pos hb)).mpr (by linarith only [he']))) (sq_nonneg _)
  refine le_trans ?_ (div_le_div_of_nonneg_left (show 0 ≤ (A+B)^3 by positivity)
    (by positivity) (sqrt_le_sqrt (by exact_mod_cast hp : (399:ℝ) ≤ p)))
  rw [le_div_iff₀ (sqrt_pos.mpr hn)]
  rw [pow_succ (√P) 2,sq_sqrt hn.le] at hl
  linarith only [hl]

end Law
end SphericalCovering.SignedProductMoments

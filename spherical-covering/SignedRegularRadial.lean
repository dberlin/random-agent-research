module

public import SignedRegularShape
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedRegularRadial
open MeasureTheory Real Set Filter AngularLoss

/-! The conditional integral in (sig:radial). Pair opposite displacements
from `√p`, retaining `min R 1` in the Gaussian variance comparison. This
allows the same integral estimate even on the small-radius branch. -/

variable {p : ℕ} {R τ A B Δ q : ℝ}

/-- Expectation with respect to the chi density in dimension `p`. -/
def chi (p : ℕ) (f : ℝ → ℝ) :=
  (∫ r in Ioi (0 : ℝ), r^(p-1) * exp (-(1/2)*r^2) * f r) / radialConstant p

private lemma stirling_bound (hp : 0 < p) :
    log (Stirling.stirlingSeq p) ≤ log (√π) + 1/(12*(p:ℝ)) := by
  let f := fun n : ℕ => log (Stirling.stirlingSeq n) - 1/(12*(n:ℝ))
  have hm : MonotoneOn f {n | 1 ≤ n} := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    have h : 0 < (n:ℝ) := by exact_mod_cast hn
    have he : 1/(12*(n:ℝ)*(n+1)) = 1/(12*(n:ℝ))-1/(12*((n+1:ℕ):ℝ)) := by
      push_cast
      field_simp
      ring
    have := Stirling.log_stirlingSeq_sdiff_le n
    rw [he] at this
    unfold f
    linarith only [this]
  have ht : Tendsto (fun n : ℕ => 1/(12*(n:ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hf : Tendsto f atTop (nhds (log (√π))) := by
    simpa only [sub_zero] using
      (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).sub ht
  have he : f p ≤ log (√π) := le_of_tendsto_of_tendsto tendsto_const_nhds hf
    ((eventually_ge_atTop p).mono fun _ hn => hm hp (hp.trans_le hn) hn)
  unfold f at he
  linarith only [he]

private lemma gamma_half (hp : 0 < (p:ℝ)) :
    2*log (Gamma ((p:ℝ)/2)) ≤ log (Gamma p) + (1-(p:ℝ))*log 2 + log (√π) -
      log ((p:ℝ)/2)/2 + 1/(2*(p:ℝ)) := by
  let x := (p:ℝ)/2
  have hx : 0 < x := by unfold x; positivity
  have h₁ : 0 < x+1/2 := by positivity
  have hconv := convexOn_log_Gamma.2 (show x+1/2 ∈ Ioi 0 from h₁)
    (show x+1/2+1 ∈ Ioi 0 from by show 0 < _; positivity)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Function.comp_apply,
    show 1/2*(x+1/2)+1/2*(x+1/2+1) = x+1 by ring,
    Gamma_add_one hx.ne',Gamma_add_one h₁.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',
    log_mul h₁.ne' (Gamma_pos_of_pos h₁).ne'] at hconv
  have hd := congrArg log (Gamma_mul_Gamma_add_half x)
  rw [show 2*x = (p:ℝ) by unfold x; ring,
    log_mul (Gamma_pos_of_pos hx).ne' (Gamma_pos_of_pos h₁).ne',
    log_mul (mul_pos (Gamma_pos_of_pos hp) (by positivity)).ne' (by positivity),
    log_mul (Gamma_pos_of_pos hp).ne' (by positivity),log_rpow (by norm_num)] at hd
  have hl := log_le_sub_one_of_pos (div_pos h₁ hx)
  rw [log_div h₁.ne' hx.ne',show (x+1/2)/x-1 = 1/(p:ℝ) by unfold x; field_simp; ring] at hl
  change 2*log (Gamma x) ≤ _ + _ + _ - log x/2 + _
  rw [show 1/(2*(p:ℝ)) = (1/(p:ℝ))/2 by ring]
  linarith only [hd,hl,hconv]

/-- Using duplication and log-convexity avoids a separate half-integer
Stirling theorem. The weaker `1/(3p)` remainder suffices here. -/
private lemma normalization (hp : 0 < p) :
    radialConstant p ≤ (√(p:ℝ))^(p-1) * exp (-(p:ℝ)/2) * √π * exp (1/(3*(p:ℝ))) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  have he := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 2 by norm_num)
    (show (-1:ℝ) < ((p-1:ℕ):ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (p-1)])
    (show (0:ℝ) < 1/2 by norm_num)
  simp only [Real.rpow_natCast,Real.rpow_two,
    show ((p-1:ℕ):ℝ)+1 = p by exact_mod_cast Nat.sub_add_cancel hp] at he
  have hst := stirling_bound hp
  rw [Stirling.log_stirlingSeq_formula,← Gamma_nat_eq_factorial,Gamma_add_one h.ne',
    log_mul h.ne' (Gamma_pos_of_pos h).ne',log_mul (by norm_num) h.ne',
    log_div h.ne' (exp_pos _).ne',log_exp] at hst
  have hg := gamma_half h
  rw [log_div h.ne' (by norm_num)] at hg
  apply (log_le_log_iff (radialConstant_pos p) (by positivity)).mp
  rw [radialConstant,he]
  have hg₀ := Gamma_pos_of_pos (half_pos h)
  rw [log_mul (by positivity) hg₀.ne']
  simp (disch := positivity) only [log_mul,log_exp,log_rpow,log_div,log_one,log_pow,
    log_sqrt h.le,Nat.cast_sub hp,Nat.cast_one]
  have hinv := show 0 ≤ 1/(p:ℝ) by positivity
  ring_nf at hst hg hinv ⊢
  linarith only [hst,hg,hinv]

private lemma gauss_int (hq : 0 < q) (m : ℕ) :
    Integrable (fun x : ℝ => x^m * exp (-q*x^2)) := by
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hq
    (show (-1:ℝ) < (m:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma gauss_even (hq : 0 < q) (m : ℕ) (hm : Even m) :
    (∫ x : ℝ, x^m * exp (-q*x^2)) = q^(-((m:ℝ)+1)/2)*Gamma (((m:ℝ)+1)/2) := by
  have he := integral_comp_neg_Iic 0 (fun x : ℝ => x^m * exp (-q*x^2))
  simp only [neg_zero,hm.neg_pow,neg_sq] at he
  have hi := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ) < 2 by norm_num)
    (show (-1:ℝ) < (m:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m]) hq
  simp only [Real.rpow_natCast,Real.rpow_two] at hi
  rw [← integral_add_compl (μ := volume) measurableSet_Iic (gauss_int hq m) (s := Iic 0),
    compl_Iic,he,hi]
  ring

private lemma gauss_moments (hq : 1/2 ≤ q) :
    (∫ x : ℝ, x^2 * exp (-q*x^2)) ≤ √(π/q) ∧
    (∫ x : ℝ, x^4 * exp (-q*x^2)) ≤ 3*√(π/q) := by
  have h : 0 < q := by linarith
  have e₀ := gauss_even h 0 (by decide)
  simp only [pow_zero,one_mul,integral_gaussian,Nat.cast_zero,zero_add] at e₀
  have e₂ := gauss_even h 2 (by decide)
  have e₄ := gauss_even h 4 (by decide)
  simp only [Nat.cast_ofNat] at e₂ e₄
  rw [show ((2:ℝ)+1)/2 = 1/2+1 by ring,Gamma_add_one (by norm_num),
    show -((2:ℝ)+1)/2 = -1/2-1 by ring,rpow_sub_one h.ne'] at e₂
  rw [show ((4:ℝ)+1)/2 = 1/2+1+1 by ring,Gamma_add_one (by norm_num),
    Gamma_add_one (by norm_num),show -((4:ℝ)+1)/2 = -1/2-1-1 by ring,
    rpow_sub_one h.ne',rpow_sub_one h.ne'] at e₄
  rw [e₂,e₄,show q^(-(1:ℝ)/2)/q*(1/2*Gamma (1/2)) = √(π/q)/ (2*q) by rw [e₀]; ring,
    show q^(-(1:ℝ)/2)/q/q*((1/2+1)*(1/2*Gamma (1/2))) = 3*√(π/q)/(2*q)^2 by rw [e₀]; ring]
  exact ⟨div_le_self (by positivity) (by linarith),div_le_self (by positivity) (by nlinarith)⟩

private def lower (p : ℕ) (q c y : ℝ) :=
  (1-(c*y^2+y^4/2)/p)*exp (-q*y^2)

private lemma lower_int (hp : 0 < (p:ℝ)) {c : ℝ} (hc : 0 ≤ c) (hq : 1/2 ≤ q) :
    Integrable (lower p q c) ∧ (1-(c+3/2)/p)*√(π/q) ≤ ∫ y, lower p q c y := by
  have h : 0 < q := by linarith
  have he : lower p q c = fun y : ℝ => exp (-q*y^2) -
      (c/p*(y^2*exp (-q*y^2)) + (1/2/p)*(y^4*exp (-q*y^2))) := by
    funext y
    unfold lower
    ring
  rw [he]
  have h₁ := (gauss_int h 2).const_mul (c/p)
  have h₂ := (gauss_int h 4).const_mul (1/2/(p:ℝ))
  have h₀ := integrable_exp_neg_mul_sq h
  refine ⟨h₀.sub (h₁.add h₂),?_⟩
  have hadd := h₁.add h₂
  simp only [Pi.add_def] at hadd
  rw [integral_sub h₀ hadd,integral_gaussian,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul]
  obtain ⟨hm,hn⟩ := gauss_moments hq
  refine le_trans ?_ (sub_le_sub_left (add_le_add
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ c/p by positivity))
    (mul_le_mul_of_nonneg_left hn (show 0 ≤ 1/2/(p:ℝ) by positivity))) _)
  exact le_of_eq (by ring)

private lemma integrate_pair {f : ℝ → ℝ} (hf : Integrable f)
    {c C t : ℝ} (hp : 0 < (p:ℝ)) (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 1/2 ≤ q)
    (h : ∀ y, C * lower p q c y ≤ (f (t+y)+f (t-y))/2) :
    C * ((1-(c+3/2)/p)*√(π/q)) ≤ ∫ x, f x := by
  obtain ⟨hi,hl⟩ := lower_int hp hc hq
  refine (mul_le_mul_of_nonneg_left hl hC).trans ?_
  rw [← integral_const_mul]
  have hi' := hf.comp_add_left t
  have hj' := hf.comp_sub_left t
  refine (integral_mono (hi.const_mul _) ((hi'.add hj').div_const 2) h).trans_eq ?_
  simp only [integral_div,Pi.add_apply,integral_add hi' hj',integral_add_left_eq_self,
    integral_sub_left_eq_self]
  ring

def poly (A B y : ℝ) := 1-A*y+B*y^2
def minimum (A B Δ : ℝ) := poly A B (min Δ (A/(2*B)))

/-- The `0` and `3` in the last argument are the two polynomial losses. -/
def Allowed (A B c : ℝ) : Prop :=
  (A = 0 ∧ B = 0 ∧ c = 0) ∨ (0 < A ∧ 4*A^2/3 ≤ B ∧ c = 3)

variable {c : ℝ}

lemma chi_pos_integrable {f : ℝ → ℝ} (h : 0 < chi p f) :
    IntegrableOn (fun r : ℝ => r^(p-1)*exp (-(1/2)*r^2)*f r) (Ioi 0) := by
  by_contra hi
  rw [chi,integral_undef hi,zero_div] at h
  exact lt_irrefl _ h

lemma weightedSquare_eq (S A B v : ℝ) :
    SignedRegularShape.weightedSquare S A B v = (v-S)^2*minimum A B (v-S) := rfl

lemma Allowed.minimum_pos (h : Allowed A B c) (Δ : ℝ) : 0 < minimum A B Δ := by
  let y := min Δ (A/(2*B))
  change 0 < 1-A*y+B*y^2
  rcases h with ⟨rfl,rfl,_⟩ | ⟨_,hB,_⟩
  · simp
  linarith only [sq_nonneg (1-A*y),mul_le_mul_of_nonneg_right hB (sq_nonneg y),sq_nonneg (A*y)]

lemma Allowed.nonneg (h : Allowed A B c) (y : ℝ) : 0 ≤ poly A B y := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨_,hB,_⟩
  · simp [poly]
  unfold poly
  linarith only [sq_nonneg (1-A*y/2),mul_le_mul_of_nonneg_right hB (sq_nonneg y),
    sq_nonneg (A*y)]

lemma Allowed.minimum_le (h : Allowed A B c) {y : ℝ} (hy : y ≤ Δ) :
    minimum A B Δ ≤ poly A B y := by
  rcases h with ⟨rfl,rfl,_⟩ | ⟨hA,hB,_⟩
  · simp [minimum,poly]
  have hb : 0 < B := by nlinarith
  unfold minimum poly
  rcases le_total Δ (A/(2*B)) with h₁|h₁
  · rw [min_eq_left h₁]
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : B*(Δ+y) ≤ A := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h₂)]
  rw [min_eq_right h₁]
  field_simp
  nlinarith only [sq_nonneg (2*B*y-A)]

private lemma poly_pair (h : Allowed A B c) {x : ℝ} (hx : x ≤ Δ) (u : ℝ) :
    minimum A B Δ * (1-c*u^2) ≤
      √(poly A B (x*(1+u)^2) * poly A B (x*(1-u)^2)) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | h
  · simp [minimum,poly]
  obtain ⟨hA,hB,rfl⟩ := h
  have ha : Allowed A B 3 := Or.inr ⟨hA,hB,rfl⟩
  by_cases hu : 0 ≤ 1-3*u^2
  · refine (mul_le_mul_of_nonneg_right (ha.minimum_le hx) hu).trans ?_
    let d := 1-A*x*(1+u^2)+B*x^2*(1-u^2)^2
    have hd : poly A B x * (1-3*u^2) ≤ d := by
      have h₁ : 0 ≤ 3-4*A*x+B*x^2 := by
        linarith only [sq_nonneg (3-2*A*x),mul_le_mul_of_nonneg_right hB (sq_nonneg x)]
      have hb : 0 < B := by nlinarith
      unfold poly d
      linarith only [mul_nonneg h₁ (sq_nonneg u),show 0 ≤ B*x^2*u^4 by positivity]
    refine hd.trans ((Real.le_sqrt ((mul_nonneg (ha.nonneg _) hu).trans hd)
      (mul_nonneg (ha.nonneg _) (ha.nonneg _))).mpr ?_)
    unfold poly d
    linarith only [mul_nonneg (show 0 ≤ B-A^2/4 by nlinarith) (sq_nonneg (4*x*u))]
  exact (mul_nonpos_of_nonneg_of_nonpos (ha.nonneg _) (le_of_not_ge hu)).trans (sqrt_nonneg _)

private lemma combine_scaled {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : u*(1-a) ≤ x) (h₂ : v*(1-b) ≤ y) :
    u*v*(1-(a+b)) ≤ x*y := by
  by_cases h : 0 ≤ 1-a
  · linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hu h),
      mul_le_mul_of_nonneg_right h₁ hy,mul_nonneg (mul_nonneg hu hv) (mul_nonneg ha hb)]
  exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv) (by linarith)).trans (mul_nonneg hx hy)

private lemma middle {z : ℝ} (hp : 2 ≤ (p:ℝ)) (hz : 0 ≤ z) (hz' : z < 1) :
    1-(3/2*z+(p:ℝ)/2*z^2) ≤
      √((1-z)^(p+3)*exp ((p:ℝ)*z)) := by
  have h : 0 < 1-z := by linarith
  have he : 1-z^2 ≤ (1-z)*exp z := by
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp z) h.le]
  have h₁ : 1-3/2*z ≤ (1-z)^((3:ℝ)/2) := by
    simpa only [mul_neg,← sub_eq_add_neg] using
      one_add_mul_self_le_rpow_one_add (show -1 ≤ -z by linarith) (show (1:ℝ) ≤ 3/2 by norm_num)
  have h₂ : 1-(p:ℝ)/2*z^2 ≤ ((1-z)*exp z)^((p:ℝ)/2) := by
    have hs : 0 ≤ 1-z^2 := by nlinarith
    refine le_trans ?_ (rpow_le_rpow hs he (by positivity : (0:ℝ) ≤ p/2))
    simpa only [mul_neg,← sub_eq_add_neg] using
      one_add_mul_self_le_rpow_one_add (show -1 ≤ -(z^2) by linarith) (show (1:ℝ) ≤ p/2 by linarith)
  have hm := combine_scaled (a := 3/2*z) (b := (p:ℝ)/2*z^2) (x := (1-z)^((3:ℝ)/2))
    (y := ((1-z)*exp z)^((p:ℝ)/2)) (by positivity) (by positivity) (by positivity)
    (by positivity) zero_le_one zero_le_one (by simpa using h₁) (by simpa using h₂)
  simp only [one_mul] at hm
  refine hm.trans_eq ?_
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,← rpow_mul_natCast h.le,
    ← rpow_mul_natCast (by positivity)]
  push_cast
  rw [show (3:ℝ)/2*2 = ((3:ℕ):ℝ) by norm_num,show (p:ℝ)/2*2 = p by ring,
    rpow_natCast,rpow_natCast,mul_pow,exp_nat_mul,pow_add]
  ring

private def value (p : ℕ) (τ R Δ A B a b r : ℝ) :=
  let x := R*(r/√(p:ℝ))
  x^4*(a+b*x)^2*poly A B (Δ*x^2)*exp (p*τ*(x-1)^2/2)

private def kernel (p : ℕ) (τ R Δ A B a b r : ℝ) :=
  r^(p-1) * exp (-(1/2)*r^2) * value p τ R Δ A B a b r

private lemma kernel_nonneg (h : Allowed A B c) {r : ℝ} (hr : 0 ≤ r) (p : ℕ)
    (τ R Δ a b : ℝ) : 0 ≤ kernel p τ R Δ A B a b r := by
  unfold kernel value
  dsimp only
  have := h.nonneg (Δ*(R*(r/√(p:ℝ)))^2)
  positivity

open Polynomial in
private lemma integrable_poly (hq : 0 < q) (P : Polynomial ℝ) :
    Integrable (fun r : ℝ => P.eval r * exp (-q*r^2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [eval_add,add_mul,Pi.add_def] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial,mul_assoc] using (gauss_int hq n).const_mul a

open Polynomial in
private lemma integrable_kernel (hp : 0 < (p:ℝ)) (ht : 0 ≤ τ) (hR : 0 < R)
    (hτ : τ*R^2 < 1) (h : Allowed A B c) (Δ a b : ℝ) :
    IntegrableOn (kernel p τ R Δ A B a b) (Ioi 0) := by
  let t := √(p:ℝ)
  have ht₀ : 0 < t := by unfold t; positivity
  let z := C (R/t)*X
  let y := C Δ*z^2
  let P := X^(p-1)*z^4*(C a+C b*z)^2*(1-C A*y+C B*y^2)*C (exp (p*τ/2))
  have hi := integrable_poly (show 0 < (1-τ*R^2)/2 by linarith) P
  have hm : Continuous (kernel p τ R Δ A B a b) := by unfold kernel value poly; fun_prop
  apply hi.integrableOn.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr₀ : 0 ≤ r := le_of_lt hr
  rw [Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg h hr₀ _ _ _ _ _ _)]
  let x := R*(r/t)
  have hx : 0 ≤ x := by unfold x; positivity
  have he : -(1/2)*r^2+p*τ*(x-1)^2/2 ≤ p*τ/2 + -((1-τ*R^2)/2)*r^2 := by
    have hxx : (p:ℝ)*x^2 = R^2*r^2 := by
      unfold x
      rw [mul_pow,div_pow,show t^2 = p from sq_sqrt hp.le]
      field_simp
    linarith only [congrArg (fun a => τ*a) hxx,show 0 ≤ (p:ℝ)*τ*x by positivity]
  have hz : z.eval r = x := by simp only [z,eval_mul,eval_C,eval_X,x]; ring
  simp only [P,y,eval_mul,eval_pow,eval_add,eval_one,eval_sub,eval_C,eval_X,hz]
  have hi' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he)
    (show 0 ≤ r^(p-1)*x^4*(a+b*x)^2*poly A B (Δ*x^2) by
      have := h.nonneg (Δ*x^2)
      positivity)
  rw [exp_add,exp_add] at hi'
  unfold poly at hi'
  unfold kernel value poly
  change r^(p-1)*exp (-(1/2)*r^2)*(x^4*(a+b*x)^2*_*exp (p*τ*(x-1)^2/2)) ≤ _
  linarith only [hi']

private def base (p : ℕ) (τ R : ℝ) :=
  (√(p:ℝ))^(p-1) * exp (-(p:ℝ)/2) * (R^4*exp (p*τ*(R-1)^2/2))

private def precision (τ R : ℝ) := 1-τ*(min R 1)^2/2

private lemma regroup (t g R e u v x y z w : ℝ) :
    (t*g*(R*e))^2*(u*v*(x*y*z))*w =
    t^2*R^2*u*(g^2*e^2*v*w)*(x*y)*z := by ring

set_option maxHeartbeats 300000 in
private lemma pair_identity (hp : 0 < (p:ℝ)) (h : Allowed A B c)
    (τ R Δ a b y u : ℝ) (hu : y = √(p:ℝ)*u) (hz : u^2 < 1) :
    let t := √(p:ℝ)
    let M := √((1-u^2)^(p+3)*exp ((p:ℝ)*u^2))
    let L := |(a+b*R)^2-b^2*R^2*u^2|
    let D := √(poly A B (Δ*R^2*(1+u)^2) * poly A B (Δ*R^2*(1-u)^2))
    base p τ R * (M * (L * D)) * exp (-(1-τ*R^2/2)*y^2) =
      √(kernel p τ R Δ A B a b (t+y) * kernel p τ R Δ A B a b (t-y)) := by
  intro t M L D
  have ht : 0 < t := sqrt_pos.mpr hp
  have ht' : t^2 = p := sq_sqrt hp.le
  have h₁ : 0 < t+y := by rw [hu]; change 0 < t+t*u; nlinarith [mul_pos ht (show 0 < 1+u by nlinarith)]
  have h₂ : 0 < t-y := by rw [hu]; change 0 < t-t*u; nlinarith [mul_pos ht (show 0 < 1-u by nlinarith)]
  apply (sq_eq_sq₀ (by unfold base; positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt (mul_nonneg (kernel_nonneg h h₁.le _ _ _ _ _ _) (kernel_nonneg h h₂.le _ _ _ _ _ _)),
    mul_pow,mul_pow (base _ _ _),mul_pow M,mul_pow L]
  have hM : M^2 = (1-u^2)^(p+3)*exp ((p:ℝ)*u^2) :=
    sq_sqrt (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz.le) _) (exp_pos _).le)
  have hD : D^2 = poly A B (Δ*R^2*(1+u)^2) * poly A B (Δ*R^2*(1-u)^2) :=
    sq_sqrt (mul_nonneg (h.nonneg _) (h.nonneg _))
  have hL : L^2 = (a+b*(R*(1+u)))^2 * (a+b*(R*(1-u)))^2 := by
    unfold L
    rw [sq_abs]
    ring
  have hpow : (t+y)^(p-1)*(t-y)^(p-1) * ((R*(1+u))^4*(R*(1-u))^4) =
      (t^(p-1))^2*(R^4)^2*(1-u^2)^(p+3) := by
    rw [← mul_pow,show (t+y)*(t-y) = t^2*(1-u^2) by rw [hu]; change (t+t*u)*(t-t*u) = _; ring,
      mul_pow,← pow_mul,show p+3 = p-1+4 by
        have : 0 < p := by exact_mod_cast hp
        omega,pow_add]
    rw [mul_comm 2 (p-1),pow_mul]
    ring
  have hexp : exp (-(1/2)*(t+y)^2)*exp (p*τ*(R*(1+u)-1)^2/2)*
      (exp (-(1/2)*(t-y)^2)*exp (p*τ*(R*(1-u)-1)^2/2)) =
      exp (-(p:ℝ)/2)^2*exp (p*τ*(R-1)^2/2)^2*exp ((p:ℝ)*u^2)*
      exp (-(1-τ*R^2/2)*y^2)^2 := by
    simp only [← Real.exp_nat_mul,← exp_add]
    congr 1
    rw [show y = t*u from hu]
    push_cast
    ring_nf
    simp only [ht']
    ring
  have he₁ : (t+y)/√(p:ℝ) = 1+u := by rw [hu]; change (t+t*u)/t = _; field_simp
  have he₂ : (t-y)/√(p:ℝ) = 1-u := by rw [hu]; change (t-t*u)/t = _; field_simp
  rw [hM,hD,hL]
  simp only [kernel,value,he₁,he₂,show Δ*(R*(1+u))^2 = Δ*R^2*(1+u)^2 by ring,
    show Δ*(R*(1-u))^2 = Δ*R^2*(1-u)^2 by ring]
  calc
    _ = ((t^(p-1))^2*(R^4)^2*(1-u^2)^(p+3)) *
        (exp (-(p:ℝ)/2)^2*exp (p*τ*(R-1)^2/2)^2*exp ((p:ℝ)*u^2)*
          exp (-(1-τ*R^2/2)*y^2)^2) *
        ((a+b*(R*(1+u)))^2 * (a+b*(R*(1-u)))^2) *
        (poly A B (Δ*R^2*(1+u)^2) * poly A B (Δ*R^2*(1-u)^2)) := by
      exact regroup _ _ _ _ _ _ _ _ _ _
    _ = _ := by rw [← hpow,← hexp]; ac_rfl

private lemma pair_bound (hp : 199 ≤ (p:ℝ)) (ht : 0 ≤ τ) (hR : 0 < R)
    (h : Allowed A B c) (hx : Δ*R^2 ≤ Δ)
    {a b : ℝ} (hab : b^2*R^2 ≤ 6.7*(a+b*R)^2) (y : ℝ) :
    let f := (Ioi 0).indicator (kernel p τ R Δ A B a b)
    let t := √(p:ℝ)
    base p τ R * ((a+b*R)^2*minimum A B Δ) * lower p (precision τ R) (8.2+c) y ≤
      (f (t+y) + f (t-y))/2 := by
  intro f t
  have hp₀ : 0 < (p:ℝ) := by linarith
  have ht₀ : 0 < t := sqrt_pos.mpr hp₀
  have hc : 0 ≤ c := by rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
  have hm : 0 ≤ minimum A B Δ := h.nonneg _
  have hb : 0 ≤ base p τ R := by unfold base; positivity
  have hf (x : ℝ) : 0 ≤ f x := by
    unfold f
    by_cases h' : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem h']
      exact kernel_nonneg h (le_of_lt h') _ _ _ _ _ _
    rw [indicator_of_notMem h']
  let u := y/t
  have hu : y = t*u := by unfold u; field_simp
  have he : ((8.2+c)*y^2+y^4/2)/p =
      (3/2*u^2+(p:ℝ)/2*(u^2)^2)+(6.7*u^2+c*u^2) := by
    rw [hu,mul_pow,mul_pow,show t^4 = (p:ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,
      show t^2 = p from sq_sqrt hp₀.le],show t^2 = p from sq_sqrt hp₀.le]
    field_simp
    ring
  unfold lower
  rw [he]
  by_cases hz : u^2 < 1
  · have hlin : (a+b*R)^2*(1-6.7*u^2) ≤ |(a+b*R)^2-b^2*R^2*u^2| := by
      refine le_trans ?_ (le_abs_self _)
      linarith only [mul_le_mul_of_nonneg_right hab (sq_nonneg u)]
    have hl := combine_scaled (by positivity) (by positivity) (abs_nonneg _) (sqrt_nonneg _)
      (sq_nonneg _) hm hlin (poly_pair h hx u)
    have hmid := middle (p := p) (by linarith) (sq_nonneg u) hz
    rw [← one_mul (1-_) ] at hmid
    have hcomb := combine_scaled (by positivity) (by positivity) (sqrt_nonneg _)
      (mul_nonneg (abs_nonneg _) (sqrt_nonneg _)) zero_le_one (mul_nonneg (sq_nonneg _) hm)
      hmid hl
    rw [one_mul] at hcomb
    have hq : exp (-precision τ R*y^2) ≤ exp (-(1-τ*R^2/2)*y^2) := by
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
      unfold precision
      have := pow_le_pow_left₀ (show 0 ≤ min R 1 by positivity) (min_le_left R 1) 2
      linarith only [mul_le_mul_of_nonneg_left this ht]
    rw [← mul_assoc, mul_assoc (base _ _ _) _ (1-_)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hcomb hb) hq (exp_pos _).le
      (mul_nonneg hb (by positivity))).trans ?_
    rw [pair_identity hp₀ h τ R Δ a b y u hu hz]
    have h₁ : t+y ∈ Ioi (0:ℝ) := by
      rw [mem_Ioi,hu]
      nlinarith [mul_pos ht₀ (show 0 < 1+u by nlinarith)]
    have h₂ : t-y ∈ Ioi (0:ℝ) := by
      rw [mem_Ioi,hu]
      nlinarith [mul_pos ht₀ (show 0 < 1-u by nlinarith)]
    have hsum := add_nonneg (hf (t+y)) (hf (t-y))
    unfold f at hsum ⊢
    rw [indicator_of_mem h₁,indicator_of_mem h₂] at hsum ⊢
    exact (sqrt_le_iff.mpr ⟨by positivity,by
      nlinarith only [sq_nonneg (kernel p τ R Δ A B a b (t+y) -
        kernel p τ R Δ A B a b (t-y))]⟩)
  have hneg : 1-((3/2*u^2+(p:ℝ)/2*(u^2)^2)+(6.7*u^2+c*u^2)) ≤ 0 := by
    linarith only [not_lt.mp hz,show 0 ≤ (p:ℝ)/2*(u^2)^2 by positivity,
      show 0 ≤ c*u^2 by positivity]
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg hneg (exp_pos _).le)).trans
    (div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num))

private lemma log_near {x : ℝ} (hx : 0.8 ≤ x) : x-1-1.25*(x-1)^2 ≤ log x := by
  have hx' : 0 < x := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hx')
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x-1))]

/-- At small radii the tilt alone pays for seven powers of R. -/
private lemma small_R (hp : 199 ≤ (p:ℝ)) (ht : 5/7 ≤ τ)
    (hR : 0 < R) (hl : 1 ≤ (p:ℝ)*R^2) (hu : R ≤ 0.8) :
    0 ≤ p*τ*(R-1)^2/2+7*log R := by
  have hs : 0 < √R := sqrt_pos.mpr hR
  have hx : R ≤ √R := (le_sqrt hR.le hR.le).mpr (by nlinarith)
  have he : 39.8 ≤ (p:ℝ)*(√R+R)*(1-R) := by
    rcases le_total R 0.125 with ha|ha
    · have h₁ : 14 ≤ (p:ℝ)*R := by
        have h₀ : (p:ℝ) ≤ (p:ℝ)^2*R^2 := by
          linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p : 0 ≤ (p:ℝ))]
        nlinarith [show 0 ≤ (p:ℝ)*R by positivity]
      have h₂ : 2.5*R ≤ √R := (le_sqrt (by positivity) hR.le).mpr (by nlinarith)
      have h₃ : 49 ≤ (p:ℝ)*(√R+R) := by
        linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg p : 0 ≤ (p:ℝ))]
      nlinarith only [mul_le_mul h₃ (show 0.875 ≤ 1-R by linarith)
        (by norm_num) (by positivity)]
    have h₁ : 0.2 ≤ (√R+R)*(1-R) := by
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ 1-R by linarith)]
    linarith only [mul_le_mul hp h₁ (by norm_num) (by positivity)]
  have h₁ : 28 ≤ (p:ℝ)*τ*(√R+R)*(1-R) := by
    linarith only [mul_le_mul ht he (by norm_num) (by linarith)]
  have h₂ : -2*(1-R) ≤ (√R+R)*log R := by
    have hg := one_sub_inv_le_log_of_pos hs
    rw [log_sqrt hR.le] at hg
    have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ √R*(1+√R) by positivity)
    rw [show √R*(1+√R)*(1-(√R)⁻¹) = R-1 by
      field_simp
      nlinarith [sq_sqrt hR.le]] at hm
    rw [show √R*(1+√R) = √R+R by nlinarith [sq_sqrt hR.le]] at hm
    linarith only [hm]
  apply nonneg_of_mul_nonneg_right _ (show 0 < √R+R by positivity)
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1-R by linarith)]

private lemma shape_square (hp : 199 ≤ (p:ℝ)) (ht : 5/7 ≤ τ)
    (hR : 0 < R) (hl : 1 ≤ (p:ℝ)*R^2) (hu : R^2 ≤ 7/6) :
    -1/(p:ℝ) ≤ p*τ*(R-1)^2/2 + 4*log R + 2*log (3-2*R) + log (min R 1) := by
  rw [neg_div]
  have hp₀ : 0 < (p:ℝ) := by linarith
  rcases le_total R 0.8 with hm|hm
  · rw [min_eq_left (show R ≤ 1 by linarith)]
    linarith only [small_R hp ht hR hl hm,log_le_log hR (show R ≤ 3-2*R by linarith),
      show 0 < 1/(p:ℝ) by positivity]
  have h₁ := log_near hm
  have h₂ := log_near (show 0.8 ≤ 3-2*R by nlinarith)
  have h₃ : (p:ℝ)/4+16.25 ≤ p*τ/2 := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (R-1))
  rcases le_total R 1 with h|h
  · rw [min_eq_left h]
    have h₅ : 0 ≤ 1/(p:ℝ)+(R-1)+p/4*(R-1)^2 := by
      field_simp
      linarith only [sq_nonneg ((p:ℝ)*(R-1)+2)]
    linarith only [h₁,h₂,h₄,h₅]
  rw [min_eq_right h,log_one]
  linarith only [h₁,h₂,h₄,sq_nonneg (R-1),show 0 ≤ (p:ℝ)*(R-1)^2 by positivity,
    show 0 < 1/(p:ℝ) by positivity]

private lemma shape_cube (hp : 399 ≤ (p:ℝ)) (ht : 5/7 ≤ τ)
    (hR : 0 < R) (hl : 1 ≤ (p:ℝ)*R^2) :
    -37/(p:ℝ) ≤ p*τ*(R-1)^2/2 + 4*log R + 2*log R + log (min R 1) := by
  rw [neg_div]
  have hp₀ : 0 < (p:ℝ) := by linarith
  rcases le_total R 1 with h|h
  · rw [min_eq_left h]
    rcases le_total R 0.8 with hm|hm
    · linarith only [small_R (by linarith : 199 ≤ (p:ℝ)) ht hR hl hm,
        show 0 < 37/(p:ℝ) by positivity]
    have h₁ : (p:ℝ)/3+8.75 ≤ p*τ/2 := by nlinarith
    have h₂ : 0 ≤ 37/(p:ℝ)+7*(R-1)+p/3*(R-1)^2 := by
      field_simp
      linarith only [sq_nonneg (2*(p:ℝ)*(R-1)+21)]
    linarith only [log_near hm,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (R-1)),h₂]
  rw [min_eq_right h,log_one]
  have ht₀ : 0 < τ := by linarith
  linarith only [log_nonneg h,show 0 ≤ (p:ℝ)*τ*(R-1)^2 by positivity,
    show 0 < 37/(p:ℝ) by positivity]

private lemma precision_bound (hR : 0 < R) (ht : τ ≤ 1) :
    1/2 ≤ precision τ R ∧
    min R 1 / √(1-τ/2) ≤ 1/√(precision τ R) := by
  let m := min R 1
  have hm : 0 < m := by unfold m; positivity
  have hm₁ : m ≤ 1 := min_le_right _ _
  have h₂ : m^2 ≤ 1 := by nlinarith
  have h₃ : 1/2 ≤ precision τ R := by
    change 1/2 ≤ 1-τ*m^2/2
    nlinarith
  have h₄ : m^2*precision τ R ≤ 1-τ/2 := by
    change m^2*(1-τ*m^2/2) ≤ _
    have h₅ : 0 ≤ 1-τ*(1+m^2)/2 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr h₂) h₅]
  have hh : 0 < 1-τ/2 := by linarith
  have hq : 0 < precision τ R := by linarith
  refine ⟨h₃, (div_le_div_iff₀ (sqrt_pos.mpr hh) (sqrt_pos.mpr hq)).mpr ?_⟩
  change m * _ ≤ _
  rw [one_mul,← sqrt_sq hm.le,← sqrt_mul (sq_nonneg m)]
  exact sqrt_le_sqrt h₄

private lemma loss (hp : 199 ≤ (p:ℝ)) (h : Allowed A B c) :
    exp (-(10.6+c)/p) ≤ 1-(8.2+c+3/2)/p := by
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hc : c = 0 ∨ c = 3 := h.elim (fun a => .inl a.2.2) (fun a => .inr a.2.2)
  have hj : 0 < 1-(8.2+c+3/2)/p := sub_pos.mpr ((div_lt_one hp₀).mpr (by rcases hc with h|h <;> linarith))
  rw [← log_le_log_iff (exp_pos _) hj,log_exp]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos hj)
  let z := 8.2+c+3/2
  have h₁ : 0 < (p:ℝ)-z := by unfold z; rcases hc with h|h <;> linarith
  rw [show 1-(8.2+c+3/2)/p = ((p:ℝ)-z)/p by unfold z; field_simp,
    inv_div,show 1-(p:ℝ)/(p-z) = -z/(p-z) by field_simp; ring,
    div_le_div_iff₀ hp₀ h₁]
  unfold z
  rcases hc with h|h <;> rw [h] <;> linarith

private lemma scale_bound {a b d : ℝ} (hp : 199 ≤ (p:ℝ)) (hR : 0 < R)
    (ht : τ ≤ 1) (h : Allowed A B c) (ha : 0 < a+b*R)
    (hs : -d/p ≤ p*τ*(R-1)^2/2+4*log R+2*log (a+b*R)+log (min R 1)) :
    exp (-(11+c+d)/p) / √(1-τ/2) * radialConstant p ≤
    base p τ R * (a+b*R)^2 * ((1-(8.2+c+3/2)/p)*√(π/precision τ R)) := by
  have hp₀ : 0 < (p:ℝ) := by linarith
  have hm : 0 < min R 1 := by positivity
  have hh : 0 < 1-τ/2 := by linarith
  obtain ⟨hq,hq'⟩ := precision_bound hR ht
  have hq₀ : 0 < precision τ R := by linarith
  have hs' : exp (-d/p) ≤ R^4*exp (p*τ*(R-1)^2/2)*(a+b*R)^2*min R 1 := by
    rw [← log_le_log_iff (exp_pos _) (by positivity)]
    simp (disch := positivity) only [log_mul,log_exp,log_pow]
    push_cast
    linarith only [hs]
  have hl := loss hp h
  have h₁ : exp (-(11+c+d)/p) * exp (1/(3*(p:ℝ))) ≤
      exp (-d/p)*exp (-(10.6+c)/p) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    field_simp
    linarith
  let C := (√(p:ℝ))^(p-1)*exp (-(p:ℝ)/2)*√π
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (normalization (show 0 < p by exact_mod_cast hp₀))
    (by positivity)) ?_
  calc
    _ = exp (-(11+c+d)/p)*exp (1/(3*(p:ℝ))) * (C/√(1-τ/2)) := by unfold C; ring
    _ ≤ (R^4*exp (p*τ*(R-1)^2/2)*(a+b*R)^2*min R 1)*(1-(8.2+c+3/2)/p) *
        (C/√(1-τ/2)) := mul_le_mul_of_nonneg_right
          (h₁.trans (mul_le_mul hs' hl (exp_pos _).le (by positivity))) (by positivity)
    _ = C * (R^4*exp (p*τ*(R-1)^2/2)*(a+b*R)^2) * (1-(8.2+c+3/2)/p) *
        (min R 1/√(1-τ/2)) := by ring
    _ ≤ C * (R^4*exp (p*τ*(R-1)^2/2)*(a+b*R)^2) * (1-(8.2+c+3/2)/p) *
        (1/√(precision τ R)) := mul_le_mul_of_nonneg_left hq'
          (mul_nonneg (by positivity) ((exp_pos _).le.trans hl))
    _ = _ := by rw [sqrt_div pi_pos.le]; unfold base C; ring

private lemma comparison {a b d : ℝ} (hp : 199 ≤ (p:ℝ)) (hR : 0 < R)
    (ht : τ ∈ Icc (5/7) 1) (hτ : τ*R^2 < 1) (h : Allowed A B c)
    (hx : Δ*R^2 ≤ Δ) (ha : 0 < a+b*R) (hab : b^2*R^2 ≤ 6.7*(a+b*R)^2)
    (hs : -d/p ≤ p*τ*(R-1)^2/2+4*log R+2*log (a+b*R)+log (min R 1)) :
    minimum A B Δ * exp (-(11+c+d)/p) / √(1-τ/2) ≤
      chi p (value p τ R Δ A B a b) := by
  have hp₀ : 0 < (p:ℝ) := by linarith
  have ht₀ : 0 ≤ τ := by linarith [ht.1]
  have hm := (h.minimum_pos Δ).le
  have hb : 0 ≤ base p τ R := by unfold base; positivity
  have hc : 0 ≤ c := by rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
  have hi := (integrable_kernel hp₀ ht₀ hR hτ h Δ a b).integrable_indicator measurableSet_Ioi
  have hl := integrate_pair (t := √(p:ℝ)) (c := 8.2+c)
    (C := base p τ R * ((a+b*R)^2*minimum A B Δ)) hi hp₀ (by positivity)
    (by positivity) (precision_bound hR ht.2).1 (pair_bound hp ht₀ hR h hx hab)
  rw [integral_indicator measurableSet_Ioi] at hl
  rw [chi,le_div_iff₀ (radialConstant_pos _)]
  refine le_trans ?_ hl
  have he := mul_le_mul_of_nonneg_left (scale_bound hp hR ht.2 h ha hs) hm
  rw [mul_div_assoc,mul_assoc (minimum _ _ _) _ (radialConstant _)]
  refine he.trans_eq ?_
  ring

variable {w S v : ℝ}

private lemma parameters (hp : 199 ≤ (p:ℝ)) (hw : 5 ≤ w) (hS : S ∈ Icc (1:ℝ) 2)
    (hv : v ∈ Icc (1:ℝ) p) :
    let τ := w/(w+S)
    let R := √((w+S)/(w+v))
    0 < R ∧ 1 ≤ (p:ℝ)*R^2 ∧ R^2 ≤ 7/6 ∧ τ ∈ Icc (5/7) 1 ∧ τ*R^2 < 1 ∧
      (v-S)*R^2 ≤ v-S := by
  have hw₀ : 0 < w := by linarith
  have hs : 0 < S := by linarith [hS.1]
  have hv₀ : 0 < v := by linarith [hv.1]
  dsimp only
  rw [sq_sqrt (by positivity)]
  refine ⟨by positivity,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [hv.2,hS.1]
  · rw [div_le_iff₀ (by positivity)]
    linarith [hS.2,hv.1]
  · rw [le_div_iff₀ (by positivity)]
    linarith [hS.2]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_mul_div_cancel₀ (by positivity),div_lt_one (by positivity)]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (v-S)]

/-- The conditional estimate (sig:radial) for the squared displacement.
The constant weight has cost 12 (also valid in A); a quadratic has cost 15. -/
theorem radial (hp : 199 ≤ (p:ℝ)) (hw : 5 ≤ w) (hS : S ∈ Icc (1:ℝ) 2)
    (hv : v ∈ Icc (1:ℝ) p) (h : Allowed A B c) :
    let τ := w/(w+S)
    let R := √((w+S)/(w+v))
    minimum A B (v-S) * exp (-(12+c)/p) / √(1-τ/2) ≤
      chi p (fun r => let x := R*(r/√(p:ℝ))
                      x^4*(1-2*(x-1))^2*poly A B ((v-S)*x^2)*exp (p*τ*(x-1)^2/2)) := by
  intro τ R
  obtain ⟨hR,hl,hu,ht,hτ,hx⟩ := parameters hp hw hS hv
  change 0 < R at hR
  change R^2 ≤ 7/6 at hu
  have hr : R ≤ 1.0802 := by nlinarith
  have ha : 0 < 3+(-2)*R := by linarith
  have hab : (-2:ℝ)^2*R^2 ≤ 6.7*(3+(-2)*R)^2 := by
    nlinarith [sq_nonneg (R-1.0802)]
  have hs := shape_square hp ht.1 hR hl hu
  rw [show 3-2*R = 3+(-2)*R by ring] at hs
  have hc := comparison hp hR ht hτ h hx ha hab hs
  rw [show 11+c+1 = 12+c by ring] at hc
  refine hc.trans_eq ?_
  apply congrArg (chi p)
  funext r
  simp only [value]
  rw [show 1-2*(R*(r/√(p:ℝ))-1) = 3+(-2)*(R*(r/√(p:ℝ))) by ring]

/-- The sixth-power variant used for the negative cubic displacement in A. -/
theorem radial_cube (hp : 399 ≤ (p:ℝ)) (hw : 5 ≤ w) (hS : S ∈ Icc (1:ℝ) 2)
    (hv : v ∈ Icc (1:ℝ) p) :
    let τ := w/(w+S)
    let R := √((w+S)/(w+v))
    exp (-49/p) / √(1-τ/2) ≤
      chi p (fun r => let x := R*(r/√(p:ℝ))
                      x^6*exp (p*τ*(x-1)^2/2)) := by
  intro τ R
  have hp' : 199 ≤ (p:ℝ) := by linarith
  obtain ⟨hR,hl,_,ht,hτ,hx⟩ := parameters hp' hw hS hv
  have h : Allowed 0 0 0 := Or.inl ⟨rfl,rfl,rfl⟩
  have ha : 0 < 0+1*R := by rw [one_mul,zero_add]; exact hR
  have hab : (1:ℝ)^2*R^2 ≤ 6.7*(0+1*R)^2 := by nlinarith [sq_nonneg R]
  have hc := comparison hp' hR ht hτ h hx ha hab (d := 38) (by
    rw [one_mul,zero_add]
    refine le_trans ?_ (shape_cube hp ht.1 hR hl)
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
  norm_num only [minimum,poly,zero_mul,sub_zero,add_zero,one_mul] at hc
  refine hc.trans_eq ?_
  apply congrArg (chi p)
  funext r
  simp only [value,poly,one_mul,zero_add,zero_mul,sub_zero,add_zero,mul_one]
  ring

end SphericalCovering.SignedRegularRadial

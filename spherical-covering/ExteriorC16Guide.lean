module

public import ExteriorC14Arithmetic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Set Finset Diagonal Slope C14 Filter Topology

/-! The even series in (C14) and the quadratic guide in (C16). Orders
are exclusive, so order 182 retains exactly the powers through 180 in
`res80.cpp`. We differentiate the same polynomial for both numerators. -/

def offset : Strip → ℚ
  | .first => 83/100
  | .second | .third => 89/100

def guideCoef (s : Strip) (γ : ℚ) : ℕ → ℚ
  | 0 => 1 + γ * offset s ^ 2
  | 1 => -2 * γ * offset s
  | 2 => γ
  | _ => 0

lemma guide_exact (s : Strip) (γ : ℚ) (T : ℝ) :
    guide s γ T = ∑ i ∈ range 3, (guideCoef s γ i:ℝ)*T^i := by
  have he : (offset s:ℝ) = (row s).ζ := by cases s <;> norm_num [offset,row]
  simp only [guide,sum_range_succ,range_zero,sum_empty,guideCoef,Rat.cast_add,Rat.cast_one,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_ofNat,he]
  ring

def Gcoef (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | l+2 => (1+((l:ℚ)-1)*t)/(l+2) * Gcoef t l

lemma Gcoef_step (t : ℚ) (l : ℕ) : Gcoef t (l+2) = ratio t 0 0 l * Gcoef t l := by
  rw [Gcoef,ratio]
  push_cast
  field_simp
  ring

lemma Gcoef_odd (t : ℚ) (k : ℕ) : Gcoef t (2*k+1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1)+1=2*k+1+2 by omega,Gcoef,ih,mul_zero]

noncomputable section

variable {n j k : ℕ} {x u : ℝ}

def Gseries (n k : ℕ) (x : ℝ) := ∑ l ∈ range k, (Gcoef (invDim n) l:ℝ)*x^l

lemma deriv_Gseries (n k : ℕ) (x : ℝ) :
    deriv (Gseries n (k+1)) x =
      ∑ l ∈ range k, ((l:ℝ)+1)*(Gcoef (invDim n) (l+1):ℝ)*x^l := by
  have he : Gseries n (k+1) = fun u =>
      (∑ l ∈ range k, (Gcoef (invDim n) (l+1):ℝ)*u^(l+1)) + 1 := by
    ext u
    simp [Gseries,sum_range_succ',Gcoef]
  rw [he]
  apply HasDerivAt.deriv
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro l _
  refine (((hasDerivAt_id' x).pow (l+1)).const_mul _).congr_deriv ?_
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

/-- Differentiate first in `u = x²`. The j-th shifted function has the
same base with its exponent lowered by j, including at the origin. -/
private def F (n j : ℕ) (u : ℝ) := (1-u/(n:ℝ)) ^ (-((n:ℝ)-1)/2-j)
private def b (n j : ℕ) := (((n:ℝ)-1)/2+j)/n

private def a (n : ℕ) : ℕ → ℕ → ℝ
  | _,0 => 1
  | j,k+1 => b n j * a n (j+1) k / (k+1:ℝ)

private def P (n j k : ℕ) (u : ℝ) := ∑ l ∈ range k, a n j l * u^l

private lemma a_step (n j k : ℕ) :
    a n j (k+1) = b n (j+k) / (k+1:ℝ) * a n j k := by
  induction k generalizing j with
  | zero => simp [a]
  | succ k ih =>
    rw [a]
    conv_rhs => rw [a]
    rw [ih (j+1),show j+1+k = j+(k+1) by omega]
    push_cast
    ring

private lemma a_even (hn : 0 < (n:ℝ)) (k : ℕ) : (Gcoef (invDim n) (2*k):ℝ) = a n 0 k := by
  induction k with
  | zero => simp [Gcoef,a]
  | succ k ih =>
    rw [Nat.mul_succ,Gcoef,Rat.cast_mul,ih,a_step]
    unfold invDim b
    push_cast
    field_simp
    ring

private lemma even_series (hn : 0 < (n:ℝ)) (k : ℕ) :
    Gseries n (2*k) = fun x => P n 0 k (x^2) := by
  ext x
  induction k with
  | zero => simp [Gseries,P]
  | succ k ih =>
    rw [Nat.mul_succ,Gseries,sum_range_succ,sum_range_succ,Gcoef_odd,Rat.cast_zero,zero_mul,
      add_zero,a_even hn,pow_mul]
    rw [Gseries,P] at ih
    rw [P,sum_range_succ,ih]

private lemma F_deriv (j : ℕ) (hu : 0 < 1-u/(n:ℝ)) :
    HasDerivAt (F n j) (b n j * F n (j+1) u) u := by
  have h := ((hasDerivAt_id' u).div_const (n:ℝ)).const_sub 1
  refine (h.rpow_const (p := -((n:ℝ)-1)/2-j) (.inl hu.ne')).congr_deriv ?_
  unfold F b
  push_cast
  rw [sub_add_eq_sub_sub]
  ring

private lemma P_deriv (n j k : ℕ) (u : ℝ) :
    HasDerivAt (P n j (k+1)) (b n j * P n (j+1) k u) u := by
  have he : P n j (k+1) = fun v =>
      (∑ l ∈ range k, a n j (l+1)*v^(l+1)) + 1 := by
    ext v
    rw [P,sum_range_succ']
    simp [a]
  rw [he,P,Finset.mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro l _
  refine (((hasDerivAt_id' u).pow (l+1)).const_mul _).congr_deriv ?_
  rw [a,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

private lemma base_pos (hn : 41 ≤ (n:ℝ)) (hu : u ≤ 4.41) : 0 < 1-u/(n:ℝ) :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))

private lemma b_bounds (hn : 41 ≤ (n:ℝ)) (hj : j ≤ 91) : 0 ≤ b n j ∧ b n j ≤ 3 := by
  have hj' : (j:ℝ) ≤ 91 := by exact_mod_cast hj
  have hp : 0 < (n:ℝ) := by linarith
  unfold b
  constructor
  · exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) hp.le
  rw [div_le_iff₀ hp]
  linarith

private lemma F_bound (hn : 41 ≤ (n:ℝ)) (hj : j ≤ 91) (hu : u ≤ 4.41) :
    |F n j u| ≤ 3^16 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv := base_pos hn hu
  have ht : 0 < (n:ℝ)-u := by linarith
  have hq : 0 ≤ ((n:ℝ)-1)/2+j := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at h
  have h₁ : ((1-u/(n:ℝ))⁻¹-1)*(((n:ℝ)-1)/2+j) ≤ 16 := by
    rw [show (1-u/(n:ℝ))⁻¹-1 = u/(n-u) by field_simp;ring,
      div_mul_eq_mul_div,div_le_iff₀ ht]
    refine (mul_le_mul_of_nonneg_right hu hq).trans ?_
    have hj' : (j:ℝ) ≤ 91 := by exact_mod_cast hj
    linarith
  rw [F,Real.rpow_def_of_pos hv,abs_of_pos (exp_pos _)]
  refine le_trans (b := exp 16) (Real.exp_le_exp.mpr ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right h hq,h₁]
  have he : exp 16 = exp 1 ^ 16 := by rw [← Real.exp_nat_mul];norm_num
  rw [he]
  exact pow_le_pow_left₀ (exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) _

/-- A single majorant works for all three shifted series. No numerical
evaluation of a nonintegral power is part of the certificate. -/
private def bound (k : ℕ) (u : ℝ) := 3^16*3^k / (k.factorial:ℝ) * u^k

private lemma bound_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (bound (k+1)) (3 * bound k u) u := by
  refine (((hasDerivAt_id' u).pow (k+1)).const_mul _).congr_deriv ?_
  rw [bound,Nat.factorial_succ,pow_succ (3:ℝ) k,Nat.add_sub_cancel]
  push_cast
  field_simp

private lemma error (hn : 41 ≤ (n:ℝ)) (hjk : j+k ≤ 91) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 4.41) :
    |F n j u - P n j k u| ≤ bound k u := by
  induction k generalizing j u with
  | zero => simpa [P,bound] using F_bound hn (by omega : j ≤ 91) hu₁
  | succ k ih =>
    let D (v : ℝ) := F n j v - P n j (k+1) v
    let d (v : ℝ) := b n j * F n (j+1) v - b n j * P n (j+1) k v
    have hd (v : ℝ) (hv : v ∈ Icc 0 u) : HasDerivAt D (d v) v :=
      (F_deriv j (base_pos hn (hv.2.trans hu₁))).sub (P_deriv n j k v)
    have hb (v : ℝ) (hv : v ∈ Icc 0 u) : |d v| ≤ 3 * bound k v := by
      obtain ⟨hb₀,hb₁⟩ := b_bounds hn (by omega : j ≤ 91)
      unfold d
      rw [← mul_sub,abs_mul,abs_of_nonneg hb₀]
      exact mul_le_mul hb₁ (ih (by omega : j+1+k ≤ 91) hv.1 (hv.2.trans hu₁))
        (abs_nonneg _) (by norm_num)
    have mono {f f' : ℝ → ℝ} (hf : ∀ v ∈ Icc 0 u, HasDerivAt f (f' v) v)
        (h : ∀ v ∈ Icc 0 u, 0 ≤ f' v) : f 0 ≤ f u := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hf v (interior_subset hv)).differentiableAt.differentiableWithinAt)
        (fun v hv => by rw [(hf v (interior_subset hv)).deriv];exact h v (interior_subset hv))
        (left_mem_Icc.mpr hu₀) (right_mem_Icc.mpr hu₀) hu₀
    have hlo := mono (f := fun v => bound (k+1) v + D v) (f' := fun v => 3*bound k v+d v)
      (fun v hv => (bound_deriv k v).add (hd v hv))
      (fun v hv => by linarith only [(abs_le.mp (hb v hv)).1])
    have hhi := mono (f := fun v => bound (k+1) v - D v) (f' := fun v => 3*bound k v-d v)
      (fun v hv => (bound_deriv k v).sub (hd v hv))
      (fun v hv => sub_nonneg.mpr (abs_le.mp (hb v hv)).2)
    have hz : D 0 = 0 := by simp [D,F,P,sum_range_succ',a]
    have hz' : bound (k+1) 0 = 0 := by simp [bound]
    change |D u| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hlo,hhi,hz,hz']

private lemma small (hn : 41 ≤ (n:ℝ)) (hjk : j+k = 91) (hk : 89 ≤ k)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) : |F n j (x^2) - P n j k (x^2)| ≤ 1/10^28 := by
  have hu : x^2 ≤ 4.41 := (pow_le_pow_left₀ hx₀ hx₁ 2).trans (by norm_num)
  refine (error hn hjk.le (sq_nonneg x) hu).trans ?_
  have ht : k ≤ 91 := by omega
  have hc : 3^16*3^k*441^k*10^28 ≤ k.factorial*100^k := by
    interval_cases k <;> decide +kernel
  unfold bound
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hu k)
    (by positivity : 0 ≤ (3:ℝ)^16*3^k / (k.factorial:ℝ))).trans ?_
  rw [show (4.41:ℝ) = 441/100 by norm_num,div_pow,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast hc

private lemma sq_deriv (x : ℝ) : HasDerivAt (fun v : ℝ => v^2) (2*x) x := by
  refine ((hasDerivAt_id' x).pow 2).congr_deriv ?_
  norm_num

lemma G_deriv (h : 0 < 1-x^2/(n:ℝ)) : HasDerivAt (angularG₀ n) (Gx n x) x := by
  refine (((sq_deriv x).div_const (n:ℝ)).const_sub 1 |>.rpow_const
    (p := -((n:ℝ)-1)/2) (.inl h.ne')).congr_deriv ?_
  unfold Gx
  ring

private lemma gx_eq (n : ℕ) : Gx n = fun x => 2*x*(b n 0*F n 1 (x^2)) := by
  ext x
  unfold Gx b F
  push_cast
  ring

private lemma series_d (hn : 0 < (n:ℝ)) (k : ℕ) :
    deriv (Gseries n (2*(k+1))) = fun x => 2*x*(b n 0*P n 1 k (x^2)) := by
  ext x
  rw [even_series hn]
  exact ((P_deriv n 0 k (x^2)).comp x (sq_deriv x)).deriv.trans (mul_comm _ _)

private def jet (n : ℕ) (x p q : ℝ) := 2*b n 0*p + 4*x^2*b n 0*b n 1*q

private lemma jet_deriv {f : ℝ → ℝ} {q : ℝ} (h : HasDerivAt f (b n 1*q) (x^2)) :
    HasDerivAt (fun t => 2*t*(b n 0*f (t^2))) (jet n x (f (x^2)) q) x := by
  refine (((hasDerivAt_id' x).const_mul 2).mul
    ((h.comp (h := fun t : ℝ => t^2) x (sq_deriv x)).const_mul (b n 0))).congr_deriv ?_
  simp only [jet,Function.comp_apply]
  ring

lemma Gx_diff (h : 0 < 1-x^2/(n:ℝ)) : DifferentiableAt ℝ (Gx n) x := by
  rw [gx_eq]
  exact (jet_deriv (F_deriv 1 h)).differentiableAt

lemma Gseries_diff (n k : ℕ) (x : ℝ) : DifferentiableAt ℝ (Gseries n k) x := by
  unfold Gseries
  fun_prop

lemma Gseries_diff₂ (n k : ℕ) (x : ℝ) : DifferentiableAt ℝ (deriv (Gseries n (k+1))) x := by
  rw [funext (deriv_Gseries n k)]
  fun_prop

/-- Uniform error for the three scalar inputs to the diagonal jet. -/
theorem G_accuracy (hn : 41 ≤ (n:ℝ)) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2.1) :
    |angularG₀ n x-Gseries n 182 x| ≤ 1/10^24 ∧
    |Gx n x-deriv (Gseries n 182) x| ≤ 1/10^24 ∧
    |deriv (Gx n) x-deriv (deriv (Gseries n 182)) x| ≤ 1/10^24 := by
  have h := base_pos hn (show x^2 ≤ 4.41 from
    (pow_le_pow_left₀ hx₀ hx₁ 2).trans (by norm_num))
  have h₀ := small hn (by decide : 0+91 = 91) (by decide) hx₀ hx₁
  have h₁ := small hn (by decide : 1+90 = 91) (by decide) hx₀ hx₁
  have h₂ := small hn (by decide : 2+89 = 91) (by decide) hx₀ hx₁
  obtain ⟨hb,hb'⟩ := b_bounds hn (by decide : 0 ≤ 91)
  obtain ⟨hc,hc'⟩ := b_bounds hn (by decide : 1 ≤ 91)
  have hp : 0 ≤ 2*x*b n 0 := by positivity
  have hp' : 2*x*b n 0 ≤ 13 :=
    (mul_le_mul (by linarith : 2*x ≤ 4.2) hb' hb (by norm_num)).trans (by norm_num)
  have hq : 0 ≤ 4*x^2*b n 0*b n 1 := by positivity
  have hq' : 4*x^2*b n 0*b n 1 ≤ 160 :=
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx₀ hx₁ 2) (by norm_num : (0:ℝ) ≤ 4)) hb' hb (by norm_num))
      hc' hc (by norm_num)).trans (by norm_num)
  have hn' : 0 < (n:ℝ) := by linarith
  rw [show 182 = 2*(89+2) by decide,series_d hn',even_series hn',gx_eq]
  refine ⟨?_,?_,?_⟩
  · simpa only [F,Nat.cast_zero,sub_zero,angularG₀] using
      h₀.trans (by norm_num : (1:ℝ)/10^28 ≤ 1/10^24)
  · dsimp only
    rw [← mul_assoc,← mul_assoc,← mul_sub,abs_mul,abs_of_nonneg hp]
    exact (mul_le_mul hp' h₁ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [(jet_deriv (F_deriv 1 h)).deriv,(jet_deriv (P_deriv n 1 89 (x^2))).deriv,
    jet,jet,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*x^2*b n 0*b n 1),abs_of_nonneg hq,abs_of_nonneg (by positivity : 0 ≤ 2*b n 0)]
  exact (add_le_add (mul_le_mul (by linarith : 2*b n 0 ≤ 6) h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul hq' h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

/-- The two occurrences in (C16) take respectively two and one total
derivatives after restricting to the diagonal. These are unrestricted
derivatives, even at the endpoints. -/
theorem G_axis {s : Strip} {K : ℝ} (hs : s.Covers n K) :
    Two (fun t => angularG₀ n (axis n K t)-Gseries n 182 (axis n K t))
      (5/10^24) (5/10^24) (5/10^24) ∧
    One (fun t => Gx n (axis n K t)-deriv (Gseries n 182) (axis n K t))
      (5/10^24) (5/10^24) := by
  let v := Axis.speed n K
  let e₀ := fun t => angularG₀ n (axis n K t)-Gseries n 182 (axis n K t)
  let e₁ := fun t => Gx n (axis n K t)-deriv (Gseries n 182) (axis n K t)
  let e₂ := fun t => deriv (Gx n) (axis n K t)-deriv (deriv (Gseries n 182)) (axis n K t)
  obtain ⟨hv₀,hv⟩ := Axis.speed_bounds hs
  have hv₁ : v ≤ 2.1 := hv.trans (by cases s <;> norm_num [Axis.cut])
  have ht (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ axis n K t ∧ axis n K t ≤ 2.1 :=
    ⟨mul_nonneg hv₀ h.1,(mul_le_of_le_one_right hv₀ h.2).trans hv₁⟩
  have hp (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < 1-(axis n K t)^2/(n:ℝ) :=
    base_pos hs.1 ((pow_le_pow_left₀ (ht t h).1 (ht t h).2 2).trans (by norm_num))
  have hn (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ∀ᶠ u in 𝓝 t, 0 < 1-(axis n K u)^2/(n:ℝ) :=
    (continuousAt_const.sub (((Axis.axis_deriv t).continuousAt.pow 2).div_const _)).eventually
      (eventually_gt_nhds (hp t h))
  have d₀ (t : ℝ) (h : 0 < 1-(axis n K t)^2/(n:ℝ)) : HasDerivAt e₀ (e₁ t*v) t :=
    ((G_deriv h).sub (Gseries_diff n 182 _).hasDerivAt).comp t (Axis.axis_deriv t)
  have d₁ (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt e₁ (e₂ t*v) t :=
    ((Gx_diff (hp t h)).hasDerivAt.sub (Gseries_diff₂ n 181 _).hasDerivAt).comp t (Axis.axis_deriv t)
  have d₂ (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (deriv e₀) (e₂ t*v*v) t := by
    apply ((d₁ t h).mul_const v).congr_of_eventuallyEq
    filter_upwards [hn t h] with u hu
    exact (d₀ u hu).deriv
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
      |e₀ t| ≤ 1/10^24 ∧ |e₁ t| ≤ 1/10^24 ∧ |e₂ t| ≤ 1/10^24 :=
    G_accuracy hs.1 (ht t h).1 (ht t h).2
  have hmul {r : ℝ} (hr : |r| ≤ 1/10^24) : |r*v| ≤ 2.1/10^24 := by
    rw [abs_mul,abs_of_nonneg hv₀]
    exact (mul_le_mul hr hv₁ hv₀ (by norm_num)).trans (by norm_num)
  have hc : (1:ℝ)/10^24 ≤ 5/10^24 := by norm_num
  have hc' : (2.1:ℝ)/10^24 ≤ 5/10^24 := by norm_num
  refine ⟨⟨⟨fun t h => (he t h).1.trans hc,fun t h => (d₀ t (hp t h)).differentiableAt,?_⟩,
    fun t h => (hn t h).mono fun u hu => (d₀ u hu).differentiableAt,
    fun t h => (d₂ t h).differentiableAt,?_⟩,
    ⟨fun t h => (he t h).2.1.trans hc,fun t h => (d₁ t h).differentiableAt,?_⟩⟩
  · intro t h
    rw [(d₀ t (hp t h)).deriv]
    exact (hmul (he t h).2.1).trans hc'
  · intro t h
    rw [(d₂ t h).deriv,abs_mul,abs_of_nonneg hv₀]
    exact (mul_le_mul (hmul (he t h).2.2) hv₁ hv₀ (by norm_num)).trans (by norm_num)
  intro t h
  rw [(d₁ t h).deriv]
  exact (hmul (he t h).2.2).trans hc'

end
end SphericalCovering.AngularLoss.Exterior.C16

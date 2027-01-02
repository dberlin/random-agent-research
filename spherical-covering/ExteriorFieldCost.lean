module

public import ExteriorC16Coefficients
public import ExteriorC16Propagation
public import ExteriorRootTable

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost
open C16 C14 Diagonal Real Set MeasureTheory Filter ConeTransfer Finset

/-! The correction at the center uses the cancellation in `Center::delta`
(angular/calib/core.h). Instead of dividing a truncated difference by 1/n,
telescope powers of Z in pairs. The one unmatched power uses the geometric
expansion of 1/(1+Z) about Z = 1/2. All moments needed then have order ≤ 29.
The resulting test has no singularity as 1/n tends to zero. -/

variable {s : Strip} {n i j : ℕ} {K T x : ℝ}

abbrev Moments := ℕ → ℕ → ℝ

def pair (x : ℝ) (M : Moments) (i j : ℕ) :=
  2*x*M (i+3) (j+1) + M (i+3) (j+2)

def weight (k l : ℕ) := (-2:ℝ)^l * k.choose l / 3^k

def divided (x : ℝ) (M : Moments) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => -(2/3) * ∑ k ∈ range 27, ∑ l ∈ range (k+1), weight k l * pair x M l j
  | i+2 => divided x M j i - pair x M i j

private def diff (n : ℕ) (x : ℝ) (j i : ℕ) :=
  (n:ℝ) * (moment n x (i+1) j - moment n x 1 j)

private def mono (i j : ℕ) (z : ℝ × ℝ) := z.1^(i-j)*z.2^j

private lemma mono_eq (hj : j ≤ i) (a b : ℝ) : mono i j (a,b*a) = b^j*a^i := by
  simp only [mono,mul_pow,← mul_assoc,mul_right_comm _ (b^j),← pow_add,Nat.sub_add_cancel hj]
  ring

private lemma bracket_mono (hj : j ≤ i) :
    bracket n x (mono i j) = moment n x i j := by
  simp only [bracket,mono_eq hj,moment]

private def step (x : ℝ) (i j : ℕ) (z : ℝ × ℝ) :=
  2*x*mono (i+3) (j+1) z - (-1)*mono (i+3) (j+2) z

private lemma step_eq (hj : j ≤ 1) (a b : ℝ) :
    step x i j (a,b*a) = b^j*a^(i+3)*(2*x*b+b^2) := by
  rw [step,mono_eq (by omega : j+1 ≤ i+3),mono_eq (by omega : j+2 ≤ i+3)]
  ring

private lemma bracket_step (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (hj : j ≤ 1) :
    bracket n x (step x i j) = pair x (moment n x) i j := by
  unfold step pair
  rw [bracket_sub hn hx _ _ (by unfold mono;fun_prop) (by unfold mono;fun_prop),
    bracket_mono (by omega : j+1 ≤ i+3),bracket_mono (by omega : j+2 ≤ i+3)]
  ring

private def changeZ (n i j : ℕ) (z : ℝ × ℝ) :=
  (n:ℝ)*mono (i+1) j z - n*mono 1 j z

private lemma change_eq (hj : j ≤ 1) (a b : ℝ) :
    changeZ n i j (a,b*a) = (n:ℝ)*b^j*a*(a^i-1) := by
  rw [changeZ,mono_eq (by omega : j ≤ i+1),mono_eq hj]
  ring

private lemma bracket_change (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (hj : j ≤ 1) :
    bracket n x (changeZ n i j) = diff n x j i := by
  unfold changeZ diff
  rw [bracket_sub hn hx _ _ (by unfold mono;fun_prop) (by unfold mono;fun_prop),
    bracket_mono (by omega : j ≤ i+1),bracket_mono hj,mul_sub]

private lemma Z_eq (hn : 3 < (n:ℝ)) (hx₀ : 0 ≤ x) {y : ℝ} (hy : 0 < y) :
    angularZ n x y ∈ Icc (0:ℝ) 1 ∧
      (n:ℝ)*(angularZ n x y^2-1) = -(2*x*y+y^2)*angularZ n x y^2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have ha : 1 ≤ 1+(2*x*y+y^2)/(n:ℝ) := le_add_of_nonneg_right (by positivity)
  unfold angularZ
  refine ⟨⟨by positivity,inv_le_one_of_one_le₀ (one_le_sqrt.mpr ha)⟩,?_⟩
  rw [inv_pow,sq_sqrt (by linarith)]
  have hb : 0 < 1+(2*x*y+y^2)/(n:ℝ) := by linarith
  field_simp
  ring

private lemma diff_step (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hj : j ≤ 1) :
    diff n x j (i+2) = diff n x j i - pair x (moment n x) i j := by
  rw [← bracket_change hn hx hj,← bracket_change hn hx hj,← bracket_step hn hx hj,
    ← one_mul (bracket n x (changeZ n i j)),← one_mul (bracket n x (step x i j)),
    ← bracket_sub hn hx _ _ (by unfold changeZ mono;fun_prop) (by unfold step mono;fun_prop)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [one_mul,change_eq hj,step_eq hj]
  congr 1
  linear_combination y^j*angularZ n x y^(i+1)*(Z_eq hn hx₀ (show 0 < y from hy)).2

private def geom (x : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  ∑ k ∈ range 27, (-(2/3):ℝ) * ∑ l ∈ range (k+1), weight k l * step x l j z

private lemma bracket_geom (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) (hj : j ≤ 1) :
    bracket n x (geom x j) = divided x (moment n x) j 1 := by
  unfold geom
  rw [bracket_sum hn hx 26 (fun _ => -(2/3)) _ (by intro;unfold step mono;fun_prop),
    divided,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [bracket_sum hn hx k (weight k) _ (by intro;unfold step mono;fun_prop)]
  simp only [bracket_step hn hx hj]

private lemma geom_eq (hj : j ≤ 1) (a b : ℝ) :
    geom x j (a,b*a) = -(2/3)*(∑ k ∈ range 27, ((1-2*a)/3)^k)*step x 0 j (a,b*a) := by
  rw [geom,mul_sum,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,show 1-2*a = (-2)*a+1 by ring,div_pow,add_pow,sum_div,sum_mul]
  congr 1
  apply sum_congr rfl
  intro l _
  simp only [step_eq hj,weight,mul_pow,one_pow]
  ring

private lemma pointwise (hn : 3 < (n:ℝ)) (hx₀ : 0 ≤ x) (hj : j ≤ 1)
    {y : ℝ} (hy : 0 < y) :
    let z := (angularZ n x y,y*angularZ n x y)
    |changeZ n 1 j z - geom x j z| ≤ (1/3:ℝ)^27 * step x 0 j z := by
  obtain ⟨⟨ha,hb⟩,he⟩ := Z_eq hn hx₀ hy
  let a := angularZ n x y
  let z := (a,y*a)
  have h : changeZ n 1 j z * (1+a) = -step x 0 j z := by
    rw [change_eq hj,step_eq hj]
    change (n:ℝ)*(a^2-1) = -(2*x*y+y^2)*a^2 at he
    linear_combination y^j*a*he
  have hs : 0 ≤ step x 0 j z := by rw [step_eq hj];positivity
  have hp : 1 ≤ 1+a := le_add_of_nonneg_right ha
  have hd : |changeZ n 1 j z| ≤ step x 0 j z := by
    refine (le_mul_of_one_le_right (abs_nonneg _) hp).trans_eq ?_
    rw [← abs_of_nonneg (show 0 ≤ 1+a by linarith),← abs_mul,h,abs_neg,abs_of_nonneg hs]
  let u := (1-2*a)/3
  have hu : |u| ≤ 1/3 := by unfold u a;rw [abs_le];constructor <;> linarith
  have hg : changeZ n 1 j z - geom x j z = u^27 * changeZ n 1 j z := by
    rw [geom_eq hj,← neg_eq_iff_eq_neg.mpr h]
    change _ - -(2/3)*(∑ k ∈ range 27, u^k)*_ = _
    have ht : (2:ℝ)/3*(1+a) = 1-u := by unfold u;ring
    linear_combination -(∑ k ∈ range 27, u^k)*changeZ n 1 j z*ht +
      changeZ n 1 j z*geom_sum_mul u 27
  change |changeZ n 1 j z - geom x j z| ≤ _
  rw [hg,abs_mul,abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu 27) hd (abs_nonneg _) (by positivity)

private lemma odd_error (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hj : j ≤ 1) :
    |diff n x j 1-divided x (moment n x) j 1| ≤ (1/3:ℝ)^27 * pair x (moment n x) 0 j := by
  rw [← bracket_change hn hx hj,← bracket_geom hn hx hj,← bracket_step hn hx hj]
  have hf := Diagonal.integrable hn hx (f := changeZ n 1 j) (by unfold changeZ mono;fun_prop)
  have hg := Diagonal.integrable hn hx (f := geom x j) (by unfold geom step mono;fun_prop)
  have hb := Diagonal.integrable hn hx (f := step x 0 j) (by unfold step mono;fun_prop)
  unfold bracket
  rw [← integral_sub hf hg,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hb.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have hk : 0 ≤ angularKernel n x y := by unfold angularKernel;positivity
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hk,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pointwise hn hx₀ hj hy') hk

private lemma pair_le (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (hj : j ≤ 1) : pair x (moment n x) 0 j ≤ 20 := by
  have hp : 0 < (n:ℝ) := by linarith
  have h₀ : (0:ℝ) ∈ SignedTangent.band n :=
    ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hb : moment n 0 1 0 ≤ 2 := by
    have hm : 2 < (n:ℝ) := by linarith
    have h := SignedTangent.tilted_second hp hm h₀
    have hJ := SignedTangent.J_pos hp hm h₀
    rw [retained,Axis.retained_eq hn h₀,SignedTangent.R,div_le_iff₀ hJ]
    simp [SignedTangent.A,SignedTangent.B] at h
    field_simp at h
    by_contra! ha
    have hs := pow_lt_pow_left₀ ha (by positivity) (by norm_num : (2:ℕ) ≠ 0)
    nlinarith only [h,mul_lt_mul_of_pos_left hs hp,
      mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (SignedTangent.J n n 0))]
  have h₁ : moment n 0 3 1 ≤ 1 := by
    rw [q_one hn 2]
    norm_num
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have h₂ : moment n 0 3 2 ≤ 2 := by
    rw [q_pair hn (show 0 ≤ 1 by norm_num)]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  have h₃ : moment n 0 3 3 ≤ 4 := by
    rw [q_pair hn (show 1 ≤ 1 by norm_num),q_one hn 0]
    push_cast
    have h : 0 < 1+(0-1)/(n:ℝ) := by field_simp;linarith
    have hu : 1/(1+(0-1)/(n:ℝ)) ≤ 2 := by
      rw [div_le_iff₀ h]
      field_simp
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  have hu (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) : moment n x 3 k ≤ 4 := by
    refine (moment_le hn hx hx₀ hk').trans ?_
    interval_cases k <;> linarith
  unfold pair
  exact (add_le_add (mul_le_mul (show 2*x ≤ 4 by linarith) (hu (j+1) (by omega) (by omega))
    (moment_nonneg hn hx _ _) (by norm_num)) (hu (j+2) (by omega) (by omega))).trans (by norm_num)

/-! Finite arithmetic in τ = 1/n and in the two Wallis seeds u,v. -/

def initialZero (τ u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | d+2 => (1+((d:ℝ)-1)*τ)*initialZero τ u v d/(1+d*τ)

def initialAt (τ u v : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => initialZero τ u v d
  | 1 => 1/(1+((d:ℝ)-1)*τ)
  | j+2 => ((j:ℝ)+1)*initialAt τ u v d j/(1+((d:ℝ)+j)*τ)

def coeffAt (τ u v : ℝ) (d j : ℕ) : ℕ → ℝ
  | 0 => initialAt τ u v d j
  | 1 => -(1+((d:ℝ)+j)*τ)*initialAt τ u v (d+1) (j+1)
  | l+2 => (1+((d:ℝ)+l-1)*τ)*(j+(l:ℝ)+1)/(((l:ℝ)+1)*(l+2))*coeffAt τ u v d j l

def approxM (τ u v x : ℝ) (m j : ℕ) :=
  ∑ l ∈ range 180, coeffAt τ u v (m-j) j l * x^l

private abbrev U (n : ℕ) := moment n 0 0 0
private abbrev V (n : ℕ) := moment n 0 1 0
private abbrev approxAt (n : ℕ) (x : ℝ) := approxM (1/n) (U n) (V n) x

private lemma initialZero_eq (hn : 3 < (n:ℝ)) (d : ℕ) :
    initialZero (1/n) (U n) (V n) d = moment n 0 d 0 := by
  induction d using Nat.twoStepInduction with
  | zero | one => rfl
  | more d ih _ =>
    rw [initialZero,ih,q_zero hn d]
    ring

private lemma initialAt_eq (hn : 3 < (n:ℝ)) (d j : ℕ) :
    initialAt (1/n) (U n) (V n) d j = moment n 0 (d+j) j := by
  induction j using Nat.twoStepInduction with
  | zero => exact initialZero_eq hn d
  | one => rw [initialAt,q_one hn d]; ring
  | more j ih _ =>
    rw [initialAt,ih,← Nat.add_assoc,q_pair hn (by omega : j ≤ d+j)]
    push_cast
    ring

private lemma coeffAt_eq (hn : 3 < (n:ℝ)) (d j l : ℕ) :
    coeffAt (1/n) (U n) (V n) d j l = coef n (d+j) j l := by
  induction l using Nat.twoStepInduction with
  | zero => exact initialAt_eq hn d j
  | one =>
    rw [coeffAt,initialAt_eq hn,coef,coef,show d+1+(j+1) = d+j+2 by omega]
    unfold factor
    push_cast
    ring
  | more l ih _ =>
    rw [coeffAt,ih,coef_step hn]
    unfold ratio invDim
    push_cast
    ring

private def Accurate (x : ℝ) (n : ℕ) (M : Moments) :=
  ∀ m j, m ≤ 29 → j ≤ m → |moment n x m j - M m j| ≤ 5/10^24

private lemma accurate (hn : 41 ≤ (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) : Accurate x n (approxAt n x) := by
  have hn' : 3 < (n:ℝ) := by linarith
  intro m j hm hj
  simp only [approxAt,approxM,coeffAt_eq hn',Nat.sub_add_cancel hj]
  exact (truncation hn' hx hx₀ hj 180).trans (tail180 hn hm hj hx₀ (by linarith))

variable {M : Moments}

private lemma pair_error (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (ha : Accurate x n M)
    (hi : i ≤ 26) (hj : j ≤ 1) : |pair x (moment n x) i j - pair x M i j| ≤ 3/10^23 := by
  unfold pair
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*x)]
  exact (add_le_add (mul_le_mul (show 2*x ≤ 4 by linarith)
    (ha (i+3) (j+1) (by omega) (by omega)) (abs_nonneg _) (by norm_num))
    (ha (i+3) (j+2) (by omega) (by omega))).trans (by norm_num)

private lemma weight_sum (k : ℕ) : ∑ l ∈ range (k+1), |weight k l| = 1 := by
  simp only [weight,abs_div,abs_mul,abs_pow,abs_neg,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 3),← sum_div]
  have h := add_pow (2:ℝ) 1 k
  simp only [one_pow,mul_one,show (2:ℝ)+1 = 3 by norm_num] at h
  rw [← h,div_self (by positivity)]

private lemma divided_one_error (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (ha : Accurate x n M)
    (hj : j ≤ 1) :
    |divided x (moment n x) j 1 - divided x M j 1| ≤ 1/10^21 := by
  have h (k : ℕ) (hk : k ∈ range 27) :
      |(∑ l ∈ range (k+1), weight k l * pair x (moment n x) l j) -
       ∑ l ∈ range (k+1), weight k l * pair x M l j| ≤ 3/10^23 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ l ∈ range (k+1), |weight k l| * (3/10^23) := by
        apply sum_le_sum
        intro l hl
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (pair_error hx₀ hx₁ ha
          (by simp only [Finset.mem_range] at hk hl;omega) hj) (abs_nonneg _)
      _ = _ := by rw [← sum_mul,weight_sum,one_mul]
  rw [divided,divided,← mul_sub,abs_mul,← sum_sub_distrib]
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ _ h)) (abs_nonneg _)).trans (by norm_num)

private lemma diff_error (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (ha : Accurate x n M) (hi : i ≤ 24) (hj : j ≤ 1) :
    |diff n x j i - divided x M j i| ≤ 5/10^12 := by
  suffices h : |diff n x j i - divided x M j i| ≤ 4/10^12 + i*(3/10^23:ℝ) by
    linarith [show (i:ℝ) ≤ 24 by exact_mod_cast hi]
  induction i using Nat.twoStepInduction with
  | zero => norm_num [diff,divided]
  | one =>
    have ho := (odd_error hn hx hx₀ hj).trans
      (mul_le_mul_of_nonneg_left (pair_le hn hx hx₀ hx₁ hj) (by positivity))
    exact ((abs_sub_le _ (divided x (moment n x) j 1) _).trans
      (add_le_add ho (divided_one_error hx₀ hx₁ ha hj))).trans (by norm_num)
  | more i ih _ =>
    rw [diff_step hn hx hx₀ hj,divided,sub_sub_sub_comm]
    exact ((abs_sub _ _).trans (add_le_add (ih (by omega))
      (pair_error hx₀ hx₁ ha (by omega) hj))).trans (by push_cast;linarith)

/-! Only the zero binomial index needs a divided moment. Each remaining
term has a factor of τ to cancel algebraically before truncation. -/

def binomial (r τ T : ℝ) (i l : ℕ) :=
  (i.choose (l+1):ℝ)*T^(i-(l+1))*(r*τ)^l*r

def piece (r τ T : ℝ) (M D : Moments) (i b : ℕ) :=
  T^i*D b i + ∑ l ∈ range i, binomial r τ T i l * M (i+1) (l+1+b)

def numerator (s : Strip) (r τ T : ℝ) (M D : Moments) :=
  ∑ i ∈ range (degree s+1), field s r τ (1+i) *
    (T * piece r τ T M D i 0 - (1-τ)*r * piece r τ T M D i 1)

private lemma piece_exact (hn : 0 < (n:ℝ)) {a b : ℕ} (hab : a+b = 1) :
    piece (√K) (1/n) T (moment n x) (diff n x) i b =
      n*mixed n K T x i a b - n*T^i*moment n x 1 b := by
  rw [piece,mixed,add_assoc i a b,hab,sum_range_succ',mul_add,mul_sum]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,pow_zero,mul_one,zero_add]
  have h (l : ℕ) :
      (n:ℝ) * ((i.choose (l+1):ℝ)*T^(i-(l+1))*(√K/n)^(l+1)*moment n x (i+1) (l+1+b)) =
      binomial (√K) (1/n) T i l * moment n x (i+1) (l+1+b) := by
    rw [binomial,mul_one_div,pow_succ]
    field_simp
  simp only [h,diff]
  ring

private lemma balance (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 < x) (he : SignedTangent.H n x = K*SignedTangent.L n x)
    (hz : reference n K x ∈ Icc (0:ℝ) 1) :
    reference n K x * moment n x 1 0 - (1-1/(n:ℝ))*√K*moment n x 1 1 = 0 := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have h := Slope.cost_invariant hs (H := fun _ => 0) continuous_const 1 hx hx₀ he hz
  have ht : diagonalCorrection n K (reference n K x) x (value 0 (fun _ => 1)) = 0 := by
    simpa [value,diagonalCorrection,rayAverage] using h
  have hc := correction_exact (K := K) (T := reference n K x) (k := 0) hn hx (fun _ => 1)
  rw [ht] at hc
  simpa [correction,expansion,mixed] using hc.symm

private lemma numerator_exact (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hb : T*moment n x 1 0 - (1-1/(n:ℝ))*√K*moment n x 1 1 = 0) :
    numerator s (√K) (1/n) T (moment n x) (diff n x) =
      n*(angularM n x * diagonalCorrection n K T x (value (degree s) (C16.H s n K))) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  rw [correction_exact hn hx,numerator,correction,expansion,expansion,mul_sum,mul_sum,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [piece_exact hp (show 1+0 = 1 by rfl),piece_exact hp (show 0+1 = 1 by rfl),C16.H]
  linear_combination -field s (√K) (1/n) (1+i)*n*T^i*hb

private lemma r_le (hs : s.Covers n K) : √K ≤ 3 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩

private lemma binomial_le (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hi : i ≤ 24) (l : ℕ) : |binomial (√K) (1/n) T i l| ≤ 2^24*3 := by
  have ht := hT.1
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hr := r_le hs
  have hl : √K*(1/(n:ℝ)) ≤ 1 := by
    rw [mul_one_div,div_le_iff₀ hn]
    linarith [hs.1]
  have hc : (i.choose (l+1):ℝ) ≤ 2^24 := by
    exact_mod_cast (Nat.choose_le_two_pow i (l+1)).trans (Nat.pow_le_pow_right (by decide) hi)
  unfold binomial
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul ?_ hr (by positivity) (by positivity)
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hl)).trans
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht hT.2)).trans hc)

private lemma piece_error (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (ha : Accurate x n M) (hT : T ∈ Icc (0:ℝ) 1)
    (hi : i ≤ 24) (hj : j ≤ 1) :
    |piece (√K) (1/n) T (moment n x) (diff n x) i j -
      piece (√K) (1/n) T M (divided x M) i j| ≤ 6/10^12 := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have ht := hT.1
  have he (l : ℕ) (hl : l ∈ range i) :
      |binomial (√K) (1/n) T i l * moment n x (i+1) (l+1+j) -
        binomial (√K) (1/n) T i l * M (i+1) (l+1+j)| ≤ 2^24*3*(5/10^24) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (binomial_le hs hT hi l)
      (ha _ _ (by omega) (by rw [Finset.mem_range] at hl;omega)) (abs_nonneg _) (by positivity)
  rw [piece,piece,add_sub_add_comm,← mul_sub,← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ T^i)]
  refine (add_le_add (mul_le_mul (pow_le_one₀ ht hT.2)
    (diff_error hn hx hx₀ hx₁ ha hi hj) (abs_nonneg _) (by norm_num))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ he))).trans ?_
  rw [card_range,nsmul_eq_mul]
  linarith only [show (i:ℝ) ≤ 24 by exact_mod_cast hi]

private lemma numerator_error (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) (ha : Accurate x n M) (hT : T ∈ Icc (0:ℝ) 1) :
    |numerator s (√K) (1/n) T (moment n x) (diff n x) -
      numerator s (√K) (1/n) T M (divided x M)| ≤ 7/10^10 := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hu : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hn).mpr (by linarith [hs.1])
  have hr := r_le hs
  have hb : |(1-1/(n:ℝ))*√K| ≤ 3 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sqrt_nonneg _))]
    exact (mul_le_of_le_one_left (sqrt_nonneg _) (sub_le_self _ (by positivity))).trans hr
  rw [numerator,numerator,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (degree s+1), |C16.H s n K i| * (24/10^12) := by
      apply sum_le_sum
      intro i hi
      have him : i ≤ 24 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (degree_le s)
      rw [← mul_sub,abs_mul,sub_sub_sub_comm,← mul_sub,← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hT.1]
      exact (add_le_add (mul_le_mul hT.2 (piece_error hs hx hx₀ hx₁ ha hT him (by norm_num))
        (abs_nonneg _) (by norm_num)) (mul_le_mul hb
        (piece_error hs hx hx₀ hx₁ ha hT him (by norm_num)) (abs_nonneg _) (by norm_num))).trans
        (by norm_num)
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right ((H_bound hs).trans (mass_le s))
        (by positivity)).trans (by norm_num)

/-! The two cell coordinates are τ and x. Recover r and T from the
retained moment ν. In particular there is no division by K−1 at the
left edge of the first strip. -/

def scaleSq (τ x ν : ℝ) := 1/(1-(1-τ)*x*ν)

def center (τ x ν : ℝ) := 1/(√(scaleSq τ x ν)*ν)

def seedValue (w τ : ℝ) (p : List ℤ) :=
  w * (1+τ*AxisPolynomial.P.row τ p/(den:ℝ))

/-- Arithmetic constraints for a cell of the two-dimensional root grid.
The only auxiliary variables are the common Wallis normalization, its
two seed values, and the retained moment. -/
structure Cell (s : Strip) (τ x w u v ν : ℝ) : Prop where
  inv_dim : τ ∈ Icc (0:ℝ) (1/41)
  abscissa : x ∈ Ico (((Roots.Table.row s).l:ℝ)/1000) (((Roots.Table.row s).r:ℝ)/1000)
  wallis : w ∈ Icc (125331413731550025119/10^20:ℝ) (125331413731550025122/10^20)
  seed₀ : |u-seedValue w τ coeff₀| ≤ 1/10^24
  seed₁ : |v-seedValue w τ coeff₁| ≤ 1/10^24
  retained : |ν-approxM τ u v x 1 0| ≤ 5/10^24
  strip : scaleSq τ x ν ∈ Icc s.b.lo s.b.hi
  reference : center τ x ν ∈ Icc (Slope.row s).left (Slope.row s).right

/-- The remaining scalar inequality, using only finite arithmetic, square
root and the supplied dyadic C16 coefficients. The reserve is in the
unnormalized numerator, not the quotient. -/
def Test (s : Strip) (τ x : ℝ) : Prop :=
  ∀ w u v ν, Cell s τ x w u v ν →
    let M := approxM τ u v x
    let r := √(scaleSq τ x ν)
    let T := center τ x ν
    (-numerator s r τ T M (divided x M)) + 1/10^9 ≤ (s.b.delta-0.001)*M 0 0

private lemma recover (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n) (hx₀ : 0 < x)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) :
    scaleSq (1/n) x (angularN n x) = K ∧
    center (1/n) x (angularN n x) = reference n K x := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hk : 0 < K := by linarith [hs.2.1]
  have hh : 0 < K-1 := by linarith [hs.2.1]
  have ha := (tangent_center_formulas hn hk hx hx₀ he 0).1
  have hr : scaleSq (1/n) x (angularN n x) = K := by
    have hu : 1-(1-1/(n:ℝ))*x*angularN n x = 1/K := by
      rw [eq_div_iff hk.ne']
      linarith only [ha]
    rw [scaleSq,hu,one_div_one_div]
  refine ⟨hr,?_⟩
  have hb : 0 < angularN n x := by
    rw [Axis.retained_eq hn hx,SignedTangent.R]
    exact div_pos (SignedTangent.q_pos hp (by linarith) hx)
      (SignedTangent.J_pos hp (by linarith) hx)
  rw [center,hr,reference,regularA]
  have ht : 0 < (n:ℝ)-1 := by linarith
  field_simp
  rw [sq_sqrt hk.le]
  field_simp at ha
  linarith only [ha]

private lemma abscissa_le (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) : x ≤ 2 := by
  exact (Roots.bracket hs hx he).2.le.trans (by cases s <;> norm_num [Roots.Table.row])

private lemma cell (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n) (hx₀ : 0 < x)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) :
    Cell s (1/n) x (√(π/2)) (U n) (V n) (angularN n x) := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  obtain ⟨hr,hT⟩ := recover hs hx hx₀ he
  refine ⟨⟨by positivity,one_div_le_one_div_of_le (by norm_num) hs.1⟩,Roots.bracket hs hx he,
    ⟨Real.le_sqrt_of_sq_le (by linarith only [pi_gt_d20]),
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_d20]⟩⟩,
    error₀ hs.1,error₁ hs.1,?_,hr.symm ▸ hs.2.2,?_⟩
  · rw [← retained]
    exact accurate hs.1 hx hx₀.le (abscissa_le hs hx he) _ _ (by norm_num) (by norm_num)
  rw [hT]
  exact (Roots.result hs hx hx₀ he).reference_mem

/-- Cost for the actual Chebyshev field. There is no truncation error
multiplied by n, even in unbounded dimension. -/
theorem cost (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n) (hx₀ : 0 < x)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) (hc : Test s (1/n) x) :
    -(n:ℝ)*diagonalCorrection n K (reference n K x) x (value (degree s) (C16.H s n K)) ≤
      s.b.delta-0.001 := by
  have hz : reference n K x ∈ Icc (0:ℝ) 1 :=
    Ioo_subset_Icc_self ((Roots.result hs hx hx₀ he).ref
      (ε := 1000*Slope.nano) (by norm_num [Slope.nano]) (by norm_num [Slope.nano])).mem
  have hu := abscissa_le hs hx he
  have ha := accurate hs.1 hx hx₀.le hu
  have h := hc _ _ _ _ (cell hs hx hx₀ he)
  obtain ⟨hr,hT⟩ := recover hs hx hx₀ he
  change -numerator s (√(scaleSq (1/n) x (angularN n x))) (1/n)
    (center (1/n) x (angularN n x)) (approxAt n x) (divided x (approxAt n x)) +
    1/10^9 ≤ (s.b.delta-0.001)*approxAt n x 0 0 at h
  rw [hr,hT] at h
  have herr := numerator_error hs hx hx₀.le hu ha hz
  rw [numerator_exact hs hx (balance hs hx hx₀ he hz)] at herr
  have hδ : |s.b.delta-0.001| ≤ 1 := by cases s <;> norm_num [Strip.b]
  have hm := mul_le_mul hδ (ha 0 0 (by norm_num) (by norm_num)) (abs_nonneg _) (by norm_num)
  rw [base,← abs_mul] at hm
  apply le_of_mul_le_mul_left _ (mass_pos_ray (by linarith [hs.1]) hx)
  linarith only [h,(abs_le.mp herr).1,(abs_le.mp hm).1]

/-- The normalization belongs to the price (not the correction). -/
theorem price (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n) (hx₀ : 0 < x)
    (he : SignedTangent.H n x = K*SignedTangent.L n x) (hc : Test s (1/n) x)
    {ε : ℝ} {g j : ℝ → ℝ} (hl : 999*Slope.nano ≤ ε) (hu : ε ≤ 1001*Slope.nano)
    (hr : Slope.Residuals s n K ε
      (Kernel.F n K (C16.normalize n (C16.L s n K)) (value (degree s) (C16.H s n K))) g j) :
    0.995 ≤ tangentValue n (C16.normalize n (C16.L s n K)) x :=
  (Roots.result hs hx hx₀ he).price hs hl hu (cost hs hx hx₀ he hc) hr

end SphericalCovering.AngularLoss.Exterior.FieldCost

module

public import SignedRegularCone
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedProductMoments
open MeasureTheory Set Real Filter Topology Finset SignedRegularCone AngularLoss

/-! One-coordinate moments for the self-consistent product law. The
continued fraction uses ratios of moments of τX, not raw bell moments. -/

structure Law (p : ℕ) (K m : ℝ) : Prop extends SignedRegularCone.Range p K where
  pos : 0 < m
  mean : firstMoment p K m = m*zeroMoment p K m

lemma exists_law {p : ℕ} {K : ℝ} (h : SignedRegularCone.Range p K) : ∃ m, Law p K m := by
  obtain ⟨m,⟨hm,he⟩,_⟩ := mean_exists h
  exact ⟨m,h,hm,he⟩

def w (p : ℕ) (K : ℝ) := (K-1)/regularD (p+1:ℕ) K
def τ (K m : ℝ) := (K-1)*m^2
def X (m x : ℝ) := x/m
def E (p : ℕ) (K m : ℝ) (f : ℝ → ℝ) :=
  (∫ x in Ioi (0:ℝ), f x * bell p K m x)/zeroMoment p K m
def M (p : ℕ) (K m : ℝ) (j : ℕ) := E p K m (fun x => X m x ^ j)
def S (p : ℕ) (K m : ℝ) := M p K m 2
def z (p : ℕ) (K m : ℝ) := (w p K + S p K m)/(w p K)^2
def R (p : ℕ) (K m : ℝ) (j : ℕ) := τ K m * M p K m j / M p K m (j-1)
def U (m x : ℝ) := X m x - 1
def Y (s m x : ℝ) := (U m x)^2 - 2*(s-1)*U m x - (s-1)
def field (p : ℕ) (K m : ℝ) (j h : ℕ) :=
  E p K m (fun x => (Y (S p K m) m x)^j * (U m x)^h)

def Has (p : ℕ) (K m : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x => f x * bell p K m x) (Ioi 0)

variable {p : ℕ} {K m : ℝ} {f g : ℝ → ℝ} {j : ℕ}
local notation "D" => regularD (p+1:ℕ) K
local notation "B" => bell p K m
local notation "μ" => E p K m
local notation "M₀" => M p K m
local notation "R₀" => R p K m
local notation "S₀" => S p K m
local notation "τ₀" => τ K m
local notation "w₀" => w p K
local notation "z₀" => z p K m

namespace Has
lemma add (hf : Has p K m f) (hg : Has p K m g) : Has p K m (fun x => f x+g x) := by
  unfold Has
  simp_rw [add_mul]
  exact Integrable.add hf hg
lemma sub (hf : Has p K m f) (hg : Has p K m g) : Has p K m (fun x => f x-g x) := by
  unfold Has
  simp_rw [sub_mul]
  exact Integrable.sub hf hg
lemma scale (c : ℝ) (hf : Has p K m f) : Has p K m (fun x => c*f x) := by
  unfold Has
  simp_rw [mul_assoc]
  exact Integrable.const_mul hf _
lemma sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Has p K m (F i)) :
    Has p K m (fun x => ∑ i ∈ s, F i x) := by
  unfold Has
  simp_rw [sum_mul]
  exact integrable_finsetSum _ (fun i hi => h i hi)
end Has

lemma E_add (hf : Has p K m f) (hg : Has p K m g) : μ (fun x => f x + g x) = μ f + μ g := by
  unfold E
  simp_rw [add_mul]
  rw [integral_add hf hg,add_div]
lemma E_sub (hf : Has p K m f) (hg : Has p K m g) : μ (fun x => f x - g x) = μ f - μ g := by
  unfold E
  simp_rw [sub_mul]
  rw [integral_sub hf hg,sub_div]
lemma E_scale (c : ℝ) (f : ℝ → ℝ) : μ (fun x => c*f x) = c * μ f := by
  unfold E
  simp_rw [mul_assoc]
  rw [integral_const_mul,mul_div_assoc]
lemma E_sum {ι : Type*} {s : Finset ι} {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Has p K m (F i)) :
    μ (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, μ (F i) := by
  unfold E
  simp_rw [sum_mul]
  rw [integral_finsetSum s (fun i hi => h i hi),Finset.sum_div]

namespace Law
variable (a : Law p K m)
include a

lemma mass : 0 < zeroMoment p K m := bell_mass_pos a.toRange a.pos
lemma kp : 0 < K-1 := sub_pos.mpr a.lower
lemma tau_pos : 0 < τ₀ := mul_pos a.kp (sq_pos_of_pos a.pos)
lemma w_pos : 0 < w₀ := div_pos a.kp a.hd

lemma raw_has (j : ℕ) : Has p K m (fun x => x^j) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (half_pos a.hd)
    (show (-1:ℝ) < (j:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) j])
  simp only [Real.rpow_natCast] at hi
  refine hi.integrableOn.mono' (show Continuous (fun x => x^j*B x) by unfold bell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem («μ» := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [bell,Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_pos (mul_pos a.kp a.pos) hx']

lemma M_has (j : ℕ) : Has p K m (fun x => X m x ^ j) := by
  simpa only [X,div_pow,div_eq_inv_mul,mul_pow,inv_pow] using (a.raw_has j).scale (m^j)⁻¹

lemma E_const (c : ℝ) : μ (fun _ => c) = c := by
  rw [E,integral_const_mul]
  exact mul_div_cancel_right₀ _ a.mass.ne'

lemma M_zero : M₀ 0 = 1 := by simp only [M,pow_zero,a.E_const]
lemma M_one : M₀ 1 = 1 := by
  have hm := a.pos
  have hd := a.mass
  rw [M,show (fun x => X m x ^ 1) = (fun x => m⁻¹*x) by
    funext x; rw [pow_one,X,div_eq_inv_mul],E_scale]
  change m⁻¹*(firstMoment p K m / zeroMoment p K m) = 1
  rw [a.mean,mul_div_cancel_right₀ _ hd.ne',inv_mul_cancel₀ hm.ne']

lemma M_pos (j : ℕ) : 0 < M₀ j := by
  refine div_pos ?_ a.mass
  have hr (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) : 0 < X m x ^ j*B x :=
    mul_pos (pow_pos (div_pos hx a.pos) _) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (a.M_has j)).mpr ?_
  · filter_upwards [ae_restrict_mem («μ» := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
    exact (hr x hx).le
  refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from
    ⟨1,zero_lt_one⟩)) (measure_mono ?_)
  exact fun x hx => ⟨(hr x hx).ne',hx⟩

private lemma decay (j : ℕ) : Tendsto (fun x => x^j*B x) atTop (𝓝 0) := by
  have h := mul_pos a.kp a.pos
  have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    (tendsto_id.const_mul_atTop h)).div_const (((K-1)*m)^j)
  rw [zero_div] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    unfold bell
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,id_eq]
  rw [mul_pow,mul_assoc,mul_div_cancel_left₀ _ (pow_pos h j).ne',bell]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [mul_pos a.hd (sq_pos_of_pos hx)]))
    (pow_pos hx _).le

private lemma raw_recurrence (j : ℕ) :
    ((j:ℝ)+1)*(∫ x in Ioi (0:ℝ), x^j*B x) =
      (K-1)*m*(∫ x in Ioi (0:ℝ), x^(j+1)*B x) + D*(∫ x in Ioi (0:ℝ), x^(j+2)*B x) := by
  let G := fun x => ((j:ℝ)+1)*(x^j*B x) - ((K-1)*m*(x^(j+1)*B x)+D*(x^(j+2)*B x))
  have hd (x : ℝ) : HasDerivAt (fun x => x^(j+1)*B x) (G x) x := by
    have hx := hasDerivAt_id' x
    refine ((hx.pow (j+1)).fun_mul (((((hx.pow 2).const_mul D).neg.div_const 2).fun_sub
      (hx.const_mul ((K-1)*m))).exp)).congr_deriv ?_
    simp only [G,bell,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
      show (2:ℕ)-1 = 1 from rfl,pow_succ,Pi.pow_apply,Pi.neg_apply]
    ring
  have hi : IntegrableOn G (Ioi 0) := Integrable.sub (Integrable.const_mul (a.raw_has j) _)
    (Integrable.fun_add (Integrable.const_mul (a.raw_has (j+1)) _) (Integrable.const_mul (a.raw_has (j+2)) _))
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun x _ => hd x) hi (a.decay (j+1))
  unfold G at he
  rw [integral_sub (Integrable.const_mul (a.raw_has j) _)
    (Integrable.fun_add (Integrable.const_mul (a.raw_has (j+1)) _) (Integrable.const_mul (a.raw_has (j+2)) _)),
    integral_add (Integrable.const_mul (a.raw_has (j+1)) _) (Integrable.const_mul (a.raw_has (j+2)) _),
    integral_const_mul,integral_const_mul,integral_const_mul,zero_pow (by omega : j+1 ≠ 0),
    zero_mul,sub_zero,sub_eq_zero] at he
  exact he

lemma recurrence (j : ℕ) :
    ((j:ℝ)+1)*M₀ j = τ₀*M₀ (j+1) + D*m^2*M₀ (j+2) := by
  have hm := a.pos
  have hb := a.mass
  have hr := a.raw_recurrence j
  have he (l : ℕ) : M₀ l = (∫ x in Ioi (0:ℝ), x^l*B x)/(m^l*zeroMoment p K m) := by
    unfold M E X
    simp_rw [div_pow,div_mul_eq_mul_div]
    rw [integral_div]
    ring
  rw [he,he,he,τ,pow_succ m (j+1),pow_succ m j]
  field_simp
  linarith only [hr]

lemma convex (j : ℕ) : M₀ (j+1)^2 ≤ M₀ j * M₀ (j+2) := by
  let c := M₀ (j+1)/M₀ j
  have h₀ : 0 ≤ μ (fun x => X m x^(j+2)-2*c*X m x^(j+1)+c^2*X m x^j) := by
    refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx => ?_) a.mass.le
    dsimp only
    rw [show X m x^(j+2)-2*c*X m x^(j+1)+c^2*X m x^j = X m x^j*(X m x-c)^2 by ring]
    exact mul_nonneg (mul_nonneg (pow_nonneg (div_pos hx a.pos).le _) (sq_nonneg _)) (exp_pos _).le
  rw [E_add ((a.M_has _).sub ((a.M_has _).scale _)) ((a.M_has _).scale _),
    E_sub (a.M_has _) ((a.M_has _).scale _),E_scale,E_scale] at h₀
  change 0 ≤ M₀ (j+2)-2*c*M₀ (j+1)+c^2*M₀ j at h₀
  have h := a.M_pos j
  unfold c at h₀
  field_simp at h₀
  linarith only [h₀]

lemma S_bounds : S₀ ∈ Icc (1:ℝ) 2 := by
  have hs := a.convex 0
  rw [a.M_one,a.M_zero,one_pow,one_mul] at hs
  have he := a.recurrence 0
  have hu := a.recurrence 1
  have hc := a.convex 1
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,one_add_one_eq_two,a.M_one,a.M_zero,
    one_mul,mul_one] at he hu hc
  have hh := mul_le_mul_of_nonneg_left hc (mul_pos a.hd (sq_pos_of_pos a.pos)).le
  exact ⟨hs,by unfold S; linarith only [hh,hu,congrArg (fun t => t*M₀ 2) he]⟩

lemma tau_eq : τ₀ = w₀/(w₀+S₀) := by
  have he := a.recurrence 0
  simp only [Nat.cast_zero,zero_add,a.M_zero,a.M_one,mul_one] at he
  have hm := a.pos
  have hk := a.kp
  have hd := a.hd
  have hs : 0 < S₀ := a.M_pos 2
  rw [eq_div_iff (add_pos a.w_pos hs).ne']
  unfold w S τ
  field_simp
  unfold τ at he
  linarith only [he]

lemma z_pos : 0 < z₀ := div_pos (add_pos a.w_pos (a.M_pos _)) (sq_pos_of_pos a.w_pos)
lemma z_tau : z₀*τ₀^2 = D*m^2 := by
  have hs : 0 < S₀ := a.M_pos 2
  have hw := a.w_pos
  have he := a.tau_eq
  have hh : z₀*τ₀ = 1/w₀ := by rw [he,z]; field_simp
  rw [pow_two,← mul_assoc,hh,w,τ]
  have := a.kp
  have := a.hd
  field_simp

lemma R_pos (_hj : 0 < j) : 0 < R₀ j := div_pos (mul_pos a.tau_pos (a.M_pos j)) (a.M_pos _)
lemma R_one : R₀ 1 = τ₀ := by rw [R,a.M_one,a.M_zero,mul_one,div_one]

lemma R_step (hj : 0 < j) : R₀ j = j/(1+z₀*R₀ (j+1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hu := a.R_pos (show 0 < l+1+1 by omega)
  have hz := a.z_pos
  have hl := a.M_pos l
  have hl' := a.M_pos (l+1)
  have he := a.recurrence l
  rw [← a.z_tau] at he
  rw [eq_div_iff (by positivity),R,R,Nat.add_sub_cancel,Nat.succ_sub_one,Nat.cast_succ]
  field_simp
  linarith only [he]

lemma R_le (hj : 0 < j) : R₀ j ≤ (j:ℝ) := by
  rw [a.R_step hj]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (mul_pos a.z_pos (a.R_pos (by omega))).le)

lemma M_step (_hj : 0 < j) : M₀ j = M₀ (j-1)*(R₀ j/R₀ 1) := by
  rw [a.R_one,R]
  have := a.tau_pos
  have := a.M_pos (j-1)
  field_simp

lemma S_eq : S₀ = R₀ 2 / R₀ 1 := by
  rw [S,a.M_step (show 0 < 2 by decide),a.M_one,one_mul]

lemma M_ratio_le (j : ℕ) : M₀ (j+1) ≤ ((j:ℝ)+1)*M₀ j := by
  have hd := mul_pos a.hd (sq_pos_of_pos a.pos)
  have h₀ := a.recurrence 0
  simp only [Nat.cast_zero,zero_add,a.M_zero,a.M_one,mul_one] at h₀
  have hh : S₀*M₀ (j+1) ≤ M₀ (j+2) := by
    induction j with
    | zero => rw [a.M_one,mul_one]; exact le_rfl
    | succ j ih =>
      apply le_of_mul_le_mul_right _ (a.M_pos (j+1))
      have hc := mul_le_mul_of_nonneg_left ih (a.M_pos (j+2)).le
      change S₀*M₀ (j+2)*M₀ (j+1) ≤ M₀ (j+1+2)*M₀ (j+1)
      linarith only [hc,a.convex (j+1)]
  unfold S at hh
  have hq := mul_le_mul_of_nonneg_left hh hd.le
  linarith only [a.recurrence j,hq,congrArg (fun t => t*M₀ (j+1)) h₀]

lemma U_has (h : ℕ) : Has p K m (fun x => U m x^h) := by
  induction h with
  | zero => simpa only [pow_zero] using a.M_has 0
  | succ h _ =>
    let c := fun i => (-1:ℝ)^(h+1-i)*((h+1).choose i:ℝ)
    have he : (fun x => U m x^(h+1)) =
        fun x => ∑ i ∈ Finset.range (h+1+1), c i*X m x^i := by
      funext x
      rw [U,sub_eq_add_neg,add_pow]
      refine sum_congr rfl fun i _ => ?_
      unfold c
      ring
    rw [he]
    exact Has.sum (F := fun i x => c i*X m x^i) fun i _ => (a.M_has i).scale _

lemma U_eq (h : ℕ) : field p K m 0 h =
    ∑ i ∈ Finset.range (h+1), (-1:ℝ)^(h-i)*(h.choose i:ℝ)*M₀ i := by
  let c := fun i => (-1:ℝ)^(h-i)*(h.choose i:ℝ)
  have he : (fun x => U m x^h) =
      fun x => ∑ i ∈ Finset.range (h+1), c i*X m x^i := by
    funext x
    rw [U,sub_eq_add_neg,add_pow]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    ring
  simp only [field,pow_zero,one_mul]
  rw [he,E_sum (F := fun i x => c i*X m x^i) (fun i _ => (a.M_has i).scale _)]
  exact sum_congr rfl fun _ _ => E_scale _ _

omit a in
private lemma expand (s m : ℝ) (j h : ℕ) :
    (fun x => Y s m x^(j+1) * U m x^h) =
      (fun x => Y s m x^j * U m x^(h+2)
        - 2*(s-1)*(Y s m x^j * U m x^(h+1)) - (s-1)*(Y s m x^j * U m x^h)) := by
  funext x
  rw [pow_succ (Y s m x) j]
  unfold Y
  ring

lemma field_has (j h : ℕ) : Has p K m (fun x => Y S₀ m x^j * U m x^h) := by
  induction j generalizing h with
  | zero => simpa only [pow_zero,one_mul] using a.U_has h
  | succ j ih =>
    rw [expand]
    exact ((ih _).sub ((ih _).scale _)).sub ((ih _).scale _)

lemma field_step (j h : ℕ) :
    field p K m (j+1) h = field p K m j (h+2) - 2*(S₀-1)*field p K m j (h+1) -
      (S₀-1)*field p K m j h := by
  unfold field
  rw [expand,E_sub (((a.field_has _ _).sub ((a.field_has _ _).scale _)))
    ((a.field_has _ _).scale _),E_sub (a.field_has _ _) ((a.field_has _ _).scale _),E_scale,E_scale]

lemma field_zero : field p K m 0 0 = 1 := by simp [field,a.E_const]
lemma field_one : field p K m 0 1 = 0 := by
  rw [a.U_eq]
  norm_num [sum_range_succ,a.M_one,a.M_zero]
lemma field_two : field p K m 0 2 = S₀-1 := by
  rw [a.U_eq]
  norm_num [sum_range_succ,a.M_one,a.M_zero,S]
  ring
lemma Y_center : field p K m 1 0 = 0 := by
  rw [a.field_step 0,a.field_zero,a.field_one,a.field_two]
  ring

lemma variance : field p K m 2 0 =
    S₀^2*(S₀*(4+(R₀ 3/R₀ 2)*(R₀ 4/R₀ 2-4))-1) := by
  have h₂ : 0 < M₀ 2 := a.M_pos 2
  have h₃ := a.M_pos 3
  have ht := a.tau_pos
  have he : field p K m 2 0 =
      M₀ 4 - 4*S₀*M₀ 3 + 4*S₀^3 - S₀^2 := by
    rw [a.field_step 1,a.field_step 0,a.field_step 0,a.Y_center]
    norm_num [a.U_eq,sum_range_succ,a.M_zero,a.M_one,S,show Nat.choose 4 2 = 6 by decide]
    ring
  rw [he]
  simp only [S,R,Nat.reduceSub,a.M_one]
  field_simp
  ring

end Law

/-! Real formulae evaluated by the product and raised grids. -/
def diff (s u : ℝ) (f : ℕ → ℕ → ℝ) :=
  let v := u-1
  let A₄ := s*f 0 4+3*(1-s)*v^2
  let A₅ := s^2*f 0 5+10*s*(1-s)*v*f 0 3
  let A₆ := s^3*f 0 6+s^2*(1-s)*(15*v*f 0 4+10*(f 0 3)^2)+15*s*(1-s)*(1-2*s)*v^3
  let C₃ := s*f 1 3+3*(1-s)*v*f 1 1
  let C₄ := s^2*f 1 4+s*(1-s)*(4*f 1 1*f 0 3+6*f 1 2*v)
  let D₂ := s*f 2 2+(1-s)*(f 2 0*v+2*(f 1 1)^2)
  (-2)*u*f 1 2+u^2*A₄-4*(f 2 1-2*u*C₃+u^2*A₅)+4*(D₂-2*u*C₄+u^2*A₆)

def fields (f : ℕ → ℕ → ℝ) (j h : ℕ) :=
  if 1 < j+h then f j h / ((j.factorial:ℝ)*h.factorial) else 0

def powers (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, j, h => if j = 0 ∧ h = 0 then 1 else 0
  | r+1, j, h => ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (h+1),
      powers f r a b * fields f (j-a) (h-b)

def factor (s : ℝ) (r : ℕ) :=
  (∏ j ∈ Finset.range r, (1-(j:ℝ)*s))/(r.factorial:ℝ)

def part (s : ℝ) (f : ℕ → ℕ → ℝ) (j h : ℕ) :=
  (j.factorial:ℝ)*h.factorial*
    ∑ r ∈ Finset.Icc 1 ((j+h)/2), factor s r * powers f r j h * s^(j+h-2-r)

def raised (s u : ℝ) (f : ℕ → ℕ → ℝ) (l : ℕ) :=
  ∑ j ∈ Finset.range (l+1), (l.choose j:ℝ)*(-u)^(l-j)*
    (part s f j (2*(l-j))-4*part s f j (2*(l-j)+1)+4*part s f j (2*(l-j)+2))

end SphericalCovering.SignedProductMoments

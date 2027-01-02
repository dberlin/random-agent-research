module

public import ExteriorAxisTable
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! The polynomial numerators of (C16), before division by the ray mass.
All integral identities hold on the open spherical band, so differentiating
at a diagonal endpoint never requires differentiating a clipped function. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Diagonal
open Real SignedTangent ConeTransfer Finset MeasureTheory Set Filter Topology

variable {n k : ℕ} {x K T c : ℝ}

def moment (n : ℕ) (x : ℝ) (m j : ℕ) :=
  ∫ y in Ioi (0:ℝ), y^j * angularZ n x y ^ m * angularKernel n x y

lemma base (n : ℕ) (x : ℝ) : moment n x 0 0 = angularM n x := by
  simp [moment,angularM]

lemma retained (n : ℕ) (x : ℝ) : moment n x 1 0 = angularN n x := by
  simp [moment,angularN]

def value (k : ℕ) (h : ℕ → ℝ) (t : ℝ) := ∑ i ∈ range (k+1), h i * t^i

lemma value_continuous (k : ℕ) (h : ℕ → ℝ) : Continuous (value k h) := by
  unfold value
  fun_prop

def bracket (n : ℕ) (x : ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫ y in Ioi (0:ℝ), f (angularZ n x y,y*angularZ n x y)*angularKernel n x y

/-- The compact bounds are allowed to depend on the abscissa, and in
particular work to the left of zero as required by the derivatives in (C16). -/
lemma integrable (hn : 3 < (n:ℝ)) (hx : x ∈ band n) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y => f (angularZ n x y,y*angularZ n x y)*angularKernel n x y) (Ioi 0) := by
  by_cases hz : 0 ≤ x
  · exact integrable_ray hn hz hx hf
  have hp : 0 < (n:ℝ) := by linarith
  have hr := rad_pos hp hx
  have hi : IntegrableOn (angularKernel n x) (Ioi 0) := by
    by_contra h
    exact (mass_pos_ray hn hx).ne' (integral_undef h)
  let b := (√(rad n x / n))⁻¹
  let d := √n-x*b
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 b ×ˢ Icc 0 d)).bddAbove_image hf.abs.continuousOn
  have hm : Measurable (fun y => f (angularZ n x y,y*angularZ n x y)) := by
    unfold angularZ
    fun_prop
  refine (hi.norm.const_mul M).mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  have hy' : 0 < y := hy
  let v := 1+(2*x*y+y^2)/(n:ℝ)
  have hv : rad n x/n ≤ v := by
    unfold v rad
    field_simp
    linarith only [sq_nonneg (x+y)]
  have hv₀ := sqrt_pos.mpr ((div_pos hr hp).trans_le hv)
  have hz₀ : 0 ≤ angularZ n x y := inv_nonneg.mpr (sqrt_nonneg _)
  have hz₁ : angularZ n x y ≤ b := by
    exact inv_anti₀ (sqrt_pos.mpr (div_pos hr hp)) (sqrt_le_sqrt hv)
  have h : (x+y)*angularZ n x y ≤ √n := by
    change (x+y)*(√v)⁻¹ ≤ _
    rw [← div_eq_mul_inv,div_le_iff₀ hv₀]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le,sq_sqrt ((div_pos hr hp).le.trans hv)]
    unfold v
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    unfold rad at hr
    linarith only [hr]
  have hy₁ : y*angularZ n x y ≤ d := by
    unfold d
    linarith only [h,mul_le_mul_of_nonpos_left hz₁ (le_of_not_ge hz)]
  rw [norm_mul,Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_right
    (hM ⟨_,⟨⟨hz₀,hz₁⟩,mul_nonneg hy'.le hz₀,hy₁⟩,rfl⟩) (norm_nonneg _)

private def density (n m j : ℕ) (u y : ℝ) :=
  y^j * (1+(2*u*y+y^2)/(n:ℝ)) ^ (-((n:ℝ)+m)/2)

private lemma positive (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (y : ℝ) :
    0 < 1+(2*x*y+y^2)/(n:ℝ) := by
  have h := rad_pos hn hx
  unfold rad at h
  field_simp
  linarith only [h,sq_nonneg (x+y)]

private lemma density_eq (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (m j : ℕ) (y : ℝ) :
    density n m j x y = y^j*angularZ n x y^m*angularKernel n x y := by
  have hv := positive hn hx y
  unfold density angularZ angularKernel
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hv.le,← Real.rpow_mul_natCast hv.le,
    mul_assoc (y^j),← Real.rpow_add hv]
  congr 2
  ring

private lemma density_int (hn : 3 < (n:ℝ)) (hx : x ∈ band n) {m j : ℕ} (hj : j ≤ m) :
    IntegrableOn (density n m j x) (Ioi 0) := by
  have hh := integrable hn hx (f := fun z => z.2^j*z.1^(m-j)) (by fun_prop)
  refine hh.congr_fun (fun y _ => ?_) measurableSet_Ioi
  dsimp only
  rw [density_eq (by linarith) hx,mul_pow,mul_assoc (y^j),← pow_add,Nat.add_sub_of_le hj]

private lemma density_deriv (hn : 0 < (n:ℝ)) (hx : x ∈ band n) (m j : ℕ) (y : ℝ) :
    HasDerivAt (fun u => density n m j u y)
      (-(1+(m:ℝ)/n)*density n (m+2) (j+1) x y) x := by
  have hv := positive hn hx y
  have hd : HasDerivAt (fun u : ℝ => 1+(2*u*y+y^2)/(n:ℝ)) (2*y/n) x := by
    simpa using (((((hasDerivAt_id' x).const_mul 2).mul_const y).add_const (y^2)).div_const
      (n:ℝ)).const_add 1
  refine ((hd.rpow_const (p := -((n:ℝ)+m)/2) (.inl hv.ne')).const_mul (y^j)).congr_deriv ?_
  simp only [density,Nat.cast_add,Nat.cast_ofNat,pow_succ]
  rw [show -((n:ℝ)+m)/2-1 = -((n:ℝ)+(m+2))/2 by ring]
  field_simp

lemma moment_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) {m j : ℕ} (hj : j ≤ m) :
    HasDerivAt (fun t => moment n t m j) (-(1+(m:ℝ)/n)*moment n x (m+2) (j+1)) x := by
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨a,ha,hax⟩ := exists_between hx.1
  have ha' : a ∈ band n := ⟨ha,hax.trans hx.2⟩
  have hj' : j+1 ≤ m+2 := by omega
  let h (t y : ℝ) := -(1+(m:ℝ)/n)*density n (m+2) (j+1) t y
  have hB : IntegrableOn (fun y => ‖h a y‖) (Ioi 0) :=
    ((density_int hn ha' hj').const_mul (-(1+(m:ℝ)/n))).norm
  have hb : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), ∀ t ∈ Ioo a (√n), ‖h t y‖ ≤ ‖h a y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro t ht
    have ht' : t ∈ band n := ⟨ha.trans ht.1,ht.2⟩
    have hy' : 0 < y := hy
    have hv := positive hp ht' y
    have hv' := positive hp ha' y
    simp only [h,density,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    apply Real.rpow_le_rpow_of_nonpos hv' _ (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by norm_num))
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (by linarith only [mul_lt_mul_of_pos_right ht.1 hy']) hp.le)
  have hm : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (density n m j t) (volume.restrict (Ioi 0)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact (density_int hn ht hj).aestronglyMeasurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := h)
    (Ioo_mem_nhds hax hx.2) hm (density_int hn hx hj)
    ((density_int hn hx hj').const_mul (-(1+(m:ℝ)/n))).aestronglyMeasurable hb hB
    (Eventually.of_forall fun y t ht => density_deriv hp ⟨ha.trans ht.1,ht.2⟩ m j y)).2
  apply (hd.congr_of_eventuallyEq (show (fun t => moment n t m j) =ᶠ[𝓝 x] _ from ?_)).congr_deriv
  · simp only [h,density_eq hp hx,integral_const_mul,moment]
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  simp only [moment,density_eq hp ht]

lemma bracket_sum (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (k : ℕ) (a : ℕ → ℝ)
    (f : ℕ → ℝ × ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    bracket n x (fun z => ∑ i ∈ range (k+1), a i*f i z) =
      ∑ i ∈ range (k+1), a i*bracket n x (f i) := by
  unfold bracket
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  exact fun i _ => (integrable hn hx (hf i)).const_mul _

lemma bracket_sub (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (a b : ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bracket n x (fun z => a*f z-b*g z) = a*bracket n x f-b*bracket n x g := by
  unfold bracket
  simp only [sub_mul,mul_assoc]
  rw [integral_sub ((integrable hn hx hf).const_mul a) ((integrable hn hx hg).const_mul b),
    integral_const_mul,integral_const_mul]

/-- `z.1 = Z` and `z.2 = y Z`. -/
def S (n : ℕ) (K T : ℝ) (z : ℝ × ℝ) := T*z.1 + (√K/n)*z.2

def mixed (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*T^(i-j)*(√K/n)^j)*moment n x (i+a+b) (j+b)

lemma mixed_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (i a b : ℕ) :
    bracket n x (fun z => z.1^a*z.2^b*S n K T z^i) = mixed n K T x i a b := by
  let f (j : ℕ) (z : ℝ × ℝ) := z.1^(i-j+a)*z.2^(j+b)
  let d (j : ℕ) := (i.choose j:ℝ)*T^(i-j)*(√K/n)^j
  have he (z : ℝ × ℝ) : z.1^a*z.2^b*S n K T z^i = ∑ j ∈ range (i+1), d j*f j z := by
    rw [S,add_comm (T*z.1),add_pow,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f d
    rw [mul_pow,mul_pow,pow_add,pow_add]
    ring
  simp only [he]
  rw [bracket_sum hn hx i d f (fun j => by unfold f;fun_prop),mixed]
  apply sum_congr rfl
  intro j hj
  apply congrArg (d j * ·)
  unfold bracket moment
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he' : i-j+a+(j+b) = i+a+b := by have := mem_range.mp hj;omega
  unfold f
  simp only [mul_pow]
  rw [← he',pow_add]
  ring

def expansion (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixed n K T x i a b

lemma expansion_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (a b : ℕ) (h : ℕ → ℝ) :
    bracket n x (fun z => z.1^a*z.2^b*value k h (S n K T z)) = expansion n K T x k h a b := by
  let f (i : ℕ) (z : ℝ × ℝ) := z.1^a*z.2^b*S n K T z^i
  have he (z : ℝ × ℝ) : z.1^a*z.2^b*value k h (S n K T z) =
      ∑ i ∈ range (k+1), h i*f i z := by
    rw [value,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by unfold f;ring
  simp only [he]
  rw [bracket_sum hn hx k h f (fun i => by unfold f S;fun_prop)]
  simp only [f,mixed_exact hn hx,expansion]

/-- Unshifted diagonal correction before division by M. -/
def correction (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) :=
  T*expansion n K T x k h 1 0 - (1-1/(n:ℝ))*√K*expansion n K T x k h 0 1

def third (n : ℕ) (K T x : ℝ) (k : ℕ) (C B : ℕ → ℝ) :=
  √K*expansion n K T x k C 0 1 - expansion n K T x k B 0 0

lemma correction_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (h : ℕ → ℝ) :
    angularM n x * diagonalCorrection n K T x (value k h) = correction n K T x k h := by
  rw [diagonalCorrection,rayAverage,mul_div_cancel₀ _ (mass_pos_ray hn hx).ne',correction,
    ← expansion_exact hn hx,← expansion_exact hn hx,← bracket_sub hn hx]
  · unfold bracket
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [S,rayS,rayY,pow_one,pow_zero,mul_one,one_mul]
    rw [show √K/(n:ℝ)*(y*angularZ n x y) = √K*y*angularZ n x y/n by ring]
    ring
  all_goals unfold S;have := value_continuous k h;fun_prop

lemma third_exact (hn : 3 < (n:ℝ)) (hx : axis n K T ∈ band n) (C B : ℕ → ℝ) :
    angularM n (axis n K T) * Kernel.j n K (value k C) (value k B) T =
    third n K T (axis n K T) k C B := by
  rw [Kernel.j,rayAverage,mul_div_cancel₀ _ (mass_pos_ray hn hx).ne',third,
    ← expansion_exact hn hx,← expansion_exact hn hx]
  nth_rw 2 [← one_mul (bracket _ _ _)]
  rw [← bracket_sub hn hx]
  · unfold bracket
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [S,rayS,rayY,pow_one,pow_zero,mul_one,one_mul]
    rw [show √K/(n:ℝ)*(y*angularZ n (axis n K T) y) = √K*y*angularZ n (axis n K T) y/n by ring]
    ring
  all_goals unfold S;have := value_continuous k C;have := value_continuous k B;fun_prop

lemma tangent_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    angularM n x*tangentValue n c x = c*(2*angularM n 0)*angularG₀ n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hq := q_pos hp (by linarith : 2 < (n:ℝ)-1) hx
  rw [tangentValue,← mul_div_assoc,div_eq_iff hq.ne',← angular_tail_price hn hx,← angular_tail_mass hn hx]
  ring

/-- Full numerator before restriction to the diagonal. The second
certificate numerator is the partial derivative in x of this function. -/
def numerator (n : ℕ) (K L T guide : ℝ) (k : ℕ) (H C : ℕ → ℝ) (x : ℝ) :=
  L*angularG₀ n x-correction n K T x k H-(√K*x-n*regularA n K*T)*expansion n K T x k C 1 0-
    angularM n x*guide

lemma first_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K T ∈ band n)
    (H C : ℕ → ℝ) (g : ℝ) :
    angularM n (axis n K T)*(Kernel.F n K c (value k H) T-g) =
    numerator n K (c*(2*angularM n 0)) T g k H C (axis n K T) := by
  have h : √K*axis n K T = n*regularA n K*T := by
    unfold axis
    rw [← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  rw [numerator,h,sub_self,zero_mul,sub_zero,Kernel.F,mul_sub,mul_sub,tangent_exact hn hx,
    correction_exact hn hx]

def mixedX (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*T^(i-j)*(√K/n)^j)*
    (-(1+((i+a+b:ℕ):ℝ)/n)*moment n x (i+a+b+2) (j+b+1))

def expansionX (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixedX n K T x i a b

lemma expansion_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) (a b : ℕ) (h : ℕ → ℝ) :
    HasDerivAt (fun y => expansion n K T y k h a b) (expansionX n K T x k h a b) x := by
  unfold expansion expansionX
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  unfold mixed mixedX
  apply HasDerivAt.fun_sum
  intro j hj
  exact (moment_deriv hn hx (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)).const_mul _

def Gx (n : ℕ) (x : ℝ) :=
  (-((n:ℝ)-1)/2) * (1-x^2/(n:ℝ)) ^ (-((n:ℝ)-1)/2-1) * (-(2*x)/n)

private lemma G_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    HasDerivAt (angularG₀ n) (Gx n x) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv : 0 < 1-x^2/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  have h : HasDerivAt (fun u : ℝ => 1-u^2/(n:ℝ)) (-(2*x)/n) x := by
    refine ((((hasDerivAt_id' x).pow 2).div_const (n:ℝ)).const_sub 1).congr_deriv ?_
    norm_num
    ring
  refine (h.rpow_const (p := -((n:ℝ)-1)/2) (.inl hv.ne')).congr_deriv ?_
  unfold Gx
  ring

lemma M_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    HasDerivAt (angularM n) (-moment n x 2 1) x := by
  simpa only [base,Nat.cast_zero,zero_div,add_zero,neg_mul,one_mul] using
    moment_deriv hn hx (le_refl 0)

/-- The x derivative is taken first and the diagonal substitution second.
The term involving C therefore survives with factor `-√K`. -/
def second (n : ℕ) (K L T g : ℝ) (k : ℕ) (H C : ℕ → ℝ) :=
  let x := axis n K T
  L*Gx n x - (T*expansionX n K T x k H 1 0 -
    (1-1/(n:ℝ))*√K*expansionX n K T x k H 0 1) -
    √K*expansion n K T x k C 1 0 + moment n x 2 1*g

lemma second_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K T ∈ band n)
    (H C : ℕ → ℝ) (L g : ℝ) :
    HasDerivAt (numerator n K L T g k H C) (second n K L T g k H C) (axis n K T) := by
  have h : √K*axis n K T = n*regularA n K*T := by
    unfold axis
    rw [← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  have hcorr := ((expansion_deriv (k := k) (K := K) (T := T) hn hx 1 0 H).const_mul T).sub
    ((expansion_deriv (k := k) (K := K) (T := T) hn hx 0 1 H).const_mul ((1-1/(n:ℝ))*√K))
  have hterm := (((hasDerivAt_id' (axis n K T)).const_mul (√K)).sub_const (n*regularA n K*T)).mul
    (expansion_deriv (k := k) (K := K) (T := T) hn hx 1 0 C)
  refine (((((G_deriv hn hx).const_mul L).sub hcorr).sub hterm).sub
    ((M_deriv hn hx).mul_const g)).congr_deriv ?_
  simp only [second,h,sub_self,zero_mul]
  ring

/-- Off-axis unshifted cost R before subtracting the guide. -/
def raw (n : ℕ) (K c T : ℝ) (k : ℕ) (H C : ℕ → ℝ) (x : ℝ) :=
  tangentValue n c x-diagonalCorrection n K T x (value k H)-
    (√K*x-n*regularA n K*T)*rayAverage n x
      (fun y => angularZ n x y*value k C (rayS n K T x y))

lemma raw_exact (hn : 3 < (n:ℝ)) (hx : x ∈ band n)
    (H C : ℕ → ℝ) (g : ℝ) :
    angularM n x*(raw n K c T k H C x-g) =
      numerator n K (c*(2*angularM n 0)) T g k H C x := by
  have hz : angularM n x*rayAverage n x (fun y => angularZ n x y*value k C (rayS n K T x y)) =
      expansion n K T x k C 1 0 := by
    rw [rayAverage,mul_div_cancel₀ _ (mass_pos_ray hn hx).ne',← expansion_exact hn hx]
    unfold bracket
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [S,rayS,rayY,pow_one,pow_zero,mul_one]
    rw [show √K/(n:ℝ)*(y*angularZ n x y) = √K*y*angularZ n x y/n by ring]
  rw [raw,numerator,mul_sub,mul_sub,mul_sub,tangent_exact hn hx,correction_exact hn hx,
    mul_left_comm (angularM n x),hz]

open Slope
variable {s : Strip} {γ : ℝ}

def first (s : Strip) (n : ℕ) (K c γ : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  numerator n K (c*(2*angularM n 0)) T (guide s γ T) k H C (axis n K T)

def secondAt (s : Strip) (n : ℕ) (K c γ : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  second n K (c*(2*angularM n 0)) T (guide s γ T) k H C

def thirdAt (n : ℕ) (K : ℝ) (k : ℕ) (C B : ℕ → ℝ) (T : ℝ) :=
  third n K T (axis n K T) k C B

/-- Quotient rule for `g = ∂ᵤ R/z`. -/
def slopeAt (s : Strip) (n : ℕ) (K c γ : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  (secondAt s n K c γ k H C T - Mx n K T*(first s n K c γ k H C T/M n K T)) /
    (√K*N n K T)

def gradient (s : Strip) (n : ℕ) (K c γ : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  slopeAt s n K c γ k H C (max (-2) (min 2 T))

private lemma N_pos (hn : 3 < (n:ℝ)) (hx : axis n K T ∈ band n) : 0 < N n K T := by
  have hp : 0 < (n:ℝ) := by linarith
  rw [N,Axis.retained_eq hn hx]
  exact div_pos (q_pos hp (by linarith) hx) (J_pos hp (by linarith) hx)

lemma slope_exact (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K T ∈ band n)
    (H C : ℕ → ℝ) :
    HasDerivAt (raw n K c T k H C) (√K*Axis.Z n (axis n K T)*slopeAt s n K c γ k H C T)
      (axis n K T) := by
  have hm := mass_pos_ray hn hx
  have hn₀ := N_pos hn hx
  have hr := sqrt_pos.mpr hk
  let L := c*(2*angularM n 0)
  let g := guide s γ T
  let v := numerator n K L T g k H C
  have hd := ((second_exact (k := k) hn hk hx H C L g).div
    (M_deriv hn hx).differentiableAt.hasDerivAt hm.ne').add_const g
  have he : raw n K c T k H C =ᶠ[𝓝 (axis n K T)] fun u => v u/angularM n u + g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    unfold v L
    rw [← raw_exact hn hu,mul_div_cancel_left₀ _ (mass_pos_ray hn hu).ne',sub_add_cancel]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  unfold slopeAt secondAt Mx first M Axis.Z L g
  unfold N at hn₀ ⊢
  field_simp

private lemma cont_sum {g : ℕ → ℝ → ℝ} {l : Finset ℕ}
    (h : ∀ i ∈ l, ContinuousAt (g i) T) : ContinuousAt (fun t => ∑ i ∈ l, g i t) T :=
  tendsto_finsetSum _ h

private lemma expansion_at (hn : 3 < (n:ℝ)) (hx : axis n K T ∈ band n)
    (a b : ℕ) (h : ℕ → ℝ) :
    ContinuousAt (fun t => expansion n K t (axis n K t) k h a b) T ∧
    ContinuousAt (fun t => expansionX n K t (axis n K t) k h a b) T := by
  have hc {m j : ℕ} (hj : j ≤ m) :=
    (moment_deriv hn hx hj).continuousAt.comp (f := axis n K) (Axis.axis_deriv T).continuousAt
  unfold expansion expansionX mixed mixedX
  constructor
  all_goals
    apply cont_sum
    intro i _
    apply ContinuousAt.const_mul
    apply cont_sum
    intro j hj
    have := mem_range.mp hj
  · exact (show ContinuousAt (fun t : ℝ => (i.choose j:ℝ)*t^(i-j)*(√K/n)^j) T by
      fun_prop).mul (hc (by omega : j+b ≤ i+a+b))
  exact (show ContinuousAt (fun t : ℝ => (i.choose j:ℝ)*t^(i-j)*(√K/n)^j) T by
      fun_prop).mul ((hc (by omega : j+b+1 ≤ i+a+b+2)).const_mul _)

private lemma slope_continuous (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K T ∈ band n)
    (H C : ℕ → ℝ) : ContinuousAt (slopeAt s n K c γ k H C) T := by
  have hp : 0 < (n:ℝ) := by linarith
  have ht := (Axis.axis_deriv (n := n) (K := K) T).continuousAt
  have hm := (M_deriv hn hx).continuousAt.comp (f := axis n K) ht
  have hn' := (moment_deriv hn hx (by decide : 0 ≤ 1)).continuousAt.comp (f := axis n K) ht
  simp only [Function.comp_def,retained] at hn'
  have hN : ContinuousAt (N n K) T := hn'
  have hM : ContinuousAt (M n K) T := hm
  have hmx := ((moment_deriv hn hx (by decide : 1 ≤ 2)).continuousAt.comp
    (f := axis n K) ht)
  have hx' : ContinuousAt (Mx n K) T := by
    apply hmx.neg.congr_of_eventuallyEq
    filter_upwards [ht.eventually (isOpen_Ioo.mem_nhds hx)] with t h
    exact (M_deriv hn h).deriv
  have hh : ContinuousAt (fun t => angularG₀ n (axis n K t)) T := (G_deriv hn hx).continuousAt.comp ht
  have hg : ContinuousAt (fun t => Gx n (axis n K t)) T := by
    have h : 0 < 1-axis n K T^2/(n:ℝ) :=
      sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
    have hv : ContinuousAt (fun t => 1-axis n K t^2/(n:ℝ)) T :=
      continuousAt_const.sub ((ht.pow 2).div_const _)
    exact ((hv.rpow_const (p := -((n:ℝ)-1)/2-1) (.inl h.ne')).const_mul
      (-((n:ℝ)-1)/2)).mul ((ht.const_mul 2).neg.div_const _)
  have hy := expansion_at (k := k) hn hx 1 0 H
  have hz := expansion_at (k := k) hn hx 0 1 H
  have hc := (expansion_at (k := k) hn hx 1 0 C).1
  have hw : ContinuousAt (guide s γ) T := by unfold guide;fun_prop
  have hf : ContinuousAt (first s n K c γ k H C) T := by
    unfold first numerator correction
    exact (((hh.const_mul _).sub ((continuousAt_id.mul hy.1).sub (hz.1.const_mul _))).sub
      (((ht.const_mul _).sub (continuousAt_id.const_mul _)).mul hc)).sub (hm.mul hw)
  have hs : ContinuousAt (secondAt s n K c γ k H C) T := by
    unfold secondAt second
    exact (((hg.const_mul _).sub ((continuousAt_id.mul hy.2).sub (hz.2.const_mul _))).sub
      (hc.const_mul _)).add (hmx.mul hw)
  exact (hs.sub (hx'.mul (hf.div hM (mass_pos_ray hn hx).ne'))).div
    (hN.const_mul _) (mul_pos (sqrt_pos.mpr hk) (N_pos hn hx)).ne'

theorem gradient_continuous (hs : s.Covers n K) (H C : ℕ → ℝ) :
    Continuous (gradient s n K c γ k H C) := by
  have hclip : Continuous (fun t : ℝ => max (-2) (min 2 t)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu : |max (-2) (min 2 t)| ≤ 2 :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨hb₀,hb⟩ := Axis.speed_bounds hs
  have hv : |axis n K (max (-2) (min 2 t))| ≤ 4.2 := by
    change |Axis.speed n K*max (-2) (min 2 t)| ≤ 4.2
    rw [abs_mul,abs_of_nonneg hb₀]
    exact (mul_le_mul (hb.trans (by cases s <;> norm_num [Axis.cut] : Axis.cut s ≤ 2.1))
      hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hn : 4.2 < √(n:ℝ) := Real.lt_sqrt_of_sq_lt (by linarith [hs.1])
  have hx : axis n K (max (-2) (min 2 t)) ∈ band n := abs_lt.mp (hv.trans_lt hn)
  exact (slope_continuous (k := k) (s := s) (c := c) (γ := γ) (by linarith [hs.1])
    (zero_lt_one.trans hs.2.1) hx H C).comp (f := fun t : ℝ => max (-2) (min 2 t)) hclip.continuousAt

lemma gradient_eq (hT : T ∈ Set.Icc (0:ℝ) 1) (H C : ℕ → ℝ) :
    gradient s n K c γ k H C T = slopeAt s n K c γ k H C T := by
  rw [gradient,min_eq_right (by linarith [hT.2] : T ≤ 2),
    max_eq_right (by linarith [hT.1] : -2 ≤ T)]

local notation "I₀" => Set.Icc (0:ℝ) 1

lemma gradient_exact (hs : s.Covers n K) (hT : T ∈ I₀) (H C : ℕ → ℝ) :
    HasDerivAt (raw n K c T k H C)
      (√K*Axis.Z n (axis n K T)*gradient s n K c γ k H C T) (axis n K T) := by
  rw [gradient_eq hT]
  exact slope_exact (by linarith [hs.1]) (zero_lt_one.trans hs.2.1) (axis_band hs hT).2 H C

private lemma transport_one {f g : ℝ → ℝ} {a b : ℝ}
    (he : ∀ t ∈ I₀, f =ᶠ[𝓝 t] g) (hg : One g a b) : One f a b := by
  refine ⟨fun t ht => ?_,fun t ht => (hg.diff t ht).congr_of_eventuallyEq (he t ht),fun t ht => ?_⟩
  · rw [(he t ht).eq_of_nhds]
    exact hg.val t ht
  rw [(he t ht).deriv_eq]
  exact hg.slope t ht

private lemma transport_two {f g : ℝ → ℝ} {a b d : ℝ}
    (he : ∀ t ∈ I₀, f =ᶠ[𝓝 t] g) (hg : Two g a b d) : Two f a b d := by
  have hnear (t) (ht : t ∈ I₀) : ∀ᶠ u in 𝓝 t, f =ᶠ[𝓝 u] g :=
    eventually_eventually_nhds.mpr (he t ht)
  have he' (t) (ht : t ∈ I₀) : deriv f =ᶠ[𝓝 t] deriv g :=
    (hnear t ht).mono fun _ hu => hu.deriv_eq
  refine ⟨transport_one he hg.toOne,fun t ht => ?_,
    fun t ht => (hg.diff₂ t ht).congr_of_eventuallyEq (he' t ht),fun t ht => ?_⟩
  · filter_upwards [hnear t ht,hg.near t ht] with u he hu
    exact hu.congr_of_eventuallyEq he
  rw [(he' t ht).deriv_eq]
  exact hg.slope₂ t ht

/-- Transfer (C16) from the three finite moment expansions. Equality on
open neighbourhoods transports even the two endpoint second derivatives. -/
theorem residuals (hs : s.Covers n K) {H C B : ℕ → ℝ}
    (h₁ : Two (first s n K c γ k H C)
      ((row s).n₁*pico) ((row s).d₁*pico) ((row s).dd₁*pico))
    (h₂ : One (secondAt s n K c γ k H C) ((row s).n₂*pico) ((row s).d₂*pico))
    (h₃ : One (thirdAt n K k C B) ((row s).n₃*pico) ((row s).d₃*pico)) :
    Residuals s n K γ (Kernel.F n K c (value k H)) (gradient s n K c γ k H C)
      (Kernel.j n K (value k C) (value k B)) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hnbr (t : ℝ) (ht : t ∈ I₀) : ∀ᶠ u in 𝓝 t, axis n K u ∈ band n :=
    (Axis.axis_deriv t).continuousAt.eventually (isOpen_Ioo.mem_nhds (axis_band hs ht).2)
  refine ⟨transport_two ?_ h₁,transport_one ?_ h₂,transport_one ?_ h₃⟩
  · intro t ht
    filter_upwards [hnbr t ht] with u hu
    exact first_exact hn hk hu H C _
  · intro t ht
    filter_upwards [hnbr t ht,Ioo_mem_nhds (by linarith [ht.1] : -2 < t)
      (by linarith [ht.2] : t < 2)] with u hu hu'
    have hm : 0 < M n K u := mass_pos_ray hn hu
    have he : first s n K c γ k H C u = M n K u*(Kernel.F n K c (value k H) u-guide s γ u) :=
      (first_exact hn hk hu H C _).symm
    rw [gradient,min_eq_right hu'.2.le,max_eq_right hu'.1.le,slopeAt,
      mul_div_cancel₀ _ (mul_pos (sqrt_pos.mpr hk) (N_pos hn hu)).ne',he,
      mul_div_cancel_left₀ _ hm.ne',sub_add_cancel]
  intro t ht
  filter_upwards [hnbr t ht] with u hu
  exact third_exact hn hu C B

end SphericalCovering.AngularLoss.Exterior.Diagonal

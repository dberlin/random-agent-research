module

public import ChartExitLaw
public import AngularTangents

@[expose] public section

/-! # First and second moments of an exit ray

On the unit sphere the deleted vector is dilated by `Z`, while the new
coefficient and axial coordinate are `s Z` and `(c+s) Z`. Two integrations
by parts give the mixed moments, including the two diagonal corrections. -/
noncomputable section
namespace SphericalCovering.ChartIdent
open MeasureTheory Set Real Filter SignedTangent ChartConcentration
open AngularLoss hiding exitH
open scoped Topology

variable {n : ℕ} {c : ℝ}

def exitL (n : ℕ) (c : ℝ) := exitH n c * excess (exitH (n-1)) c / exitH (n-1) c

namespace Ray

def P (c s : ℝ) := 1 + 2*c*s + s^2
def Z (c s : ℝ) := (√(P c s))⁻¹
def A (c s : ℝ) := s*Z c s
def X (c s : ℝ) := (c+s)*Z c s
def price (n : ℕ) (c : ℝ) (g : ℝ → ℝ) := ∫ s in Ioi (0:ℝ), g s * Z c s ^ n
def mass (n : ℕ) (c : ℝ) := ∫ s in Ioi (0:ℝ), Z c s ^ n

theorem positive (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) : 0 < P c s := by
  unfold P
  nlinarith [hc.1,hc.2,sq_nonneg (c+s)]

lemma Z_pos (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) : 0 < Z c s :=
  inv_pos.mpr (sqrt_pos.mpr (positive hc s))

lemma Z_cont (hc : c ∈ Ioo (-1:ℝ) 1) : Continuous (Z c) :=
  Continuous.inv₀ (by unfold P; fun_prop) (fun s => (sqrt_pos.mpr (positive hc s)).ne')

lemma X_sq (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) : X c s ^ 2 + (1-c^2)*Z c s ^ 2 = 1 := by
  have hp := positive hc s
  rw [X,mul_pow,← add_mul,Z,inv_pow,sq_sqrt hp.le,← div_eq_mul_inv,div_eq_iff hp.ne']
  unfold P; ring

lemma z_scale (hn : 0 < (n:ℝ)) (s : ℝ) :
    angularZ n (√(n:ℝ)*c) (√(n:ℝ)*s) = Z c s := by
  unfold angularZ Z P
  rw [mul_pow,show 2*(√(n:ℝ)*c)*(√(n:ℝ)*s) = √(n:ℝ)^2*(2*c*s) by ring,
    sq_sqrt hn.le,← mul_add,mul_div_cancel_left₀ _ hn.ne']
  ring_nf

lemma kernel_scale (hn : 0 < (n:ℝ)) (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) :
    angularKernel n (√(n:ℝ)*c) (√(n:ℝ)*s) = Z c s^n := by
  unfold angularKernel
  rw [mul_pow,show 2*(√(n:ℝ)*c)*(√(n:ℝ)*s) = √(n:ℝ)^2*(2*c*s) by ring,
    sq_sqrt hn.le,← mul_add,mul_div_cancel_left₀ _ hn.ne',← add_assoc]
  have hp := (positive hc s).le
  unfold Z
  rw [sqrt_eq_rpow,inv_pow,← rpow_mul_natCast hp,← rpow_neg hp]
  unfold P
  congr 1
  ring

/-- Scale a chart row from the angular coordinates used by `conditional_ray_integral`. -/
theorem scale (hn : 0 < (n:ℝ)) (hc : c ∈ Ioo (-1:ℝ) 1) (F : ℝ → ℝ) :
    (∫ y in Ioi (0:ℝ), F y * angularKernel n (√(n:ℝ)*c) y) =
    √(n:ℝ) * price n c (fun s => F (√(n:ℝ)*s)) := by
  have h := integral_comp_mul_left_Ioi (fun y => F y * angularKernel n (√(n:ℝ)*c) y) 0
    (sqrt_pos.mpr hn)
  simp only [kernel_scale hn hc,mul_zero,smul_eq_mul] at h
  exact (mul_inv_cancel_left₀ (sqrt_pos.mpr hn).ne' _).symm.trans (congrArg (√(n:ℝ)*·) h).symm

lemma H_pos (hn : 2 < n) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < exitH n c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm : (2:ℝ) < n := by exact_mod_cast hn
  have hx := band_cos hp hc
  exact pos_of_mul_pos_right ((div_pos (J_pos hp hm hx) (q_pos hp hm hx)).trans_eq
    (mean_exitH hp hn hc)) (sqrt_nonneg _)

lemma mass_eq (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    ((n:ℝ)-1)*exitH (n-1) c*mass n c = 1 := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hx := band_cos hp hc
  have hq := q_pos hp hm hx
  have hx' := sqrt_pos.mpr hp
  have hs : angularM n (√(n:ℝ)*c) = √(n:ℝ)*mass n c := by
    simpa only [angularM,price,one_mul,mass] using scale hp hc (fun _ => 1)
  have h := angular_tail_mass hn' hx
  have ha : angularTailWeight n (√(n:ℝ)*c) =
      ((n:ℝ)-1)/√(n:ℝ)*exitH (n-1) c*q n (n-1) (√(n:ℝ)*c) := by
    have hj := H_cos hn hc
    rw [H,J,div_eq_iff hq.ne',div_eq_iff (by linarith : (n:ℝ)-1 ≠ 0)] at hj
    rw [angularTailWeight,div_mul_eq_mul_div,hj]
    field_simp
    ring_nf
    simp only [sq_sqrt hp.le]
    ring
  rw [ha,hs] at h
  field_simp at h
  linarith only [h]

lemma mass_pos (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < mass n c := by
  have h : (3:ℝ) < n := by exact_mod_cast hn
  exact pos_of_mul_pos_right (zero_lt_one.trans_eq (mass_eq hn hc).symm)
    (mul_nonneg (by linarith : 0 ≤ (n:ℝ)-1) (H_pos (by omega : 2 < n-1) hc).le)

lemma kernel_int (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    IntegrableOn (fun s => Z c s^n) (Ioi 0) := by
  by_contra h
  exact (mass_pos hn hc).ne' (integral_undef h)

theorem affine (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) (u v : ℝ) :
    price n c (fun s => u*A c s + v*X c s) =
    mass n c * (u*exitEll n c + v*exitH (n-1) c) := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hx := band_cos hp hc
  have h := angular_tail_affine hn' hx 1 u v 0
  rw [scale hp hc,← angular_tail_mass hn' hx,L_cos hn hc,H_cos hn hc] at h
  have hs : angularM n (√(n:ℝ)*c) = √(n:ℝ)*mass n c := by
    simpa only [angularM,price,one_mul,mass] using scale hp hc (fun _ => 1)
  have ht : 0 < angularTailWeight n (√(n:ℝ)*c) :=
    mul_pos (div_pos (rad_pos hp hx) hp) (f_pos hp hx)
  have he (s : ℝ) : u * (√(n:ℝ)*s * Z c s) + v * ((√(n:ℝ)*c+√(n:ℝ)*s)*Z c s) =
      √(n:ℝ)*(u*A c s+v*X c s) := by unfold A X; ring
  simp only [hs,sqrt_one,one_mul,add_zero,z_scale hp,he,price] at h
  simp only [mul_assoc (√(n:ℝ)),integral_const_mul] at h
  field_simp at h
  unfold price
  linarith only [h]

lemma firstA (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    price n c (A c) = mass n c * exitEll n c := by simpa using affine hn hc 1 0

lemma firstX (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    price n c (X c) = mass n c * exitH (n-1) c := by simpa using affine hn hc 0 1

/-- An unnormalized moment, with integrability carried through the algebra. -/
def Has (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (p : ℝ) : Prop :=
  IntegrableOn (fun s => g s*Z c s^n) (Ioi 0) ∧ price n c g = p

variable {g h : ℝ → ℝ} {p q : ℝ}

lemma Has.sub (hg : Has n c g p) (hh : Has n c h q) :
    Has n c (fun s => g s-h s) (p-q) := by
  simp only [Has,sub_mul,price]
  exact ⟨hg.1.sub hh.1,(integral_sub hg.1 hh.1).trans (congrArg₂ (·-·) hg.2 hh.2)⟩

lemma Has.mul (hg : Has n c g p) (b : ℝ) :
    Has n c (fun s => b*g s) (b*p) := by
  simp only [Has,mul_assoc b,price]
  exact ⟨hg.1.const_mul b,(integral_const_mul _ _).trans (congrArg (b*·) hg.2)⟩

lemma Has.rewrite (hg : Has n c g p) (he : ∀ s, g s = h s) (hp : p = q) :
    Has n c h q := by rwa [← funext he,← hp]

lemma has_one (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) : Has n c (fun _ => 1) (mass n c) := by
  simpa only [Has,price,one_mul,mass,and_true] using kernel_int hn hc

lemma has_A (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Has n c (A c) (mass n c*exitEll n c) := by
  refine ⟨?_,firstA hn hc⟩
  by_contra h
  have hp := (inv_pos.mpr (show 0 < (n:ℝ) by positivity)).trans_le (ell_lower hn hc)
  exact (mul_pos (mass_pos hn hc) hp).ne' ((firstA hn hc).symm.trans (integral_undef h))

lemma has_Z (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Has n c (Z c) (mass (n+1) c) := by
  have h (s : ℝ) : Z c s*Z c s^n = Z c s^(n+1) := (pow_succ' _ _).symm
  simp only [Has,price,h,mass,and_true]
  exact kernel_int (by omega) hc

private lemma X_bound (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) : |X c s| ≤ 1 := by
  have hg : 0 ≤ 1-c^2 := by nlinarith [hc.1,hc.2]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [X_sq hc s,mul_nonneg hg (sq_nonneg (Z c s))]

private lemma A_bound (hc : c ∈ Ioo (-1:ℝ) 1) (s : ℝ) : |A c s| ≤ 1+|c| * Z c s := by
  rw [show A c s = X c s - c*Z c s by unfold A X; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (Z_pos hc s)]
  exact add_le_add (X_bound hc s) le_rfl

private lemma kernel_deriv (hc : c ∈ Ioo (-1:ℝ) 1) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s => Z c s^n) (-(n:ℝ)*(X c s*Z c s*Z c s^n)) s := by
  have hp := positive hc s
  have hd : HasDerivAt (P c) (2*(c+s)) s := by
    have h := hasDerivAt_id' s
    refine (((h.const_mul (2*c)).const_add 1).add (h.fun_pow 2)).congr_deriv ?_
    norm_num; ring
  have hz : HasDerivAt (Z c) (-(c+s)*Z c s^3) s := by
    have hs := sqrt_pos.mpr hp
    refine ((hd.sqrt hp.ne').inv hs.ne').congr_deriv ?_
    unfold Z
    field_simp
  refine (hz.fun_pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel,X,pow_succ]
    ring

private lemma Z_limit (hc : c ∈ Ioo (-1:ℝ) 1) : Tendsto (Z c) atTop (𝓝 0) := by
  have ht : Tendsto (P c) atTop atTop := by
    apply tendsto_atTop_mono (f := fun s : ℝ => (c+s)^2)
    · intro s; unfold P; nlinarith [hc.1,hc.2]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  exact (tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop

private lemma kernel_limit (hn : 0 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun s => Z c s^n) atTop (𝓝 0) := by
  simpa only [zero_pow hn.ne'] using (Z_limit hc).pow n

private lemma s_limit (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun s => s*Z c s^n) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := (1:ℝ))).add ((Z_limit hc).const_mul |c|)).mul
    (kernel_limit (by omega : 0 < n-1) hc)
  rw [mul_zero] at he
  apply squeeze_zero_norm (fun s => ?_) he
  rw [Real.norm_eq_abs,show s*Z c s^n = A c s*Z c s^(n-1) by
    rw [A,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)],
    abs_mul,abs_of_pos (pow_pos (Z_pos hc s) _)]
  exact mul_le_mul_of_nonneg_right (A_bound hc s) (pow_pos (Z_pos hc s) _).le

/-- Boundary term at the deleted face. -/
lemma has_XZ (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Has n c (fun s => X c s*Z c s) (1/n) := by
  have hz := Z_cont hc
  have hi : IntegrableOn (fun s => X c s*Z c s*Z c s^n) (Ioi 0) := by
    refine (has_Z hn hc).1.mono' (by unfold X; fun_prop) ?_
    filter_upwards with s
    have hp := Z_pos hc s
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (pow_pos hp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.le (X_bound hc s)) (by positivity)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun s _ => kernel_deriv hc n s) (hi.const_mul (-(n:ℝ))) (kernel_limit (by omega) hc)
  rw [integral_const_mul] at he
  simp only [Z,P,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sqrt_one,inv_one,one_pow] at he
  refine ⟨hi,?_⟩
  rw [price,eq_div_iff (by positivity : (n:ℝ) ≠ 0)]
  unfold Z P
  linarith only [he]

lemma has_AX (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Has n c (fun s => A c s*X c s) (mass n c/n) := by
  have hz := Z_cont hc
  have hi : IntegrableOn (fun s => A c s*X c s*Z c s^n) (Ioi 0) := by
    refine ((kernel_int hn hc).add ((has_Z hn hc).1.const_mul |c|)).mono'
      (by unfold A X; fun_prop) ?_
    filter_upwards with s
    have hp := Z_pos hc s
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (pow_pos hp _),Pi.add_apply]
    have hh := (mul_le_of_le_one_right (abs_nonneg _) (X_bound hc s)).trans (A_bound hc s)
    linarith only [mul_le_mul_of_nonneg_right hh (pow_pos hp n).le]
  have hd (s : ℝ) : HasDerivAt (fun s => s*Z c s^n)
      (Z c s^n-(n:ℝ)*(A c s*X c s*Z c s^n)) s := by
    refine ((hasDerivAt_id' s).fun_mul (kernel_deriv hc n s)).congr_deriv ?_
    unfold A
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ)) (fun s _ => hd s)
    ((kernel_int hn hc).sub (hi.const_mul (n:ℝ))) (s_limit hn hc)
  rw [integral_sub (kernel_int hn hc) (hi.const_mul _),integral_const_mul,zero_mul] at he
  refine ⟨hi,?_⟩
  rw [price,eq_div_iff (by positivity : (n:ℝ) ≠ 0),mass]
  linarith only [he]

lemma mass_next (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    exitH n c*mass (n+1) c = 1/n := by
  have h := mass_eq (by omega : 3 < n+1) hc
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
  rw [eq_div_iff (by positivity : (n:ℝ) ≠ 0)]
  linarith only [h]

lemma has_AZ (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Has n c (fun s => A c s*Z c s) (exitL n c*mass (n+1) c) := by
  have hg : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]
  have he := (has_XZ hn hc).sub (((has_one hn hc).sub (has_AX hn hc)).mul c)
  refine (he.mul (1-c^2)⁻¹).rewrite ?_ ?_
  · intro s
    rw [inv_mul_eq_div,div_eq_iff hg.ne']
    have h := X_sq hc s
    unfold A X at *
    linarith only [congrArg (c*·) h]
  have hh := H_pos (by omega : 2 < n-1) hc
  have hp : 0 < (n:ℝ) := by positivity
  rw [exitL,excess,show ∀ a b d e : ℝ, a*b/d*e = a*e*b/d by intros; ring,mass_next hn hc]
  field_simp
  linarith only [congrArg (c*·) (mass_eq hn hc)]

theorem off_one (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) (v : ℝ) :
    price n c (fun s => (A c s-exitL n c)*(v*Z c s)) = 0 := by
  have h := ((has_AZ hn hc).sub ((has_Z hn hc).mul (exitL n c))).mul v
  exact (h.rewrite (h := fun s => (A c s-exitL n c)*(v*Z c s))
    (fun _ => by ring) (q := 0) (by ring)).2

theorem off_two (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) (v : ℝ) :
    price n c (fun s => (X c s-exitH n c)*(v*Z c s)) = 0 := by
  have h := ((has_XZ hn hc).sub ((has_Z hn hc).mul (exitH n c))).mul v
  exact (h.rewrite (h := fun s => (X c s-exitH n c)*(v*Z c s))
    (fun _ => by ring) (q := 0) (by rw [mass_next hn hc]; ring)).2

lemma ell_relation (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    mass n c * exitEll n c + c*mass (n+1) c = mass n c * exitH (n-1) c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hH := H_pos (by omega : 2 < n) hc
  rw [exitEll]
  have he := mass_next hn hc
  rw [eq_div_iff hp.ne'] at he
  field_simp
  linarith only [congrArg (c*·) he,congrArg (c*·) (mass_eq hn hc)]

theorem diag_one (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    price n c (fun s => (A c s-exitL n c)*A c s) = mass n c*kappaOne n c := by
  have h := ((has_AX hn hc).sub ((has_AZ hn hc).mul c)).sub ((has_A hn hc).mul (exitL n c))
  refine (Has.rewrite h ?_ ?_).2
  · intro s; unfold A X; ring
  have he : exitL n c*exitH (n-1) c = exitH n c*excess (exitH (n-1)) c :=
    div_mul_cancel₀ _ (H_pos (by omega) hc).ne'
  rw [kappaOne,← he,mul_sub,← mul_div_assoc,mul_one]
  linarith only [congrArg (exitL n c*·) (ell_relation hn hc)]

theorem diag_two (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    price n c (fun s => (X c s-exitH n c)*A c s) = mass n c*kappaTwo n c := by
  have h := (has_AX hn hc).sub ((has_A hn hc).mul (exitH n c))
  refine (Has.rewrite h (fun _ => by ring) ?_).2
  rw [kappaTwo]
  ring

end Ray
end SphericalCovering.ChartIdent
end

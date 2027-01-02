module

public import AngularFamilyJet
public import AngularFamilySupport
import all AngularFamilySupport

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal IntegerMatrix Set
open Expansion (speed)
open Finset (range sum_range_succ sum_range_succ' sum_le_sum sum_congr sum_div)

/-! The radial box extends beyond the physical endpoint. Use an upper
barrier with a multiple of r⁵(r−u(z)), where u dominates the speed. This
keeps the physical B bound much smaller than its full-box supremum. -/

private def barrier (D : ℤ) : List (List ℤ) :=
  [[107400*D],[],[],[],[],[-15449*D,-812*D],[7000*D]]

private def hull (d : ℤ) (u v : List (List ℤ)) :=
  (u.zip v).all fun rows => (rows.1.zip rows.2).all fun p =>
    decide (-389*d < 1000*p.1 ∧ 100000*p.1 < p.2)

section
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem signedB : hull (IntegerMatrix.scale radialBasis parameterBasis den)
    (apply₂ radialBasis parameterBasis b) (apply₂ radialBasis parameterBasis (barrier den)) = true :=
  by decide +kernel

private theorem slopeB : FamilyJet.scan₁ 30 22 den 7849 1000 b = true := by decide +kernel
private theorem bendB : FamilyJet.scan₂ 30 22 den 28311 1000 b = true := by decide +kernel

end

private lemma barrier_eval {D : ℤ} (hd : 0 < D) (r z : ℝ) :
    Transform.eval 30 22 (coeff₂ D (barrier D)) r z =
      107400+7000*r^5*(r-(2.207+0.116*z)) := by
  have hd' : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold Transform.eval
  rw [sum_range_succ' (n := 30),sum_range_succ' (n := 29),sum_range_succ' (n := 28),
    sum_range_succ' (n := 27),sum_range_succ' (n := 26),sum_range_succ' (n := 25),
    sum_range_succ' (n := 24)]
  simp [sum_range_succ' (n := 22),sum_range_succ' (n := 21),coeff₂,barrier]
  field_simp
  ring

private theorem hull_controls {T X : Basis} {dt dx : ℕ} {t : ℝ} {D : ℤ}
    {u v : List (List ℤ)} (ht : T.Valid dt 0 t) (hx : X.Valid dx (-1) 1) (hd : 0 < D)
    (h : hull (IntegerMatrix.scale T X D) (apply₂ T X u) (apply₂ T X v) = true)
    (p : Fin (dt+1) × Fin (dx+1)) :
    -0.389 < Transform.controls dt dx t (-1) 1 (coeff₂ D u) p ∧
    100000 * Transform.controls dt dx t (-1) 1 (coeff₂ D u) p <
      Transform.controls dt dx t (-1) 1 (coeff₂ D v) p := by
  have hi : p.1.val < T.rows.length := by rw [ht.length]; exact p.1.isLt
  have len (q : List (List ℤ)) : p.1.val < (apply₂ T X q).length := by
    rw [length_apply₂]; exact hi
  have width (q : List (List ℤ)) : p.2.val < ((apply₂ T X q)[p.1.val]'(len q)).length := by
    have he := width_apply₂ T X q hi
    rw [List.getElem?_eq_getElem (len q),Option.getD_some,hx.length] at he
    rw [he]; exact p.2.isLt
  have entry := of_decide_eq_true (at_zip (at_zip h (len u) (len v)) (width u) (width v))
  have hs : 0 < (IntegerMatrix.scale T X D:ℝ) := by exact_mod_cast scale_pos ht hx hd
  rw [← apply₂_eq ht hx D u p,← apply₂_eq ht hx D v p,← mul_div_assoc,
    div_lt_div_iff_of_pos_right hs,lt_div_iff₀ hs]
  simp only [List.getElem?_eq_getElem (len _),Option.getD_some,List.getElem?_eq_getElem (width _)]
  refine ⟨?_,by exact_mod_cast entry.2⟩
  have h₀ : -389*(IntegerMatrix.scale T X D:ℝ) <
      1000 * (((apply₂ T X u)[p.1.val]'(len u))[p.2.val]'(width u):ℝ) := by
    exact_mod_cast entry.1
  linarith only [h₀]

variable {r z K S : ℝ}

noncomputable def normalizedB (z r : ℝ) := Transform.eval 30 22 (coeff₂ den b) r z

theorem normalizedB_bounds (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    -0.389 < normalizedB z r ∧
    normalizedB z r < 1.074 + 0.07*r^5*(r-(2.207+0.116*z)) := by
  have ht : radialBasis.Valid 30 0 2.33 := by
    simpa [radialBasis,show (2.33:ℝ) = 233/100 by norm_num] using
      Basis.matrix_valid 30 0 233 (by decide : 0 < 100)
  have hx : parameterBasis.Valid 22 (-1) 1 := by
    simpa [parameterBasis] using Basis.matrix_valid 22 (-1) 1 (by decide : 0 < 1)
  have hd : 0 < den := by decide +kernel
  have h := hull_controls ht hx hd signedB
  let w := Transform.weights 30 22 (by norm_num : (0:ℝ) < 2.33) (by norm_num) hr hz
  have hl := w.mean_lt fun p => (h p).1
  have hu := w.mean_lt fun p => (h p).2
  unfold w at hl hu
  rw [BernsteinCone.Weights.mean_const,Transform.on_box] at hl
  rw [BernsteinCone.Weights.mean_mul,Transform.on_box,Transform.on_box,barrier_eval hd] at hu
  unfold normalizedB
  exact ⟨hl,by linarith only [hu]⟩

theorem normalizedB_jet (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    |deriv (normalizedB z) r| ≤ 7.849 ∧ |deriv (deriv (normalizedB z)) r| ≤ 28.311 := by
  exact ⟨(FamilyJet.sound₁ slopeB hr hz).trans (by norm_num),
    (FamilyJet.sound₂ bendB hr hz).trans (by norm_num)⟩

private lemma speed_upper (hk : K ∈ Icc (6:ℝ) 7) : speed 46 K ≤ 2.207+0.116*(2*K-13) := by
  have hp : 0 < K := lt_of_lt_of_le (by norm_num) hk.1
  rw [Family.speed_eq (covers hk),div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hk.1]) (by positivity))
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
  norm_num
  nlinarith only [hk.1,sq_nonneg (K-6.5),mul_nonneg (sub_nonneg.mpr hk.1) (sq_nonneg (K-6.5))]

/-- The physical range used for the auxiliary ray, not the larger
normalized rectangle where the upper-right corner is outside the strip. -/
theorem B_bounds (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    value (family.data 46 K).degree (family.data 46 K).B S ∈ Ioo (-0.389:ℝ) 1.074 := by
  have hr := Family.axis_initial (covers hk) hs
  rw [← Family.speed_mul] at hr
  have hb : 0 ≤ speed 46 K := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).1
  have hu := (mul_le_of_le_one_right hb hs.2).trans (speed_upper hk)
  rw [(values hk S).2.2]
  obtain ⟨hl,hh⟩ := normalizedB_bounds hr (parameter hk)
  exact ⟨hl,hh.trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (pow_nonneg hr.1 _)) (sub_nonpos.mpr hu)))⟩

/-- Both derivatives in S, carrying respectively one and two speed factors. -/
theorem B_jet (hk : K ∈ Icc (6:ℝ) 7) :
    Slope.Two (value (family.data 46 K).degree (family.data 46 K).B) 1.074 18.29 153.7 := by
  let f := normalizedB (2*K-13)
  let v := speed 46 K
  have hv : v ∈ Icc (0:ℝ) 2.33 := Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)
  have dr (s : ℝ) : HasDerivAt (fun y => v*y) v s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul v
  have he : value (family.data 46 K).degree (family.data 46 K).B = fun s => f (v*s) :=
    funext fun s => (values hk s).2.2
  have d (s : ℝ) : HasDerivAt (fun y => f (v*y)) (deriv f (v*s)*v) s := by
    have ha : DifferentiableAt ℝ f (v*s) :=
      (FamilyJet.hasDerivAt_first 30 22 den b (v*s) (2*K-13)).differentiableAt
    exact ha.hasDerivAt.comp s (dr s)
  have d₂ (s : ℝ) : HasDerivAt (deriv (fun y => f (v*y)))
      (deriv (deriv f) (v*s)*v*v) s := by
    rw [show deriv (fun y => f (v*y)) = (fun x => deriv f (v*x)*v) from funext fun x => (d x).deriv]
    have ha : DifferentiableAt ℝ (deriv f) (v*s) :=
      (FamilyJet.hasDerivAt_second 30 22 den b (v*s) (2*K-13)).differentiableAt
    exact (ha.hasDerivAt.comp s (dr s)).mul_const v
  have box (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : v*s ∈ Icc (0:ℝ) 2.33 :=
    ⟨mul_nonneg hv.1 hs.1,(mul_le_of_le_one_right hv.1 hs.2).trans hv.2⟩
  rw [he]
  refine ⟨⟨?_,fun s _ => (d s).differentiableAt,?_⟩,
    fun _ _ => Filter.Eventually.of_forall (fun s => (d s).differentiableAt),
    fun s _ => (d₂ s).differentiableAt,?_⟩
  · intro s hs
    have h := B_bounds hk hs
    rw [he] at h
    exact abs_le.mpr ⟨by linarith only [h.1],h.2.le⟩
  · intro s hs
    rw [(d s).deriv,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_mul (normalizedB_jet (box s hs) (parameter hk)).1 hv.2 hv.1
      (by norm_num)).trans (by norm_num)
  intro s hs
  rw [(d₂ s).deriv,abs_mul,abs_mul,abs_of_nonneg hv.1]
  have h := mul_le_mul (normalizedB_jet (box s hs) (parameter hk)).2 hv.2 hv.1 (by norm_num)
  exact (mul_le_mul h hv.2 hv.1 (by norm_num)).trans (by norm_num)

private def rowMass (p : List ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => rowMass p j + |p[j]?.getD 0|

private def totalMass (p : List (List ℤ)) : ℕ → ℤ
  | 0 => 0
  | i+1 => totalMass p i + rowMass (p[i]?.getD []) 23 * 233^i * 100^(30-i)

private theorem mass_check : totalMass b 31 ≤ 7401*den*100^30 := by decide +kernel

private lemma decoded_mass (hz : |2*K-13| ≤ 1) (i : ℕ) :
    |decode b K i| ≤ (rowMass (b[i]?.getD []) 23:ℝ)/den := by
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have he (n : ℕ) : (rowMass (b[i]?.getD []) n:ℝ) =
      ∑ j ∈ range n, |(((b[i]?.getD [])[j]?.getD 0:ℤ):ℝ)| := by
    induction n with
    | zero => simp [rowMass]
    | succ j ih => rw [rowMass,Int.cast_add,Int.cast_abs,ih,sum_range_succ]
  rw [decode,he,Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,coeff₂,abs_div,abs_of_pos hd,abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hz)

/-- The physical coefficient budget used by `AngularBands.Polynomial.Small.B`,
with the powers of 2.33 charged individually before summation. -/
theorem B_mass (hk : K ∈ Icc (6:ℝ) 7) :
    ∑ i ∈ range ((family.data 46 K).degree+1), |(family.data 46 K).B i| ≤ 7401 := by
  have hv : speed 46 K ∈ Icc (0:ℝ) 2.33 :=
    Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have he (n : ℕ) : (totalMass b n:ℝ) =
      ∑ i ∈ range n, (rowMass (b[i]?.getD []) 23:ℝ)*233^i*100^(30-i) := by
    induction n with
    | zero => simp [totalMass]
    | succ i ih => rw [totalMass,Int.cast_add,ih,sum_range_succ]; push_cast; rfl
  have hm : (totalMass b 31:ℝ) ≤ 7401*den*100^30 := by exact_mod_cast mass_check
  rw [he] at hm
  change (∑ i ∈ range 31, |decode b K i * speed 46 K ^ i|) ≤ 7401
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < den*100^30 by positivity)
  rw [Finset.sum_mul,← mul_assoc]
  refine le_trans (sum_le_sum ?_) hm
  intro i hi
  have hi' : i ≤ 30 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [abs_mul,abs_pow,abs_of_nonneg hv.1]
  have ha := decoded_mass (abs_le.mpr (parameter hk)) i
  have hw := mul_le_mul ha (pow_le_pow_left₀ hv.1 hv.2 i) (pow_nonneg hv.1 i)
    ((abs_nonneg _).trans ha)
  refine (mul_le_mul_of_nonneg_right hw (by positivity : (0:ℝ) ≤ den*100^30)).trans_eq ?_
  rw [show (2.33:ℝ) = 233/100 by norm_num,div_pow,
    show (100:ℝ)^30 = 100^i * 100^(30-i) by rw [← pow_add,Nat.add_sub_of_le hi']]
  field_simp

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

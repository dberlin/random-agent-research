module

public import AngularFamilyC
public import AngularFamilySupport
import all AngularFamilyC
import all AngularFamilySupport

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal IntegerMatrix Set
open Expansion (speed)
open Finset (sum_range_succ' sum_range_one)

/-! H and its first derivative are increasing in the normalized radius.
Compare at zero with short signed polynomials in z, and at the moving
right endpoint with the same affine speed majorant as for C. -/

private def H₁ := FamilyJet.first 30 22 h
private def H₂ := FamilyJet.second 30 22 h

section
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem H₁_check : FamilyBox.scan 29 22 den 3884 1000 (center (4*den) H₁) = true :=
  by decide +kernel
private theorem H₂_check : FamilyBox.scan 28 22 den 8205 1000 (center (83*den/10) H₂) = true :=
  by decide +kernel

private theorem H_edge : Edge.check 30 h 22079 1103 1968 0 = true := by decide +kernel
private theorem H₁_edge : Edge.check 29 H₁ 22079 1103 3703 0 = true := by decide +kernel

end

private def originBasis := Basis.matrix 0 0 1 1
private def minorant (a b c : ℤ) := [[a*2^150,b*2^150,c*2^150]]

private def originTest (p : List (List ℤ)) (a b c : ℤ) :=
  below (apply₂ originBasis parameterBasis (minorant a b c)) (apply₂ originBasis parameterBasis p)

private theorem H_zero : originTest h 19558 (-1075) 0 = true := by decide +kernel
private theorem H₁_zero : originTest H₁ 13422 (-1346) 109 = true := by decide +kernel

variable {r z K S : ℝ}

private lemma origin_bound {p : List (List ℤ)} {a b c : ℤ} (d : ℕ)
    (hs : originTest p a b c = true) (hz : z ∈ Icc (-1:ℝ) 1) :
    (a+b*z+c*z^2)/102400 < Transform.eval d 22 (coeff₂ den p) 0 z := by
  have ht : originBasis.Valid 0 0 1 := by
    simpa [originBasis] using Basis.matrix_valid 0 0 1 (by decide : 0 < 1)
  have hx : parameterBasis.Valid 22 (-1) 1 := by
    simpa [parameterBasis] using Basis.matrix_valid 22 (-1) 1 (by decide : 0 < 1)
  have hh := (Transform.weights 0 22 zero_lt_one (by norm_num) (left_mem_Icc.mpr zero_le_one) hz).mean_lt
    (compare_controls ht hx (by decide +kernel : 0 < den) hs)
  rw [BernsteinCone.Weights.mean_mul,Transform.on_box,Transform.on_box] at hh
  have he : Transform.eval 0 22 (coeff₂ den (minorant a b c)) 0 z = (a+b*z+c*z^2)/1024 := by
    simp [Transform.eval,sum_range_succ' (n := 22),sum_range_succ' (n := 21),
      sum_range_succ' (n := 20),coeff₂,minorant,den]
    ring
  rw [he] at hh
  have hi : Transform.eval d 22 (coeff₂ den p) 0 z = Transform.eval 0 22 (coeff₂ den p) 0 z := by
    unfold Transform.eval
    rw [sum_range_succ' (n := d)]
    simp
  rw [hi]
  linarith only [hh]

noncomputable def normalizedH (z r : ℝ) := Transform.eval 30 22 (coeff₂ den h) r z

private lemma hd₁ (z r : ℝ) : HasDerivAt (normalizedH z)
    (Transform.eval 29 22 (coeff₂ den H₁) r z) r := FamilyJet.hasDerivAt_first 30 22 den h r z

private lemma hd₂ (z r : ℝ) : HasDerivAt (deriv (normalizedH z))
    (Transform.eval 28 22 (coeff₂ den H₂) r z) r := FamilyJet.hasDerivAt_second 30 22 den h r z

theorem normalizedH_jet (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    deriv (normalizedH z) r ∈ Icc (0.116:ℝ) 7.884 ∧
    deriv (deriv (normalizedH z)) r ∈ Icc (0.0949:ℝ) 16.505 := by
  have hs := FamilyBox.sound H₁_check hr hz
  have hb := FamilyBox.sound H₂_check hr hz
  rw [eval_center,← (hd₁ z r).deriv,abs_le] at hs
  rw [eval_center,← (hd₂ z r).deriv,abs_le] at hb
  norm_num [den] at hs hb
  exact ⟨⟨by linarith only [hs.1],by linarith only [hs.2]⟩,
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩⟩

private lemma increasingH (hz : z ∈ Icc (-1:ℝ) 1) :
    MonotoneOn (normalizedH z) (Icc 0 2.33) ∧ MonotoneOn (deriv (normalizedH z)) (Icc 0 2.33) := by
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hd₁ z x).continuousAt.continuousWithinAt)
      (fun x _ => (hd₁ z x).differentiableAt.differentiableWithinAt) ?_
    exact fun x hx => le_trans (by norm_num) (normalizedH_jet (interior_subset hx) hz).1.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (hd₂ z x).continuousAt.continuousWithinAt)
    (fun x _ => (hd₂ z x).differentiableAt.differentiableWithinAt) ?_
  exact fun x hx => le_trans (by norm_num) (normalizedH_jet (interior_subset hx) hz).2.1

private lemma unit_pow (hz : z ∈ Icc (-1:ℝ) 1) (n : ℕ) : z^n ∈ Icc (-1:ℝ) 1 :=
  abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hz))

private theorem speed_lower (hk : K ∈ Icc (6:ℝ) 7) : 2.201+0.116*(2*K-13) ≤ speed 46 K := by
  have hp : 0 < K := by linarith only [hk.1]
  have hz := parameter hk
  rw [Family.speed_eq (covers hk),le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by linarith only [hk.1])
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
  norm_num
  linarith only [hz.1,(unit_pow hz 2).2,(unit_pow hz 3).2]

private theorem originH (hk : K ∈ Icc (6:ℝ) 7) :
    0.418 ≤ speed 46 K * normalizedH (2*K-13) 0 ∧
    0.63 ≤ deriv (normalizedH (2*K-13)) 0 * speed 46 K ^ 2 := by
  have hz := parameter hk
  have hv := speed_lower hk
  have hp : 0 ≤ 2.201+0.116*(2*K-13) := by linarith only [hz.1]
  have h₀ := origin_bound 30 H_zero hz
  have h₁ := origin_bound 29 H₁_zero hz
  norm_num at h₀ h₁
  constructor
  · apply le_trans _ (mul_le_mul hv h₀.le (by linarith only [hz.2]) (hp.trans hv))
    linarith only [hz.2,(unit_pow hz 2).2]
  rw [(hd₁ _ _).deriv,mul_comm]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ hp hv 2) h₁.le
    (by linarith only [hz.2,sq_nonneg (2*K-13)]) (sq_nonneg _))
  linarith only [hz.1,(unit_pow hz 2).1,(unit_pow hz 3).1,(unit_pow hz 4).1]

private lemma H_deriv (hk : K ∈ Icc (6:ℝ) 7) (s : ℝ) :
    let f := value (family.data 46 K).degree (family.data 46 K).H
    let v := speed 46 K
    let z := 2*K-13
    HasDerivAt f (deriv (normalizedH z) (v*s)*v^2) s ∧
    HasDerivAt (deriv f) (deriv (deriv (normalizedH z)) (v*s)*v^3) s := by
  intro f v z
  have he : f = fun x => v*normalizedH z (v*x) := funext fun x => (values hk x).1
  have hv (x : ℝ) : HasDerivAt (fun y => v*y) v x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul v
  have hd (x : ℝ) : HasDerivAt f (deriv (normalizedH z) (v*x)*v^2) x := by
    rw [he]
    refine ((((hd₁ z (v*x)).differentiableAt.hasDerivAt.comp x (hv x)).const_mul v).congr_deriv ?_)
    ring
  refine ⟨hd s,?_⟩
  rw [show deriv f = fun x => deriv (normalizedH z) (v*x)*v^2 from funext fun x => (hd x).deriv]
  refine (((hd₂ z (v*s)).differentiableAt.hasDerivAt.comp s (hv s)).mul_const (v^2)).congr_deriv ?_
  ring

private theorem H_box (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    let z := 2*K-13
    let v := speed 46 K
    v*S ∈ Icc (0:ℝ) 2.33 ∧ v ∈ Icc (0:ℝ) 2.3182 ∧
      edge z ∈ Icc (0:ℝ) 2.33 ∧ v*S ≤ edge z := by
  have hv : 0 ≤ speed 46 K := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).1
  obtain ⟨hl,hu⟩ := speed_edge hk
  have hr := Family.axis_initial (covers hk) hs
  rw [← Family.speed_mul] at hr
  exact ⟨hr,⟨hv,hl.trans hu⟩,⟨hv.trans hl,by linarith only [hu]⟩,
    (mul_le_of_le_one_right hv hs.2).trans hl⟩

theorem H_slope (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    deriv (value (family.data 46 K).degree (family.data 46 K).H) S ∈ Icc (0.63:ℝ) 19.91 := by
  have hz := parameter hk
  obtain ⟨hr,hv,he,hu⟩ := H_box hk hs
  have h₀ := (increasingH hz).2 (left_mem_Icc.mpr (by norm_num)) hr hr.1
  have h₁ := (increasingH hz).2 hr he hu
  have e := (abs_le.mp (Edge.sound H₁_edge hz)).2
  norm_num at e
  rw [(H_deriv hk S).1.deriv]
  refine ⟨(originH hk).2.trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)),?_⟩
  rw [(hd₁ _ (edge _)).deriv] at h₁
  unfold edge at h₁
  have h := h₁.trans (show _ ≤ (3.703:ℝ) by linarith only [e])
  exact (mul_le_mul h (pow_le_pow_left₀ hv.1 hv.2 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem H_strictMono (hk : K ∈ Icc (6:ℝ) 7) :
    StrictMonoOn (value (family.data 46 K).degree (family.data 46 K).H) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (H_deriv hk x).1.continuousAt.continuousWithinAt)
    (fun _ hx => lt_of_lt_of_le (by norm_num) (H_slope hk (interior_subset hx)).1)

theorem H_support (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    0.418 + 0.63*S ≤ value (family.data 46 K).degree (family.data 46 K).H S := by
  have h := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (H_deriv hk x).1.continuousAt.continuousWithinAt)
    (fun x _ => (H_deriv hk x).1.differentiableAt.differentiableWithinAt)
    (fun _ hx => (H_slope hk (interior_subset hx)).1) 0 (left_mem_Icc.mpr zero_le_one) S hs hs.1
  rw [(values hk 0).1,mul_zero] at h
  have h₀ := (originH hk).1
  unfold normalizedH at h₀
  linarith only [h,h₀]

theorem H_lower (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    0.418 + 0.5*S ≤ value (family.data 46 K).degree (family.data 46 K).H S := by
  linarith only [H_support hk hs,hs.1]

theorem H_bounds (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    value (family.data 46 K).degree (family.data 46 K).H S ∈ Icc (0.418:ℝ) 4.563 := by
  refine ⟨by linarith only [H_support hk hs,hs.1],?_⟩
  have hz := parameter hk
  obtain ⟨hr,hv,he,hu⟩ := H_box hk hs
  have hh := (increasingH hz).1 hr he hu
  have e := (abs_le.mp (Edge.sound H_edge hz)).2
  norm_num at e
  unfold normalizedH edge at hh
  have h := hh.trans (show _ ≤ (1.968:ℝ) by linarith only [e])
  rw [(values hk S).1]
  exact ((mul_le_mul_of_nonneg_left h hv.1).trans
    (mul_le_mul_of_nonneg_right hv.2 (by norm_num))).trans (by norm_num)

theorem H_jet (hk : K ∈ Icc (6:ℝ) 7) :
    Slope.Two (value (family.data 46 K).degree (family.data 46 K).H) 4.563 19.91 206 := by
  refine ⟨⟨?_,fun s _ => (H_deriv hk s).1.differentiableAt,?_⟩,
    fun _ _ => Filter.Eventually.of_forall (fun s => (H_deriv hk s).1.differentiableAt),
    fun s _ => (H_deriv hk s).2.differentiableAt,?_⟩
  · intro s hs
    have h := H_bounds hk hs
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  · intro s hs
    have h := H_slope hk hs
    exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩
  intro s hs
  obtain ⟨hr,hv,_⟩ := H_box hk hs
  have h := (normalizedH_jet hr (parameter hk)).2
  rw [(H_deriv hk s).2.deriv,abs_mul,abs_pow,abs_of_nonneg hv.1,
    abs_of_nonneg (le_trans (by norm_num) h.1)]
  exact (mul_le_mul h.2 (pow_le_pow_left₀ hv.1 hv.2 3) (pow_nonneg hv.1 _) (by norm_num)).trans
    (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

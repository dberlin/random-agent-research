module

public import AngularRoot
public import AngularRootData
import all ExteriorRoots

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open AngularBands Exterior Exterior.Axis Exterior.Axis.Certificate Exterior.Roots Real Set
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P
open SignedTangent hiding b

/- Homogenize on `(S,1-S)` to certify support including both endpoints. -/
private def total : ℕ → P
  | 0 => c 1
  | k+1 => (X+Y)*total k

private def hom : ℕ → (ℕ → ℤ) → P
  | 0, f => c (f 0)
  | k+1, f => c (f 0)*total (k+1)+X*hom k (fun i => f (i+1))

private def supportPoly :=
  c 4 * hom 30 (fun i => bRow[i]?.getD 0) +
    c scale * (c 17 * total 30 - c 20 * X * total 29)

set_option maxHeartbeats 2000000 in
private lemma support_checked : supportPoly.ok = true := by decide +kernel

noncomputable section
variable {K t : ℝ}

private lemma total_eq (x : ℝ) (k : ℕ) : (total k).eval x (1-x) = 1 := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp [total,ih]

private lemma hom_eq (x : ℝ) (k : ℕ) (f : ℕ → ℤ) :
    (hom k f).eval x (1-x) = scale * Diagonal.value k (fun i => (f i:ℝ)/scale) x := by
  have hs : (scale:ℝ) ≠ 0 := by norm_num [scale]
  induction k generalizing f with
  | zero => simp [hom,Diagonal.value,mul_div_cancel₀ _ hs]
  | succ k ih =>
    rw [hom,eval_add,eval_mul,eval_c,total_eq,mul_one,eval_mul,eval_X,ih,Diagonal.value,
      Diagonal.value,Finset.sum_range_succ' (n := k+1)]
    simp only [pow_succ,pow_zero,mul_one,← mul_assoc,← Finset.sum_mul]
    field_simp
    ring

/-- All 31 coefficients satisfy the affine support test, with no rounding
or interpolation errors in evaluating the supplied polynomial. -/
theorem support (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    0.44 + 5 * (x - 0.938) ≤ Diagonal.value proposal.degree proposal.B x := by
  have h := P.nonneg _ support_checked hx.1 (sub_nonneg.mpr hx.2)
  simp only [supportPoly,eval_add,eval_mul,eval_c,eval_sub,eval_X,hom_eq,total_eq,
    Int.cast_ofNat,Int.cast_natCast] at h
  change _ ≤ Diagonal.value 30 (fun i => (bRow[i]?.getD 0:ℤ) / (scale:ℝ)) x
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale by norm_num [scale])
  linarith only [h]

private def left := (2.0885:ℝ)
private def right := (2.0889:ℝ)
private def y := (5/41:ℝ)

private lemma numeric :
    b 46 left (lowQ.atX y left) ≤ 6.4999 * d 46 left (lowQ.atX y left) ∧
    6.5001 * d 46 right (highQ.atX y right) ≤ b 46 right (highQ.atX y right) ∧
    46 ≤ 0.42234 * a 46 left (lowP.atX y left) ∧
    0.42226 * a 46 right (highP.atX y right) ≤ 46 := by
  simp only [b,d,a,rad,Pair.atX,lowQ,highQ,lowP,highP,Form.poly,line,eval_add,eval_mul,
    eval_c,eval_X,eval_Y]
  norm_num [left,right,y]

private lemma band_of_mem (h : t ∈ Icc (0:ℝ) right) : t ∈ band 46 := by
  have hr : right < √(46:ℝ) := lt_sqrt_of_sq_lt (by norm_num [right])
  exact ⟨(neg_neg_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ) < 46))).trans_le h.1,h.2.trans_lt hr⟩

private lemma enclosed (hK : K ∈ Icc (6.4999:ℝ) 6.5001) (ht : t ∈ band 46)
    (he : SignedTangent.H 46 t = K * L 46 t) : t ∈ Icc left right := by
  have hl := band_of_mem (t := left) (by norm_num [left,right])
  have hr := band_of_mem (t := right) (by norm_num [right])
  have hn : (3:ℝ) < 46 := by norm_num
  have hK₀ : 0 < K := by linarith [hK.1]
  have hd (x : ℝ) (h : x ∈ band 46) : 0 < d 46 x (logRate 46 46 x) := by
    obtain ⟨hb,hf⟩ := Roots.flux_L (n := 46) (by norm_num) h
    exact pos_of_mul_pos_right (hf ▸ mul_pos hb (L_pos hn h)) (H_pos hn h).le
  have hy : 0 ≤ y := by norm_num [y]
  have hdim : (46:ℝ) = 41*(1+y) := by norm_num [y]
  obtain ⟨hl₀,hr₀,_⟩ := numeric
  constructor
  · have hh := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket (by norm_num : (41:ℝ) ≤ 46)
      hl (by norm_num [left]) hy hdim).2.2.1 (rad_pos (by norm_num) hl).le
    have h₁ : b 46 left (logRate 46 46 left) ≤ K * d 46 left (logRate 46 46 left) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hK.1 (hd _ hl).le)
      unfold b d at hl₀ ⊢
      linarith only [hl₀,hh]
    have h₂ : SignedTangent.H 46 left ≤ K*L 46 left := by
      apply le_of_mul_le_mul_right _ (hd _ hl)
      have hflux := (Roots.flux_L (n := 46) (by norm_num) hl).2
      norm_num only [Nat.cast_ofNat] at hflux
      linarith only [hflux,mul_le_mul_of_nonneg_right h₁ (L_pos hn hl).le]
    by_contra! h
    linarith only [he,h₂,H_strict hn ht hl h,mul_le_mul_of_nonneg_left (order hn ht hl h.le).2.2 hK₀.le]
  have hh := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket (by norm_num : (41:ℝ) ≤ 46)
    hr (by norm_num [right]) hy hdim).2.2.2 (rad_pos (by norm_num) hr).le
  have h₁ : K * d 46 right (logRate 46 46 right) ≤ b 46 right (logRate 46 46 right) := by
    refine le_trans (mul_le_mul_of_nonneg_right hK.2 (hd _ hr).le) ?_
    unfold b d at hr₀ ⊢
    linarith only [hr₀,hh]
  have h₂ : K*L 46 right ≤ SignedTangent.H 46 right := by
    apply le_of_mul_le_mul_right _ (hd _ hr)
    have hflux := (Roots.flux_L (n := 46) (by norm_num) hr).2
    norm_num only [Nat.cast_ofNat] at hflux
    linarith only [hflux,mul_le_mul_of_nonneg_right h₁ (L_pos hn hr).le]
  by_contra! h
  linarith only [he,h₂,H_strict hn hr ht h,mul_le_mul_of_nonneg_left (order hn hr ht h.le).2.2 hK₀.le]

private lemma mass_bounds : angularM 46 left ≤ 0.42234 ∧ 0.42226 ≤ angularM 46 right := by
  have hl := band_of_mem (t := left) (by norm_num [left,right])
  have hr := band_of_mem (t := right) (by norm_num [right])
  have hy : 0 ≤ y := by norm_num [y]
  have hdim : (46:ℝ) = 41*(1+y) := by norm_num [y]
  have h₁ := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket (by norm_num : (41:ℝ) ≤ 46)
    hl (by norm_num [left]) hy hdim).1 (rad_pos (by norm_num) hl).le
  have h₂ := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket (by norm_num : (41:ℝ) ≤ 46)
    hr (by norm_num [right]) hy hdim).2.1 (rad_pos (by norm_num) hr).le
  have hp : 0 < lowP.atX y right := div_pos (lowP.num.pos (by decide) (by norm_num [right]) hy)
    (lowP.den.pos (by decide) (by norm_num [right]) hy)
  have hq := hp.trans_le (Axis.Certificate.bracket (by norm_num : (41:ℝ) ≤ 46)
    hr (by norm_num [right]) hy hdim).1
  obtain ⟨_,_,h₃,h₄⟩ := numeric
  rw [(Roots.kernel_eq (n := 46) (by norm_num) hl).1,(Roots.kernel_eq (n := 46) (by norm_num) hr).1]
  simp only [Nat.cast_ofNat]
  unfold a at h₃ h₄ ⊢
  constructor
  · apply (div_le_iff₀ (by linarith only [h₁,h₃])).mpr
    exact h₃.trans (mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) (by norm_num))
  have ht : 0 < right := by norm_num [right]
  have hv := rad_pos (by norm_num) hr
  apply (le_div_iff₀ (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (by norm_num : (0:ℝ) ≤ 0.42226)).trans h₄

private lemma radial_sq (x : ℝ) (hx : x ∈ band 46) :
    angularG₀ 46 x ^ 2 = ((1-x^2/46)^45)⁻¹ := by
  have hp : 0 < 1-x^2/46 := sub_pos.mpr ((div_lt_one (by norm_num : (0:ℝ) < 46)).mpr
    (sub_pos.mp (rad_pos (by norm_num) hx)))
  rw [angularG₀,Nat.cast_ofNat,← Real.rpow_mul_natCast hp.le]
  rw [show (-((46:ℝ)-1)/2)*((2:ℕ):ℝ) = -((45:ℕ):ℝ) by norm_num,Real.rpow_neg hp.le,
    Real.rpow_natCast]

theorem price_bounds {p : Data} (hK : K ∈ Icc (6.4999:ℝ) 6.5001)
    (ht : t ∈ band 46) (he : SignedTangent.H 46 t = K * L 46 t)
    (hp : p.L ∈ Icc (0.04474:ℝ) 0.04480) :
    46*(1-tangentValue 46 (p.c 46) t) ≤ Band.initial.row.center ∧
    tangentValue 46 (p.c 46) t ≤ 1 := by
  have hl := band_of_mem (t := left) (by norm_num [left,right])
  have hr := band_of_mem (t := right) (by norm_num [right])
  have hn : (3:ℝ) < 46 := by norm_num
  have hg : 9.4078 ≤ angularG₀ 46 left := by
    have hx : 0 < 1-left^2/46 := by norm_num [left]
    apply le_of_sq_le_sq _ (by unfold angularG₀; norm_num only [Nat.cast_ofNat]; positivity)
    rw [radial_sq _ hl]
    norm_num [left]
  have hg' : angularG₀ 46 right ≤ 9.4164 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [radial_sq _ hr]
    norm_num [right]
  have hc : 0 < p.c 46 := div_pos (by linarith [hp.1])
    (mul_pos two_pos (angularM_zero_pos (by norm_num)))
  have hm : MonotoneOn (tangentValue 46 (p.c 46)) (band 46) := by
    intro a ha b hb hab
    have h₀ := band_of_mem (t := 0) (by norm_num [right])
    have hq := q_pos (by norm_num : (0:ℝ) < 46) (by norm_num : (2:ℝ) < 46-1) h₀
    unfold tangentValue
    simp only [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (mul_pos hc (mul_pos two_pos hq)).le (q_pos (by norm_num) (by norm_num) hb)
      (order hn ha hb hab).1
  obtain ⟨htl,htr⟩ := enclosed hK ht he
  have hval (x : ℝ) (hx : x ∈ band 46) :
      tangentValue 46 (p.c 46) x = p.L * angularG₀ 46 x / angularM 46 x := by
    rw [tangentValue_eq (by norm_num) hx,p.scale (by norm_num)]
  have hgl : 0.9962 ≤ tangentValue 46 (p.c 46) left := by
    rw [hval _ hl,le_div_iff₀ (ConeTransfer.mass_pos_ray (by norm_num) hl)]
    linarith only [mass_bounds.1,mul_le_mul hp.1 hg (by norm_num) (by linarith [hp.1])]
  constructor
  · norm_num [Band.row]
    linarith only [hgl,hm hl ht htl]
  refine (hm ht hr htr).trans ?_
  rw [hval _ hr,div_le_iff₀ (ConeTransfer.mass_pos_ray (by norm_num) hr)]
  have hgr : 0 ≤ angularG₀ 46 right := by
    unfold angularG₀
    exact Real.rpow_nonneg (by norm_num [right]) _
  linarith only [mass_bounds.2,mul_le_mul hp.2 hg' hgr (by norm_num)]

/-- At the single-point calibration only residual and cone verification
remain. Both the normalization and support are proved from exact dyadics. -/
theorem checks (ht : t ∈ band 46) (ht₀ : 0 < t) (he : SignedTangent.H 46 t = 6.5 * L 46 t)
    (hd : proposal.Budgets 46 6.5) (hc : proposal.Cones .initial 46 6.5 0.75) :
    Nonempty (proposal.Checks .initial 46 6.5 t) := by
  have hr : Band.initial.Covers 46 6.5 := by norm_num [Band.Covers,Band.row]
  have h := bounds (n := 46) hr ht ht₀ he
  have hp : proposal.L ∈ Icc (0.04474:ℝ) 0.04480 := by norm_num [proposal,price,scale]
  obtain ⟨h₁,h₂⟩ := price_bounds (K := 6.5) (by norm_num) ht he hp
  obtain ⟨hz⟩ := h.signs _ (by norm_num only [Nat.cast_ofNat]; exact h₁)
  refine ⟨⟨by linarith [hp.1],hz,h₂,0.75,?_,hd,hc,5,by norm_num,
    h.slope_cost hr ht (by norm_num [maxSlope]),?_⟩⟩
  · exact (h.beta _ h₂).trans (by norm_num [Box.ofBand,Box.maxBeta])
  intro x hx
  norm_num [Band.row]
  linarith only [support x hx,h.root]

theorem inputs (hd : proposal.Budgets 46 6.5) (hc : proposal.Cones .initial 46 6.5 0.75) :
    AngularInputs 46 6.5 .initial :=
  angularInputs (by norm_num [Band.Covers,Band.row])
    (fun _ ht ht₀ he => ⟨proposal,checks ht ht₀ he hd hc⟩)

end
end SphericalCovering.AngularLoss.AngularRoot.Cell

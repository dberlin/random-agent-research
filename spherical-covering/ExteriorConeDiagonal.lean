module

public import ExteriorConeRegions
public import ExteriorConeRight
public import ExteriorConePositive
import all ExteriorSlope

public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set ConeTransfer Slope
open scoped Classical

variable {s : Strip} {n : ℕ} {K t T : ℝ}

private lemma reference_test (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) :
    Reference s bias (reference n K t) :=
  (Roots.result hs ht ht₀ he).ref (by norm_num [bias_exact,nano]) (by norm_num [bias_exact,nano])

theorem shift_bounds (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : C16.Bounds s n K) :
    let p := (profile hs).complete hs
    |p.hShift n K (centerPrice s n K) (reference n K t)| ≤
      (if s = .first then 0.0000004 else 0.0000005) ∧
    |p.cShift n K (centerPrice s n K) (reference n K t)| ≤
      (if s = .first then 0.000001 else 0.0000012) := by
  obtain ⟨hh,hc⟩ := corrections hs (Axis.mass hs) (reference_test hs ht ht₀ he)
    (Diagonal.residuals hs hb.first hb.second hb.third) (Axis.extend_test hs)
  refine ⟨hh.trans ?_,hc.trans ?_⟩ <;> cases s <;> norm_num [row,nano]

private lemma excess_bound (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) :
    |excess n K T| ≤ 4 := by
  obtain ⟨hx₀,hx⟩ := axis_band hs hT
  have hz := ratio_mem (by linarith [hs.1]) hx hx₀
  have hr : |N n K T/M n K T| ≤ 1 := (abs_of_nonneg hz.1).le.trans hz.2
  have hn : 1 ≤ (n:ℝ) := by linarith [hs.1]
  have hd : |1-1/(n:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hn)).mpr hn))]
    exact sub_le_self _ (by positivity)
  rw [excess,mul_div_assoc]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hT.1,abs_mul]
  exact (add_le_add (mul_le_mul hT.2 hr (abs_nonneg _) zero_le_one)
    (mul_le_mul hd ((Axis.extend_test hs).lBound.val T hT) (abs_nonneg _) zero_le_one)).trans
      (by norm_num)

private lemma corrected_bounds {c z : ℝ} (hs : s.Covers n K) (p : Profile)
    (hr : Reference s bias z)
    (h : Residuals s n K bias (Kernel.F n K c p.H) p.g (Kernel.j n K p.C p.b))
    (hw : Response s (excess n K) p.d (column n K)) (hT : T ∈ Icc (0:ℝ) 1) :
    let φ := corrected hs p c z
    φ.F T ≤ 1.00001 ∧ |φ.g T| ≤ 0.00001 ∧ |φ.j T| ≤ 0.005 := by
  have hm := Axis.mass hs
  obtain ⟨hh,hc⟩ := corrections hs hm hr h hw
  have h₀ : 0 ≤ (row s).δH*nano := (abs_nonneg _).trans hh
  have hnum : 1.000002 + (row s).e*nano + (row s).δH*nano*4 ≤ 1.00001 ∧
      (row s).g*nano + (row s).δH*nano*(row s).D + (row s).δC*nano ≤ 0.00001 := by
    cases s <;> norm_num [row,nano]
  refine ⟨?_,?_,(calibrate hs p hm hr h hw).2.2 T hT⟩
  · have hg : guide s bias T ≤ 1.000002 := by
      have hζ : (row s).ζ ∈ Icc (0:ℝ) 1 := by cases s <;> norm_num [row]
      have hd : (T-(row s).ζ)^2 ≤ 1 := by nlinarith [hT.1,hT.2,hζ.1,hζ.2]
      have hγ : (bias:ℝ) ≤ 0.000002 := by norm_num [bias_exact]
      unfold guide
      linarith only [mul_le_mul hγ hd (sq_nonneg _) (by norm_num)]
    have hf := (abs_le.mp ((residual_F hm h).val T hT)).2
    have hu : |p.hShift n K c z * excess n K T| ≤ (row s).δH*nano*4 := by
      rw [abs_mul]
      exact mul_le_mul hh (excess_bound hs hT) (abs_nonneg _) h₀
    unfold corrected
    rw [Kernel.fields_F hs c _ _ _ _ hT,Kernel.F,shift_H hs p.hH _ hT,← sub_sub]
    unfold Kernel.F at hf
    linarith only [hf,hg,(abs_le.mp hu).1,hnum.1]
  change |p.g T - p.hShift n K c z*p.d T - p.cShift n K c z| ≤ _
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((residual_g hs hm h).val T hT) ?_)) hc).trans hnum.2)
  rw [abs_mul]
  exact mul_le_mul hh (hw.dBound.val T hT) (abs_nonneg _) h₀

theorem diagonal_bounds (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : C16.Bounds s n K)
    (hT : T ∈ Icc (0:ℝ) 1) :
    (actual hs t).F T ≤ 1.00001 ∧ |(actual hs t).g T| ≤ 0.00001 ∧ |(actual hs t).j T| ≤ 0.005 :=
  corrected_bounds hs ((profile hs).complete hs) (reference_test hs ht ht₀ he)
    (Diagonal.residuals hs hb.first hb.second hb.third) (Axis.extend_test hs) hT

end SphericalCovering.AngularLoss.Exterior.C16.Cone

module

public import AngularRootRight

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set MeasureTheory Exterior Exterior.Diagonal ConeTransfer

variable {T x : ℝ}

private lemma mean_le (hx : x ∈ SignedTangent.band 46) {U : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ y : ℝ, 0 < y → U y ≤ a) : rayAverage 46 x U ≤ a := by
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  have hi : IntegrableOn (angularKernel 46 x) (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  rw [rayAverage,div_le_iff₀ hm]
  by_cases h : IntegrableOn (fun y => U y*angularKernel 46 x y) (Ioi 0)
  · rw [angularM,← integral_const_mul]
    apply integral_mono_ae h (hi.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hv : x^2 < (46:ℝ) := sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)
    apply mul_le_mul_of_nonneg_right (hu y hy)
    apply rpow_nonneg
    push_cast
    linarith only [sq_nonneg (x+y),hv]
  rw [integral_undef h]
  exact mul_nonneg ha hm.le

private lemma mean_abs (hx : x ∈ SignedTangent.band 46) {U : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ y : ℝ, 0 < y → |U y| ≤ a) : |rayAverage 46 x U| ≤ a := by
  refine abs_le.mpr ⟨neg_le.mp ?_,mean_le hx ha (fun y hy => (abs_le.mp (hu y hy)).2)⟩
  simpa only [rayAverage,neg_mul,integral_neg,neg_div] using
    mean_le hx ha (U := fun y => -U y) (fun y hy => neg_le.mpr (abs_le.mp (hu y hy)).1)

private lemma projection (ht : T ∈ Icc (0:ℝ) 1) (h : 3.5 ≤ x) :
    0 ≤ rayV 46 6.5 T x ∧ rayV 46 6.5 T x ≤ 2.55*x := by
  have hp : 0 ≤ x := by linarith
  have hr : √6.5 ≤ 2.55 := sqrt_le_iff.mpr (by norm_num)
  have he : rayV 46 6.5 T x = √6.5*x-(253/45)*T := by
    rw [rayV,mul_sub,← mul_assoc, mul_div_cancel₀ _ (by positivity : √6.5 ≠ 0)]
    norm_num [regularA]
  rw [he]
  have hl : 2.5 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  constructor <;> linarith only [ht.1,ht.2,mul_le_mul hl h (by norm_num) (sqrt_nonneg _),
    mul_le_mul_of_nonneg_right hr hp]

private lemma feasible (ht : T ∈ Icc (0:ℝ) 1) (h : 3.5 ≤ x) {y : ℝ} (hy : 0 < y) :
    rayS 46 6.5 T x y ∈ Icc (0:ℝ) 1 ∧ rayY 46 6.5 x y ∈ Icc (0:ℝ) 18 ∧
    rayV 46 6.5 T x * angularZ 46 x y ∈ Icc (0:ℝ) (2.55*x) := by
  have hp : 0 ≤ x := by linarith
  have hr : √6.5 ≤ x := (sqrt_le_iff.mpr (by norm_num : (0:ℝ) ≤ 3.5 ∧ (6.5:ℝ) ≤ 3.5^2)).trans h
  have hs := mul_le_mul_of_nonneg_right hr hy.le
  have hz : angularZ 46 x y ∈ Icc (0:ℝ) 1 := by
    unfold angularZ
    exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))⟩
  have hv := projection ht h
  have ht₀ := ht.1
  refine ⟨?_,?_,mul_nonneg hv.1 hz.1,(mul_le_of_le_one_right hv.1 hz.2).trans hv.2⟩
  · rw [rayS,rayY,mul_div_right_comm,← add_mul,angularZ,← div_eq_mul_inv]
    refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
    apply le_trans (add_le_add_left ht.2 _)
    apply le_sqrt_of_sq_le
    rw [add_sq,div_pow,mul_pow,sq_sqrt (by norm_num)]
    push_cast
    linarith only [hs,sq_nonneg y]
  rw [rayY,angularZ,← div_eq_mul_inv]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity)]
  push_cast
  linarith only [sq_nonneg y,mul_nonneg hp hy.le]

/-- In the positive tail the field bounds suffice pointwise: no
subdivision in the projected coordinate or knowledge of the root. -/
theorem positive {hr : Band.initial.Covers ((46:ℕ):ℝ) 6.5} (hb : proposal.Budgets 46 6.5)
    (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46) (h : 3.5 ≤ x) :
    Nonempty (proposal.RayBounds hr hb 0.75 T x) := by
  let φ := proposal.fields hr hb
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  have hp : 0 < x := by linarith
  have hf : 22*x ≤ tangentValue 46 (proposal.c 46) x := by
    apply le_of_mul_le_mul_left _ hm
    rw [tangent_exact (by norm_num) hx,proposal.scale (by norm_num),mul_comm]
    exact right_price hx h
  refine ⟨⟨x,17,18,2.55,7,hp,by norm_num,by norm_num,?_,right_weight hx h,?_,?_,
    by norm_num [Band.row],by norm_num [Band.row]⟩⟩
  · rw [DiagonalFields.rayP]
    apply le_sub_comm.mp
    apply mean_le hx (by linarith)
    intro y hy
    obtain ⟨hs,hy',hv⟩ := feasible ht h hy
    obtain ⟨hh,hc,_,_,_⟩ := field_bounds hs
    have hg := (abs_le.mp (φ.bg T ht)).2
    have hu := (φ.bf T ht).2
    unfold eps at hg hu ⊢
    dsimp only [φ] at hg hu
    dsimp only
    rw [show proposal.degree = 30 by rfl,sub_mul]
    linarith only [hf,h,hu,mul_le_mul hs.2 hh.2 (by linarith [hh.1]) zero_le_one,
      mul_nonneg hy'.1 (by linarith [hh.1] : 0 ≤ value 30 proposal.H (rayS 46 6.5 T x y)),
      (mul_le_mul_of_nonneg_left hc.2 hv.1).trans (mul_le_mul_of_nonneg_right hv.2 (by norm_num)),
      mul_le_mul hg hv.2 hv.1 (by norm_num)]
  · obtain ⟨hv,hv'⟩ := projection ht h
    obtain ⟨hn,hn'⟩ := C16.Cone.ratio_mem (n := 46) (by norm_num) hx hp.le
    have hn₀ := (le_div_iff₀ hm).mp hn
    rw [zero_mul] at hn₀
    rw [abs_of_nonneg (mul_nonneg hv hn₀)]
    exact mul_le_mul hv' ((div_le_one hm).mp hn') hn₀ (by positivity)
  rw [DiagonalFields.rayJ]
  apply mean_abs hx (by positivity)
  intro y hy
  obtain ⟨hs,hy',hv⟩ := feasible ht h hy
  obtain ⟨_,hc,hb',_,_⟩ := field_bounds hs
  have hj := φ.bj T ht
  unfold eps at hj
  have ha : |value 30 proposal.C (rayS 46 6.5 T x y)| ≤ 1.051 :=
    abs_le.mpr ⟨by linarith [hc.1],hc.2⟩
  have hu := abs_le.mp (show |rayY 46 6.5 x y * value 30 proposal.C (rayS 46 6.5 T x y)| ≤ 18*1.051 by
    rw [abs_mul,abs_of_nonneg hy'.1]; exact mul_le_mul hy'.2 ha (abs_nonneg _) (by norm_num))
  have hw := abs_le.mp (show |rayV 46 6.5 T x * angularZ 46 x y * value 30 proposal.C (rayS 46 6.5 T x y)| ≤ 2.55*x*1.051 by
    rw [abs_mul,abs_of_nonneg hv.1]; exact mul_le_mul hv.2 ha (abs_nonneg _) (by positivity))
  dsimp only [φ] at hj
  dsimp only [theta]
  rw [show proposal.degree = 30 by rfl]
  apply abs_le.mpr
  constructor <;> linarith only [h,hu.1,hu.2,hw.1,hw.2,hb'.1,hb'.2,abs_le.mp hj]

/-- The positive part of the cone is discharged at the closed endpoint.
The tests left to the middle and negative regions are strictly below it. -/
def BelowCut : Prop :=
  ∀ T ∈ Icc (0:ℝ) 1, ∀ x : ℝ, x < 3.5 → x^2 < 46 →
    T ≤ √6.5*x/46 + √((1-6.5/46)*(1-x^2/46)) → T ≤ 1-(√6.5-x)^2/(2*46) →
    x ≠ axis 46 6.5 T →
    0 ≤ proposal.D 46 6.5 T x ∧
    6.5 * angularN 46 x ^ 2 ≤ 500 * proposal.weight 46 6.5 0.75 x * proposal.D 46 6.5 T x ∧
    proposal.E 46 6.5 T x ^ 2 ≤ (18/100) * proposal.weight 46 6.5 0.75 x * proposal.D 46 6.5 T x

theorem inputs_below (hb : proposal.Budgets 46 6.5) (hc : BelowCut) :
    AngularInputs 46 6.5 .initial := by
  apply inputs hb
  intro T ht x hx h₁ h₂ hne
  rcases lt_or_ge x 3.5 with h|h
  · exact hc T ht x h hx h₁ h₂ hne
  have hx' : x ∈ SignedTangent.band 46 :=
    abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; exact hx))
  obtain ⟨b⟩ := positive (hr := by norm_num [Band.Covers,Band.row]) hb ht hx' h
  exact b.sound ht hx' hne

end SphericalCovering.AngularLoss.AngularRoot.Cell

module

public import ChartRay
public import ChartCentroid

@[expose] public section

/-! # Disintegration and diagonal moment identities in a spherical simplex

The angular law is carried by the positive coefficient orthant. A deleted
row is normalized before its exit cosine is evaluated; no positivity of
this cosine is required. -/
noncomputable section
namespace SphericalCovering.ChartIdent
open Module MeasureTheory Real Set Filter ChartConcentration
open AngularLoss hiding exitH
open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev D (B : Basis (Fin n) ℝ E) := chamberDeformation B 1 0
abbrev G (B : Basis (Fin n) ℝ E) := gram (D B) 1 0
abbrev W (B : Basis (Fin n) ℝ E) := angularW (D B) 1 0 1
abbrev ρ (B : Basis (Fin n) ℝ E) := AngularLoss.density (G B) 1

def law (B : Basis (Fin n) ℝ E) := (orthant (Fin n)).withDensity fun w => ENNReal.ofReal (ρ B w)
def a (B : Basis (Fin n) ℝ E) (w : Vec n) (i : Fin n) := W B w i / √(n:ℝ)
def c (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Vec n) := exitX (D B) 1 0 1 i w / √(n:ℝ)

variable (hn : 3 < n) (hs : Signed (SignedSurvival.matrix B) 1) (hu : ∀ i, ‖B i‖ = 1)

private lemma signed (hs : Signed (SignedSurvival.matrix B) 1) : Signed (G B) 1 := by
  rwa [SignedSurvival.matrix_eq B 1 0] at hs

lemma G_a (B : Basis (Fin n) ℝ E) (w : Vec n) (i : Fin n) :
    G B (a B w) i = G B (W B w) i / √(n:ℝ) := by
  have he : a B w = (√(n:ℝ))⁻¹ • W B w := by
    ext j; rw [a,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  unfold G D
  rw [he,chamber_gram,chamber_gram,map_smul,real_inner_smul_right,div_eq_inv_mul]

include hn hs in
theorem expect (f : Vec n → ℝ) :
    (∫ w, f w ∂law B) = ∫ w, f w * ρ B w ∂orthant (Fin n) := by
  have h := density_law (signed hs) (gram_continuous _ _ _) zero_lt_one (by simp; positivity) (D B)
  rw [law, integral_withDensity_eq_integral_toReal_smul h.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ρ,ENNReal.toReal_ofReal (h.pos _).le,smul_eq_mul,mul_comm]

include hn hs in
theorem prob : IsProbabilityMeasure (law B) := by
  have h := density_law (signed hs) (gram_continuous _ _ _) zero_lt_one (by simp; positivity) (D B)
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const,ρ,h.prob] using expect hn hs (fun _ => 1)

theorem ae_nonneg (B : Basis (Fin n) ℝ E) : ∀ᵐ w ∂law B, 0 ≤ w :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)

include hn hs hu in
theorem c_mem (i : Fin n) {w : Vec n} (hw : 0 ≤ w) : c B i w ∈ Ioo (-1:ℝ) 1 := by
  have hx := exitX_strict (signed hs) (chamber_symmetric B 1 0) (chamber_zero_diagonal hu (by norm_num))
    (by norm_num) zero_lt_one (chamber_quadratic_pos B 1 0) hw i
  rw [mem_Ioo,← abs_lt,c,abs_div,abs_of_nonneg (sqrt_nonneg _),div_lt_one (by positivity)]
  exact hx

/-- Bounded degree-zero observations, with bounds only needed on the orthant. -/
structure Good (f : Vec n → ℝ) : Prop where
  meas : Measurable f
  ray : ∀ (r : ℝ), 0 < r → ∀ w, f (r • w) = f w
  bound : ∃ C : ℝ, ∀ w : Vec n, 0 ≤ w → ‖f w‖ ≤ C

variable {f g : Vec n → ℝ}

lemma Good.sub (hf : Good f) (hg : Good g) : Good (fun w => f w-g w) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,fun _ hr _ => by rw [hf.ray _ hr,hg.ray _ hr],
    A+B,fun w hw => (norm_sub_le _ _).trans (add_le_add (hA w hw) (hB w hw))⟩

lemma Good.mul (hf : Good f) (hg : Good g) : Good (fun w => f w*g w) := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas,fun _ hr _ => by rw [hf.ray _ hr,hg.ray _ hr],A*B,?_⟩
  intro w hw
  rw [norm_mul]
  exact mul_le_mul (hA w hw) (hB w hw) (norm_nonneg _) ((norm_nonneg _).trans (hA w hw))

lemma Good.const (t : ℝ) : Good (n := n) (fun _ => t) :=
  ⟨measurable_const,fun _ _ _ => rfl,‖t‖,fun _ _ => le_rfl⟩

include hn hs in
lemma Good.integrable (hf : Good f) : Integrable f (law B) := by
  have := prob hn hs
  obtain ⟨C,hC⟩ := hf.bound
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable ((ae_nonneg B).mono hC)

include hn hs in
lemma Good.weighted (hf : Good f) : Integrable (fun w => f w * ρ B w) (orthant (Fin n)) := by
  have h := density_law (signed hs) (gram_continuous _ _ _) zero_lt_one (by simp; positivity) (D B)
  have hi := hf.integrable hn hs
  rw [law,integrable_withDensity_iff h.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ρ,ENNReal.toReal_ofReal (h.pos _).le] using hi

private lemma W_meas (B : Basis (Fin n) ℝ E) : Measurable (W B) :=
  (measurable_const.div (gramQuadratic_continuous _ _ _).sqrt.measurable).smul measurable_id

include hn hs in
lemma good_W {F : Vec n → ℝ} (hF : Continuous F) : Good (fun w => F (W B w)) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Vec n) (n:ℝ)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨hF.measurable.comp (W_meas B),fun _ hr _ => by rw [W,angularW_smul _ _ _ _ hr],C,?_⟩
  intro w hw
  apply hC
  rw [Metric.mem_closedBall,dist_zero_right]
  exact angularW_norm_le (signed hs) (by positivity) zero_lt_one hw

include hn hs in
lemma good_a (i : Fin n) : Good (fun w => a B w i) :=
  good_W hn hs ((continuous_apply i).div_const _)

include hn hs in
lemma good_Ga (i : Fin n) : Good (fun w => G B (a B w) i) := by
  simp only [G_a]
  exact good_W hn hs (((continuous_apply i).comp (gram_continuous _ _ _)).div_const _)

lemma c_ray (B : Basis (Fin n) ℝ E) (i : Fin n) (r : ℝ) (hr : 0 < r) (w : Vec n) :
    c B i (r • w) = c B i w := by
  rw [c,exitX,deleteCoord_smul,angularW_smul _ _ _ _ hr]
  rfl

lemma c_meas (B : Basis (Fin n) ℝ E) (i : Fin n) : Measurable (c B i) := by
  have hd : Measurable (deleteCoord i) := measurable_id.sub ((measurable_pi_apply i).smul measurable_const)
  exact ((((measurable_pi_apply i).comp ((gram_continuous _ _ _).measurable.comp
    ((W_meas B).comp hd))).div_const _).div_const _)

include hn hs hu in
theorem good_exit (i : Fin n) {F : ℝ → ℝ} (hm : Measurable F) (hf : ContinuousOn F (Ioo (-1:ℝ) 1)) :
    Good (fun w => F (c B i w)) := by
  let S : Set (Vec n) := Metric.sphere 0 1 ∩ (Ici 0 ∩ {w | w i = 0})
  have hk : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_Ici.inter (isClosed_eq (continuous_apply _) continuous_const))
  have hed (w : Vec n) (hw : w ∈ S) : deleteCoord i w = w := by
    simp [deleteCoord,show w i = 0 from hw.2.2]
  have hc : ContinuousOn (c B i) S := by
    have hq : ∀ w ∈ S, √(gramQuadratic (D B) 1 0 w) ≠ 0 := by
      intro w hw
      apply (sqrt_pos.mpr (chamber_quadratic_pos B 1 0 _ ?_)).ne'
      intro he
      have h := hw.1
      simp [he] at h
    have hw : ContinuousOn (W B) S :=
      (continuousOn_const.div (gramQuadratic_continuous _ _ _).sqrt.continuousOn hq).smul continuousOn_id
    have hg : ContinuousOn (fun w => G B (W B w) i / √(n:ℝ)) S :=
      (((continuous_apply i).comp (gram_continuous _ _ _)).comp_continuousOn hw).div_const _
    apply hg.congr
    intro w hw
    simp only [c,exitX,hed w hw,sqrt_one,div_one,G,W,D]
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hf.comp hc (fun _ hw => c_mem hn hs hu i hw.2.1))
  refine ⟨hm.comp (c_meas B i),fun _ hr _ => by rw [c_ray B i _ hr],max C ‖F 0‖,?_⟩
  intro w hw
  let v := deleteCoord i w
  have hv : 0 ≤ v := deleteCoord_nonneg i hw
  have hi : v i = 0 := by simp [v,deleteCoord_apply]
  have he : c B i w = c B i v := by
    rw [c,c,exitX,exitX,show deleteCoord i v = v by simp [deleteCoord,hi]]
  rw [he]
  by_cases hz : v = 0
  · simp only [hz,c,exitX,deleteCoord,Pi.zero_apply,zero_smul,sub_zero,angularW,smul_zero,
      gram,map_zero,mul_zero,add_zero,Finset.sum_const_zero,zero_div]
    exact le_max_right _ _
  have hp := norm_pos_iff.mpr hz
  have hv' : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,fun j => mul_nonneg (by positivity) (hv j),?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
    change (‖v‖⁻¹ • v) i = 0
    rw [Pi.smul_apply,smul_eq_mul,hi,mul_zero]
  rw [← c_ray B i _ (inv_pos.mpr hp)]
  exact le_max_of_le_left (hC _ hv')

private lemma I_cont (k : ℕ) : Continuous (exitI k) := by
  have hc : Continuous (fun v : ℝ => sin v^(k-1)) := by fun_prop
  apply Continuous.comp (g := fun r => ∫ v in (0:ℝ)..r, sin v^(k-1)) _ continuous_arccos
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt

theorem H_meas (k : ℕ) : Measurable (exitH k) :=
  ((continuous_sin.comp continuous_arccos).pow _).measurable.div
    (measurable_const.mul (I_cont k).measurable)

theorem H_cont {k : ℕ} (hk : 0 < k) : ContinuousOn (exitH k) (Ioo (-1:ℝ) 1) :=
  ((continuous_sin.comp continuous_arccos).pow _).continuousOn.div
    (continuous_const.mul (I_cont k)).continuousOn fun _ hc =>
      (mul_pos (by positivity) (exitI_pos k hc.2)).ne'

private lemma excess_cont (hn : 3 < n) :
    ContinuousOn (excess (exitH (n-1))) (Ioo (-1:ℝ) 1) :=
  ((H_cont (by omega : 0 < n-1)).sub continuousOn_id).div
    (continuousOn_const.sub (continuousOn_id.pow 2)) (fun _ hc => by nlinarith [hc.1,hc.2])

section
include hn hs hu

lemma good_h (i : Fin n) : Good (fun w => exitH (n-1) (c B i w)) :=
  good_exit hn hs hu i (H_meas _) (H_cont (by omega))

lemma good_H (i : Fin n) : Good (fun w => exitH n (c B i w)) :=
  good_exit hn hs hu i (H_meas _) (H_cont (by omega))

lemma good_psi (i : Fin n) : Good (fun w => exitPsi n (c B i w)) :=
  good_exit hn hs hu i (measurable_const.div (I_cont _).measurable)
    (continuousOn_const.div (I_cont _).continuousOn (fun _ hc => (exitI_pos _ hc.2).ne'))

lemma good_ell (i : Fin n) : Good (fun w => exitEll n (c B i w)) := by
  apply good_exit hn hs hu i
  · unfold exitEll
    have := H_meas n
    have := H_meas (n-1)
    fun_prop
  exact (H_cont (by omega : 0 < n-1)).mul (continuousOn_const.sub
    ((continuousOn_const.mul continuousOn_id).div (H_cont (by omega : 0 < n))
      (fun _ hc => (Ray.H_pos (by omega) hc).ne')))

lemma good_L (i : Fin n) : Good (fun w => exitL n (c B i w)) := by
  apply good_exit hn hs hu i
  · unfold exitL excess
    have := H_meas n
    have := H_meas (n-1)
    fun_prop
  exact ((H_cont (by omega : 0 < n)).mul (excess_cont hn)).div
    (H_cont (by omega : 0 < n-1)) (fun _ hc => (Ray.H_pos (by omega) hc).ne')

lemma good_kappaOne (i : Fin n) : Good (fun w => kappaOne n (c B i w)) := by
  apply good_exit hn hs hu i
  · unfold kappaOne excess
    have := H_meas n
    have := H_meas (n-1)
    fun_prop
  exact continuousOn_const.sub ((H_cont (by omega : 0 < n)).mul (excess_cont hn))

lemma good_kappaTwo (i : Fin n) : Good (fun w => kappaTwo n (c B i w)) :=
  (Good.const _).sub ((good_H hn hs hu i).mul (good_ell hn hs hu i))

end

/-! ## Chamber disintegration -/

def point (B : Basis (Fin n) ℝ E) (i : Fin n) (v : Vec n) (s : ℝ) :=
  Function.update v i (rayScale (D B) 1 0 1 v * (√(n:ℝ)*s))

lemma c_point (B : Basis (Fin n) ℝ E) (i : Fin n) (v : Vec n) (s : ℝ) :
    c B i (point B i v s) = c B i v := by
  have h : deleteCoord i (point B i v s) = deleteCoord i v := by
    ext j; by_cases hj : j = i <;> simp [deleteCoord_apply,hj,point]
  simp only [c,exitX,h]

include hn hu in
theorem point_coordinates (i : Fin n) {v : Vec n} (hv : v i = 0) (hne : v ≠ 0)
    {s : ℝ} (hsp : 0 < s) :
    a B (point B i v s) i = Ray.A (c B i v) s ∧
    G B (a B (point B i v s)) i = Ray.X (c B i v) s ∧
    ∀ j ≠ i, a B (point B i v s) j = a B v j * Ray.Z (c B i v) s := by
  have hp : 0 < (n:ℝ) := by positivity
  have hq := chamber_quadratic_pos B 1 0 v hne
  have hr := sqrt_pos.mpr hp
  have hx : exitX (D B) 1 0 1 i v = √(n:ℝ)*c B i v := (mul_div_cancel₀ _ hr.ne').symm
  obtain ⟨hw,hg⟩ := ray_angular_coordinates (chamber_symmetric B 1 0)
    (chamber_zero_diagonal hu (by norm_num)) (by norm_num) zero_lt_one i hv hq (√(n:ℝ)*s)
  change W B (point B i v s) i = √(1:ℝ)*(√(n:ℝ)*s)*angularZ n (exitX (D B) 1 0 1 i v) _ at hw
  change G B (W B (point B i v s)) i = √(1:ℝ)*(exitX (D B) 1 0 1 i v+√(n:ℝ)*s)*
    angularZ n (exitX (D B) 1 0 1 i v) _ at hg
  rw [hx,Ray.z_scale hp,sqrt_one,one_mul] at hw hg
  refine ⟨?_,?_,?_⟩
  · rw [a,hw,Ray.A]; field_simp
  · rw [G_a,hg,Ray.X,← mul_add]; field_simp
  intro j hj
  let u := point B i v s
  let b := √(n:ℝ)/√(gramQuadratic (D B) 1 0 u)
  have he : b*rayScale (D B) 1 0 1 v = Ray.Z (c B i v) s := by
    apply mul_right_cancel₀ (mul_pos hr hsp).ne'
    rw [mul_assoc,mul_comm (Ray.Z _ _),← hw]
    simp [W,angularW,point,b,u]
  have he' : W B u j = W B v j * Ray.Z (c B i v) s := by
    have hb := sqrt_pos.mpr hq
    rw [← he]
    simp only [W,angularW,b,u,Pi.smul_apply,smul_eq_mul,mul_one,rayScale,sqrt_one]
    rw [show point B i v s j = v j from Function.update_of_ne hj _ _]
    field_simp
  change W B u j/√(n:ℝ) = _
  rw [he',a]
  ring

include hn hs hu in
theorem disintegrate (i : Fin n) (hf : Good f) (hg : Good g)
    (h : ∀ v : Vec n, 0 ≤ v → v i = 0 → v ≠ 0 →
      Ray.price n (c B i v) (fun s => f (point B i v s)) =
      Ray.price n (c B i v) (fun s => g (point B i v s))) :
    (∫ w, f w ∂law B) = ∫ w, g w ∂law B := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm := signed hs
  obtain ⟨hi,he⟩ := homogeneous_gaussian_integral hm hp zero_lt_one hf.ray (hf.weighted hn hs)
  obtain ⟨hj,he'⟩ := homogeneous_gaussian_integral hm hp zero_lt_one hg.ray (hg.weighted hn hs)
  rw [expect hn hs,expect hn hs]
  have hmass := AngularLoss.mass_pos hm (gram_continuous _ _ _) zero_lt_one (by simpa using hp)
  apply mul_left_cancel₀ (show AngularLoss.mass (G B) 1 / √(1:ℝ)^n ≠ 0 by positivity)
  rw [← he,← he']
  obtain _ | _ | m := n
  · omega
  · omega
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji.symm
  let i := j.succAbove k
  have hr := chamber_symmetric B 1 0
  have hz := chamber_zero_diagonal hu (by norm_num : (1:ℝ)+0 = 1)
  have hd := chamber_quadratic_pos B 1 0
  have hc {F : Vec (m+2) → ℝ} (hF : Good F)
      (hint : IntegrableOn (fun x => F x * SphericalCovering.density (gramQuadratic (D B) 1 0) x)
        (positiveCone (m+2))) :=
    (conditional_ray_integral hr hz (by norm_num) zero_lt_one hd j k
      (s := Ioi 0) measurableSet_Ioi (fun _ hp _ => mul_pos_iff_of_pos_left hp)
      hF.meas hF.ray (by rwa [raySection_Ioi])).2
  rw [← raySection_Ioi i]
  refine (hc hf hi).trans (Eq.trans ?_ (hc hg hj).symm)
  apply integral_congr_ae
  filter_upwards with z
  let v := deletedChart j k z
  have hv : v i = 0 := by simp [v,i,deletedChart]
  have hne : v ≠ 0 := by intro heq; simpa [v,deletedChart] using congrFun heq j
  dsimp only [rayMarginal]
  split
  · rename_i hfreed
    have hv₀ : 0 ≤ v := by
      intro l
      by_cases hl : l = i
      · rw [hl,hv]; exact le_rfl
      exact (hfreed l hl).le
    have hcos := c_mem hn hs hu i hv₀
    have hx : exitX (D B) 1 0 1 i v = √((m+2:ℕ):ℝ)*c B i v :=
      (mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne').symm
    congr 1
    change (∫ y in Ioi (0:ℝ), f (Function.update v i (rayScale (D B) 1 0 1 v * y)) *
      angularKernel (m+2) (exitX (D B) 1 0 1 i v) y) = _
    rw [hx,Ray.scale hp hcos]
    rw [Ray.scale hp hcos]
    exact congrArg (√((m+2:ℕ):ℝ)*·) (h v hv₀ hv hne)
  rfl

private lemma price_eq {F H : ℝ → ℝ} {d : ℝ} (h : ∀ s : ℝ, 0 < s → F s = H s) :
    Ray.price n d F = Ray.price n d H := by
  unfold Ray.price
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => by rw [h s hs])

include hn hs hu in
theorem exit_moment (i : Fin n) (hf : Good f) {F : ℝ → ℝ} (hF : Good (fun w => F (c B i w)))
    (h : ∀ v : Vec n, 0 ≤ v → v i = 0 → v ≠ 0 →
      Ray.price n (c B i v) (fun s => f (point B i v s)) = Ray.mass n (c B i v)*F (c B i v)) :
    (∫ w, f w ∂law B) = ∫ w, F (c B i w) ∂law B := by
  apply disintegrate hn hs hu i hf hF
  intro v hv hi hne
  rw [h v hv hi hne]
  simp only [c_point,Ray.price,integral_mul_const,Ray.mass,mul_comm (F _)]

include hn hs in
theorem mean_a (i : Fin n) :
    (∫ w, a B w i ∂law B) = ChartCentroid.mean B i := by
  rw [expect hn hs,ChartCentroid.mean,← ChartCentroid.angularMean_eq B 1 0]
  simp only [a,div_mul_eq_mul_div,integral_div]
  rfl

include hn hs in
theorem mean_Ga (i : Fin n) :
    (∫ w, G B (a B w) i ∂law B) = ⟪B i,B.equivFun.symm (ChartCentroid.mean B)⟫ := by
  have he (v : Vec n) : G B v i = ∑ j, v j * ⟪B i,B j⟫ := by
    unfold G D
    rw [chamber_gram,Basis.equivFun_symm_apply,inner_sum]
    exact Finset.sum_congr rfl fun _ _ => real_inner_smul_right _ _ _
  rw [← chamber_gram B 1 0]
  change _ = G B (ChartCentroid.mean B) i
  simp only [he]
  rw [integral_finsetSum _ (fun j _ => ((good_a hn hs j).integrable hn hs).mul_const _)]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_mul_const,mean_a hn hs]

section
include hn hs hu

theorem mean_ell (i : Fin n) :
    (∫ w, exitEll n (c B i w) ∂law B) = ChartCentroid.mean B i := by
  rw [← mean_a hn hs]
  symm
  apply exit_moment hn hs hu i (good_a hn hs i) (good_ell hn hs hu i)
  intro v hv hi hne
  exact (price_eq (fun _ hp => (point_coordinates hn hu i hi hne hp).1)).trans
    (Ray.firstA hn (c_mem hn hs hu i hv))

theorem mean_h (i : Fin n) :
    (∫ w, exitH (n-1) (c B i w) ∂law B) = ⟪B i,B.equivFun.symm (ChartCentroid.mean B)⟫ := by
  rw [← mean_Ga hn hs]
  symm
  apply exit_moment hn hs hu i (good_Ga hn hs i) (good_h hn hs hu i)
  intro v hv hi hne
  exact (price_eq (fun _ hp => (point_coordinates hn hu i hi hne hp).2.1)).trans
    (Ray.firstX hn (c_mem hn hs hu i hv))

omit hn hs hu in
lemma form_eq (B : Basis (Fin n) ℝ E) : gramQuadratic (D B) 1 0 = basisForm B := by
  funext w
  simp only [D,gramQuadratic,chamber_gram,basisForm,← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
  rw [sum_inner]
  simp only [real_inner_smul_left]

open SignedTangent in
private lemma psi_price (i : Fin n) (v : Vec n) (hv : 0 ≤ v) :
    let x := exitX (D B) 1 0 1 i v
    exitPsi n (c B i v) * angularM n x = ∫ y, angularKernel n x y := by
  intro x
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hc := c_mem hn hs hu i hv
  have he : √(n:ℝ)*c B i v = x := mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne'
  have hx := band_cos hp hc
  rw [he] at hx
  have hr := rad_pos hp hx
  have hx' : x^2 < (n:ℝ) := sub_pos.mp hr
  have hw := mul_pos (div_pos hr hp) (f_pos (m := (n:ℝ)-1) hp hx)
  apply mul_left_cancel₀ (show angularTailWeight n x ≠ 0 from hw.ne')
  rw [angularKernel_whole (by omega) hx',angular_tail_price hn' hx,
    mul_left_comm,angular_tail_mass hn' hx,← psi_cos hn hc,he,mul_neg_one,
    q_total hn,div_mul_cancel₀ _ (q_pos hp (by linarith : 2 < (n:ℝ)-1) hx).ne']

/-- The same law gives the price of the freed row. -/
theorem mean_psi (i : Fin n) :
    (∫ w, exitPsi n (c B i w) ∂law B) = rayMean (basisForm B) i := by
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  have hp : 0 < (n:ℝ) := by positivity
  have hm := signed hs
  have hi : Integrable (SphericalCovering.density (gramQuadratic (D B) 1 0)) := by
    rw [form_eq]; exact basis_integrable B
  have hh := density_law hm (gram_continuous _ _ _) zero_lt_one (by simpa using hp) (D B)
  have hg : (∫ w in positiveCone n, SphericalCovering.density (gramQuadratic (D B) 1 0) w) =
      mass (G B) 1 / √(1:ℝ)^n := by
    simpa only [one_mul,hh.prob,mul_one] using (homogeneous_gaussian_integral hm hp zero_lt_one
      (H := fun _ => 1) (fun _ _ _ => rfl) (by simpa only [one_mul] using hh.finite)).2
  have hc : 0 < mass (G B) 1 / √(1:ℝ)^n :=
    div_pos (mass_pos hm (gram_continuous _ _ _) zero_lt_one (by simpa using hp)) (by positivity)
  have hle (r : ℝ) : r*(∫ w, exitPsi n (c B i w) ∂law B) ≤ r*rayMean (basisForm B) i := by
    have hf := (Good.const r).mul (good_psi hn hs hu i)
    obtain ⟨hfi,hfe⟩ := homogeneous_gaussian_integral hm hp zero_lt_one hf.ray (hf.weighted hn hs)
    have h := conditional_ray_le (by omega : 1 < n) (chamber_symmetric B 1 0)
      (chamber_zero_diagonal hu (by norm_num)) (by norm_num) zero_lt_one
      (chamber_quadratic_pos B 1 0) hi i (c := r) hf.meas hf.ray hfi (by
        intro v hv hv₀ _
        have hv' : 0 ≤ v := by
          intro j
          by_cases hj : j = i
          · simp [hj,hv₀]
          exact (hv j hj).le
        have he (y : ℝ) : c B i (Function.update v i y) = c B i v := by
          have hd : deleteCoord i (Function.update v i y) = deleteCoord i v := by
            ext j; by_cases hj : j = i <;> simp [deleteCoord_apply,hj]
          simp only [c,exitX,hd]
        simp only [he]
        rw [integral_const_mul,mul_assoc,← psi_price hn hs hu i v hv']
        exact le_rfl)
    rw [hfe,← expect hn hs,integral_const_mul] at h
    rw [← form_eq B,rayMean,(rayRatio_integral (gramQuadratic_continuous _ _ _) hi i).2,
      hg,← mul_div_assoc,le_div_iff₀ hc,mul_comm]
    exact h
  linarith only [hle 1,hle (-1)]

theorem sum_psi :
    (∑ i, ∫ w, exitPsi n (c B i w) ∂law B) = price (basisForm B) := by
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  simp only [mean_psi hn hs hu]
  exact rayMean_sum ((form_eq B) ▸ gramQuadratic_continuous (D B) 1 0) (basis_integrable B)

/-- First identity in `chart:ident`, including its off-diagonal vanishing. -/
theorem ident_one (i j : Fin n) :
    (∫ w, (a B w i - exitL n (c B i w))*a B w j ∂law B) =
      if i = j then (∫ w, kappaOne n (c B i w) ∂law B) else 0 := by
  have hf := ((good_a hn hs i).sub (good_L hn hs hu i)).mul (good_a hn hs j)
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply exit_moment hn hs hu i hf (good_kappaOne hn hs hu i)
    intro v hv hi hne
    refine Eq.trans ?_ (Ray.diag_one hn (c_mem hn hs hu i hv))
    apply price_eq
    intro s hp
    rw [c_point,(point_coordinates hn hu i hi hne hp).1]
  rw [ite_eq_right hij,← show (∫ _w, (0:ℝ) ∂law B) = 0 by simp]
  apply disintegrate hn hs hu i hf (Good.const 0)
  intro v hv hi hne
  rw [show Ray.price n (c B i v) (fun _ => 0) = 0 by simp [Ray.price]]
  refine Eq.trans ?_ (Ray.off_one hn (c_mem hn hs hu i hv) (a B v j))
  apply price_eq
  intro s hp
  obtain ⟨ha,_,hj⟩ := point_coordinates hn hu i hi hne hp
  rw [c_point,ha,hj j (Ne.symm hij)]

/-- Second identity in `chart:ident`, with the same conditioning law. -/
theorem ident_two (i j : Fin n) :
    (∫ w, (G B (a B w) i - exitH n (c B i w))*a B w j ∂law B) =
      if i = j then (∫ w, kappaTwo n (c B i w) ∂law B) else 0 := by
  have hf := ((good_Ga hn hs i).sub (good_H hn hs hu i)).mul (good_a hn hs j)
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply exit_moment hn hs hu i hf (good_kappaTwo hn hs hu i)
    intro v hv hi hne
    refine Eq.trans ?_ (Ray.diag_two hn (c_mem hn hs hu i hv))
    apply price_eq
    intro s hp
    obtain ⟨ha,hg,_⟩ := point_coordinates hn hu i hi hne hp
    rw [c_point,hg,ha]
  rw [ite_eq_right hij,← show (∫ _w, (0:ℝ) ∂law B) = 0 by simp]
  apply disintegrate hn hs hu i hf (Good.const 0)
  intro v hv hi hne
  rw [show Ray.price n (c B i v) (fun _ => 0) = 0 by simp [Ray.price]]
  refine Eq.trans ?_ (Ray.off_two hn (c_mem hn hs hu i hv) (a B v j))
  apply price_eq
  intro s hp
  obtain ⟨_,hg,hj⟩ := point_coordinates hn hu i hi hne hp
  rw [c_point,hg,hj j (Ne.symm hij)]

end
end SphericalCovering.ChartIdent
end

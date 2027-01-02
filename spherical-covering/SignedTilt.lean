module

public import SignedCoupling
public import SignedHalfIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! # Reference-exit moments under decreasing exponential tilts

The reference row is concave in the common radial variable, starts at
zero and is bounded above. Each tested excess can therefore cross zero
only from below. A single integral under the reference exponential
controls all conditioning exits, even the singular tilt at zero. -/
noncomputable section
namespace SphericalCovering.SignedTilt
open MeasureTheory Real Set Filter SignedTangent SignedLoss SignedScore SignedCoupling
  SignedExponential
open scoped Topology

variable {n t x a K u l V r : ℝ} {p : Band} {g : ℝ → ℝ}

private lemma law_anti (hn : 3 < n) (hl : l ≤ (n-3)/(2*n)) (hx : x ∈ band n) :
    AntitoneOn (fun u => exp (l*u)*law n x u) (Ioo 0 n) := by
  have hp : 0 < n := by linarith
  let N := normalizer n x * n^((n-3)/2)
  have hN : 0 < N := by
    have hc := c_pos hn hx
    have hq := q_pos hp (by linarith : 2 < n-1) hx
    unfold N normalizer
    positivity
  have he (u : ℝ) (hu : u ∈ Ioo 0 n) : exp (l*u)*law n x u =
      N*(exp (l*u)*SignedCoupling.density n x u) := by
    have hv := sub_nonneg.mpr ((div_le_one hp).mpr hu.2.le)
    rw [law,kernel,show n-u = n*(1-u/n) by field_simp,
      show n-1-2 = n-3 by ring,mul_rpow hp.le hv,SignedCoupling.density,Z,c]
    unfold N
    ring
  intro u hu v hv huv
  simp only [he u hu,he v hv]
  exact mul_le_mul_of_nonneg_left (tilt_anti hn hl hx hu hv huv) hN.le

/-- The exponential certificate has no conditioning parameter. -/
def Check (n l V : ℝ) (g : ℝ → ℝ) :=
  (∫ u in Ioo (0:ℝ) n, (g u-V)*exp (-l*u)) ≤ 0

lemma check_int (n l V : ℝ) (hg : Continuous g) :
    IntegrableOn (fun u => (g u-V)*exp (-l*u)) (Ioo 0 n) :=
  (show Continuous (fun u => (g u-V)*exp (-l*u)) by fun_prop).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

/-- Transfer by separating the two signs with a constant tilt, without
any boundedness requirement for the tilt at `0`. -/
theorem transfer (hn : 3 < n) (hl : l ≤ (n-3)/(2*n)) (hx : x ∈ band n) (hx0 : 0 ≤ x)
    (hg : Continuous g) (h0 : g 0 < V)
    (hc : ∀ u ∈ Ioo (0:ℝ) n, ∀ v ∈ Ioo (0:ℝ) n, V < g u → g v < V → v ≤ u)
    (h : Check n l V g) : avg n x g ≤ V := by
  let W := fun u => exp (l*u)*law n x u
  have hp (u : ℝ) (hu : u ∈ Ioo (0:ℝ) n) : 0 < W u := mul_pos (exp_pos _) (law_pos hn hx hu)
  have ha : AntitoneOn W (Ioo 0 n) := law_anti hn hl hx
  by_cases hpos : ∃ u ∈ Ioo (0:ℝ) n, V < g u
  · let S := W '' {u | u ∈ Ioo (0:ℝ) n ∧ V < g u}
    have hne : S.Nonempty := by
      obtain ⟨u,hu,hgu⟩ := hpos
      exact ⟨_,⟨u,⟨hu,hgu⟩,rfl⟩⟩
    have ub (v : ℝ) (hv : v ∈ Ioo (0:ℝ) n) (hgv : g v < V) : W v ∈ upperBounds S := by
      rintro _ ⟨u,⟨hu,hgu⟩,rfl⟩
      exact ha hv hu (hc _ hu _ hv hgu hgv)
    have hb : BddAbove S := by
      have hmem : ∀ᶠ v in 𝓝[>] (0:ℝ), g v < V :=
        (hg.continuousAt.continuousWithinAt).eventually (gt_mem_nhds h0)
      have hv' : ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
      have hn' : ∀ᶠ v in 𝓝[>] (0:ℝ), v < n :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : (0:ℝ) < n))
      obtain ⟨v,hv,hvg,hvn⟩ := (hv'.and (hmem.and hn')).exists
      exact ⟨_,ub v ⟨hv,hvn⟩ hvg⟩
    have hs : 0 ≤ sSup S := by
      obtain ⟨u,hu,hgu⟩ := hpos
      exact (hp u hu).le.trans (le_csSup hb ⟨u,⟨hu,hgu⟩,rfl⟩)
    have he (u : ℝ) (hu : u ∈ Ioo 0 n) : (g u-V)*law n x u ≤
        sSup S*((g u-V)*exp (-l*u)) := by
      have hh : (g u-V)*W u ≤ (g u-V)*sSup S := by
        rcases lt_trichotomy (g u) V with hg'|hg'|hg'
        · exact mul_le_mul_of_nonpos_left (csSup_le hne (ub u hu hg')) (sub_nonpos.mpr hg'.le)
        · simp [hg']
        exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨u,⟨hu,hg'⟩,rfl⟩) (sub_nonneg.mpr hg'.le)
      unfold W at hh
      rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc]
      rw [le_div_iff₀ (exp_pos _)]
      linarith only [hh]
    have hi := setIntegral_mono_on (avg_int hn hx hx0 (hg.sub continuous_const))
      (Integrable.const_mul (check_int n l V hg) (sSup S)) measurableSet_Ioo he
    rw [integral_const_mul] at hi
    have hh : avg n x (fun u => g u-V) ≤ 0 := hi.trans (mul_nonpos_of_nonneg_of_nonpos hs h)
    rwa [avg_sub hn hx hx0 hg continuous_const,avg_const hn hx hx0,sub_nonpos] at hh
  push Not at hpos
  exact (avg_mono hn hx hx0 hg continuous_const hpos).trans_eq (avg_const hn hx hx0 _)

private lemma sqrt_ray {b q u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hb : 0 ≤ b)
    (hq : 0 ≤ b+q*v) : u*(√(b+q*v)-√b) ≤ v*(√(b+q*u)-√b) := by
  have hv := hu.trans_le huv
  have hp : 0 ≤ b+q*u := nonneg_of_mul_nonneg_left (by
    linarith only [mul_nonneg hu.le hq,mul_nonneg (sub_nonneg.mpr huv) hb]) hv
  have he : (u*√(b+q*v)+(v-u)*√b)^2 ≤ (v*√(b+q*u))^2 := by
    rw [add_sq,mul_pow,mul_pow,mul_pow,sq_sqrt hb,sq_sqrt hq,sq_sqrt hp]
    linarith only [mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr huv))
      (show 0 ≤ b+q*v+b-2*√(b+q*v)*√b by
        linarith only [sq_nonneg (√(b+q*v)-√b),sq_sqrt hb,sq_sqrt hq])]
  linarith only [le_of_sq_le_sq he (by positivity)]

private lemma ray (w : Data p n t K a) {v : ℝ} (hu : u ∈ Ioo (0:ℝ) n)
    (hv : v ∈ Ioo (0:ℝ) n) (huv : u ≤ v) : u*ref n t a v ≤ v*ref n t a u := by
  have hn : 0 < n := by linarith only [w.dim]
  have ht := w.t_pos
  have hc := c_pos w.dim_pos w.threshold
  have h1 := sqrt_ray hu.1 huv (sq_nonneg t)
    (add_nonneg (sq_nonneg t) (mul_nonneg hc.le hv.1.le))
  have h2 := sqrt_ray hu.1 huv zero_le_one (show 0 ≤ 1+(-1/n)*v by
    rw [show 1+(-1/n)*v = 1-v/n by ring]
    exact sub_nonneg.mpr ((div_le_one hn).mpr hv.2.le))
  rw [sqrt_one] at h2
  simp only [show ∀ y : ℝ, 1+(-1/n)*y = 1-y/n by intro y; ring] at h2
  unfold ref coupled Z
  rw [mul_left_comm u,mul_left_comm v]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  rw [sqrt_sq ht.le] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 w.range.1,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr w.range.2) ht.le)]

private lemma zero_ref (w : Data p n t K a) : ref n t a 0 = 0 := by
  simp only [ref,coupled,Z,mul_zero,add_zero,zero_div,sub_zero,sqrt_one,sqrt_sq w.t_pos.le]
  ring

private lemma crossing (w : Data p n t K a) {v : ℝ} (hu : u ∈ Ioo (0:ℝ) n)
    (hv : v ∈ Ioo (0:ℝ) n) (h : ref n t a u < 0) (h' : ref n t a u < ref n t a v) : v ≤ u := by
  by_contra! he
  linarith only [ray w hu hv he.le,mul_lt_mul_of_pos_left h' hu.1,
    mul_lt_mul_of_neg_right he h]

lemma moment (w : Data p n t K a) (hl : l ≤ (n-3)/(2*n)) (hr : 0 ≤ r)
    (h₁ : r^2 < V) (h₂ : (2.02-r)^2 < V)
    (h : Check n l V (fun u => (ref n t a u-r)^2))
    (hx : x ∈ band n) (hx0 : 0 ≤ x) : Moment n t a r V x := by
  refine transfer w.dim_pos hl hx hx0 (by have := ref_cont n t a; fun_prop)
    (by simpa only [zero_ref w,zero_sub,neg_sq] using h₁) ?_ h
  intro u hu v hv hgu hgv
  have hp : ref n t a u ≤ 2.02 := by
    apply (ref_upper w.dim_pos w.threshold w.t_pos hu w.angle_id w.angle_range).trans
    have hn : 0 < n := by linarith only [w.dim]
    have hs : 2/n ≤ 2/322 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) w.dim
    rw [div_le_iff₀ (by linarith only [hs] : 0 < 2*(1-2/n))]
    linarith only [hs,pow_le_pow_left₀ w.angle_range.1 w.angle_range.2 2]
  have hn : ref n t a u < 0 := by
    by_contra! h'
    rcases le_total (ref n t a u) r with he|he
    · nlinarith only [h₁,hgu,h',he]
    nlinarith only [h₂,hgu,he,hp]
  apply crossing w hu hv hn
  by_contra! h'
  nlinarith only [hgu,hgv,h',hn,hr]

lemma mean (w : Data p n t K a) (hl : l ≤ (n-3)/(2*n))
    (h : Check n l 0.41 (fun u => -ref n t a u))
    (hx : x ∈ band n) (hx0 : 0 ≤ x) : -0.41 ≤ avg n x (ref n t a) := by
  have he := transfer w.dim_pos hl hx hx0 (ref_cont n t a).neg
    (by simp [zero_ref w]; norm_num) (by
      intro u hu v hv hgu hgv
      simp only [Pi.neg_apply] at hgu hgv
      exact crossing w hu hv (by linarith) (by linarith)) h
  simp only [avg,Pi.neg_apply,neg_mul,integral_neg] at he
  unfold avg
  linarith

/-! ## Endpoint reduction in the angle -/

def row (n t θ : ℝ) := ref n t ((t^2 + θ*c n t)/n)

lemma row_eq (w : Data p n t K a) (hu : u ∈ Ioo (0:ℝ) n) (θ : ℝ) :
    row n t θ u = j n t u*u*(θ-D₂ n t θ u*u) := by
  have hn : 0 < n := by linarith only [w.dim]
  exact ref_eq w.dim_pos w.threshold w.t_pos hu (mul_div_cancel₀ _ hn.ne')

lemma row_ref (w : Data p n t K a) : row n t (theta n K t) = ref n t a := by
  have hn : 0 < n := by linarith only [w.dim]
  rw [row,← w.angle_id,mul_div_cancel_left₀ _ hn.ne']

private lemma interpolate {g₁ g₂ : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hg : Continuous g) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : ∀ u ∈ Ioo (0:ℝ) n, g u ≤ b*g₁ u+(1-b)*g₂ u)
    (h₁ : Check n l V g₁) (h₂ : Check n l V g₂) : Check n l V g := by
  have hA := Integrable.const_mul (check_int n l V hg₁) b
  have hB := Integrable.const_mul (check_int n l V hg₂) (1-b)
  apply (setIntegral_mono_on (check_int n l V hg) (hA.add hB) measurableSet_Ioo ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hA hB,integral_const_mul,integral_const_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb.1 h₁)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) h₂)
  intro u hu
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_right (h u hu) (exp_pos (-l*u)).le]

theorem endpoints (w : Data p n t K a) {b : ℝ} (hb : b < 2) (hθ : b ≤ theta n K t)
    (h₁ : Check n l V (fun u => (row n t b u-r)^2))
    (h₂ : Check n l V (fun u => (row n t 2 u-r)^2)) :
    Check n l V (fun u => (ref n t a u-r)^2) := by
  let z := (2-theta n K t)/(2-b)
  have hd : 0 < 2-b := by linarith
  have hz : z ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr w.angle_range.2) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have hc (d : ℝ) : Continuous (row n t d) := ref_cont _ _ _
  rw [← row_ref w]
  refine interpolate hz (by fun_prop) (by fun_prop) (by fun_prop) ?_ h₁ h₂
  intro u hu
  have he : row n t (theta n K t) u = z*row n t b u + (1-z)*row n t 2 u := by
    rw [row_eq w hu,row_eq w hu,row_eq w hu]
    unfold D₂ z
    field_simp
    ring
  rw [he]
  linarith only [mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    (sq_nonneg (row n t b u-row n t 2 u))]

/-! ## Explicit tail integrals -/

private lemma decay (hl : 0 < l) (m : ℕ) :
    Tendsto (fun x => x^m * exp (-l*x)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop hl)).div_const (l^m)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [Function.comp_apply,id_eq,mul_pow,neg_mul]
  field_simp

private lemma next_tail {b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) (m : ℕ)
    (hi : IntegrableOn (fun u => u^m*exp (-l*u)) (Ici b)) :
    IntegrableOn (fun u => u^(m+1)*exp (-l*u)) (Ici b) ∧
      (∫ u in Ici b, u^(m+1)*exp (-l*u)) =
      (b^(m+1)*exp (-l*b)+(m+1:ℝ)*(∫ u in Ici b, u^m*exp (-l*u)))/l := by
  let G := fun u : ℝ => u^(m+1)*exp (-l*u)
  let F := fun u : ℝ => u^m*exp (-l*u)
  let R := fun u => (m+1:ℝ)*F u-l*G u
  have hd (x) : HasDerivAt G (R x) x := by
    refine (((hasDerivAt_id' x).pow (m+1)).fun_mul
      ((hasDerivAt_id' x).const_mul (-l)).exp).congr_deriv ?_
    simp only [R,G,F,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.pow_apply]
    ring
  have ht : Tendsto G atTop (𝓝 0) := decay hl _
  have hc : IntegrableOn G (Ici b) := by
    apply IntegrableOn.mono_set _ (Ici_subset_Ici.mpr hb)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    simpa only [G,rpow_natCast,rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((m+1:ℕ):ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (m+1)]) zero_lt_one hl)
  have hr : IntegrableOn R (Ici b) := (hi.const_mul _).sub (hc.const_mul _)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b) (fun x _ => hd x)
    (hr.mono_set Ioi_subset_Ici_self) ht
  rw [← integral_Ici_eq_integral_Ioi] at he
  unfold R G F at he
  rw [integral_sub (hi.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul] at he
  refine ⟨hc,?_⟩
  rw [eq_div_iff hl.ne']
  linarith only [he]

def tail4 (l b : ℝ) :=
  ((l*b)^4+4*(l*b)^3+12*(l*b)^2+24*(l*b)+24)*exp (-l*b)/l^5

lemma fourth_tail {b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) :
    IntegrableOn (fun u => u^4*exp (-l*u)) (Ici b) ∧
      (∫ u in Ici b, u^4*exp (-l*u)) = tail4 l b := by
  obtain ⟨hi,he⟩ := third_tail hl b
  obtain ⟨hj,hj'⟩ := next_tail hl hb 3 hi
  refine ⟨hj,hj'.trans ?_⟩
  rw [he,tail4]
  norm_num
  field_simp
  ring

/-- Upper price under the *untruncated* exponential, used on subintervals
of the actual integration range. -/
def Charge (l : ℝ) (g : ℝ → ℝ) (C : ℝ) : Prop :=
  IntegrableOn (fun u => g u * exp (-l*u)) (Ici 0) ∧
  (∀ u ∈ Ici (0:ℝ), 0 ≤ g u) ∧
  (∫ u in Ici (0:ℝ), g u*exp (-l*u)) ≤ C/l

lemma Charge.add {g h : ℝ → ℝ} {C D : ℝ} (hg : Charge l g C) (hh : Charge l h D) :
    Charge l (fun u => g u + h u) (C+D) := by
  refine ⟨by simp only [add_mul]; exact hg.1.add hh.1,
    fun u hu => add_nonneg (hg.2.1 u hu) (hh.2.1 u hu),?_⟩
  simp only [add_mul,integral_add hg.1 hh.1,add_div]
  exact add_le_add hg.2.2 hh.2.2

lemma Charge.const {b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) : Charge l (fun _ => b) b := by
  obtain ⟨hi,he⟩ := zero_tail hl 0
  refine ⟨Integrable.const_mul hi b,fun _ _ => hb,?_⟩
  rw [integral_const_mul,he,mul_zero,exp_zero,← mul_div_assoc,mul_one]

lemma Charge.tail {b k C : ℝ} (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hi : IntegrableOn (fun u => g u*exp (-l*u)) (Ici b))
    (hp : ∀ u ∈ Ici b, 0 ≤ g u)
    (he : k*(∫ u in Ici b, g u*exp (-l*u)) ≤ C/l) :
    Charge l ((Ici b).indicator (fun u => k*g u)) C := by
  have hf : (fun u => (Ici b).indicator (fun u => k*g u) u*exp (-l*u)) =
      (Ici b).indicator (fun u => k*(g u*exp (-l*u))) := by
    funext u
    by_cases h : u ∈ Ici b <;> simp [h,mul_assoc]
  refine ⟨?_,fun u _ => ?_,?_⟩
  · rw [hf]
    exact ((integrable_indicator_iff measurableSet_Ici).mpr (Integrable.const_mul hi k)).integrableOn
  · by_cases h : u ∈ Ici b
    · rw [indicator_of_mem h]; exact mul_nonneg hk (hp _ h)
    rw [indicator_of_notMem h]
  rw [hf,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr (Ici_subset_Ici.mpr hb),
    integral_const_mul]
  exact he

private lemma mass {b d : ℝ} (hl : 0 < l) (hbd : b ≤ d) :
    (∫ u in Ioc b d, exp (-l*u)) = (exp (-l*b)-exp (-l*d))/l := by
  obtain ⟨hi,he⟩ := zero_tail hl b
  have hh := setIntegral_union (Ioc_disjoint_Ioi_same (a := b) (b := d))
    measurableSet_Ioi (hi.mono_set (fun _ h => h.1.le))
    (hi.mono_set ((Ioi_subset_Ioi hbd).trans Ioi_subset_Ici_self))
  rw [Ioc_union_Ioi_eq_Ioi hbd,← integral_Ici_eq_integral_Ioi,he,
    ← integral_Ici_eq_integral_Ioi,(zero_tail hl d).2] at hh
  rw [sub_div]
  linarith only [hh]

private lemma check_of_integral (hl : 0 < l) (hn : 0 < n) (hc : Continuous g)
    (h : (∫ u in Ioc (0:ℝ) n, g u*exp (-l*u)) ≤ V*(1-exp (-l*n))/l) : Check n l V g := by
  have hi : IntegrableOn (fun u => g u*exp (-l*u)) (Ioc 0 n) :=
    (show Continuous (fun u => g u*exp (-l*u)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj := (zero_tail hl 0).1.mono_set (show Ioc (0:ℝ) n ⊆ Ici 0 from fun _ h => h.1.le)
  unfold Check
  rw [← integral_Ioc_eq_integral_Ioo]
  simp only [sub_mul,integral_sub hi (Integrable.const_mul hj V),
    integral_const_mul,mass hl hn.le,mul_zero,exp_zero,sub_nonpos,← mul_div_assoc]
  exact h

lemma Charge.check {h : ℝ → ℝ} {C : ℝ} (hg : Charge l g C) (hl : 0 < l) (hn : 0 < n)
    (hc : Continuous h) (hle : ∀ u ∈ Ioo (0:ℝ) n, h u ≤ g u)
    (hprice : C ≤ V*(1-exp (-l*n))) : Check n l V h := by
  have hs : Ioo (0:ℝ) n ⊆ Ici (0:ℝ) := fun _ h => h.1.le
  have hh : IntegrableOn (fun u => h u*exp (-l*u)) (Ioo 0 n) :=
    (show Continuous (fun u => h u*exp (-l*u)) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht := setIntegral_mono_on hh (hg.1.mono_set hs) measurableSet_Ioo
    (fun u hu => mul_le_mul_of_nonneg_right (hle u hu) (exp_pos _).le)
  have hu := setIntegral_mono_set hg.1 ((ae_restrict_mem measurableSet_Ici).mono
    fun u hu => mul_nonneg (hg.2.1 u hu) (exp_pos _).le) (Eventually.of_forall hs)
  apply check_of_integral hl hn hc
  rw [integral_Ioc_eq_integral_Ioo]
  exact ht.trans (hu.trans (hg.2.2.trans (div_le_div_of_nonneg_right hprice hl.le)))

private lemma ramp {b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) :
    IntegrableOn (fun u => (u*(u-b))*exp (-l*u)) (Ici b) ∧
    (∫ u in Ici b, (u*(u-b))*exp (-l*u)) = exp (-l*b)*(2/l^2+b/l)/l := by
  have hz := zero_tail hl b
  have h0 : IntegrableOn (fun u => u^0*exp (-l*u)) (Ici b) := by simpa using hz.1
  obtain ⟨hi,he⟩ := next_tail hl hb 0 h0
  obtain ⟨hi₂,he₂⟩ := second_tail hl b
  have h (u : ℝ) : (u*(u-b))*exp (-l*u) = u^2*exp (-l*u)-b*(u^1*exp (-l*u)) := by ring
  simp only [h]
  refine ⟨hi₂.sub (hi.const_mul b),?_⟩
  rw [integral_sub hi₂ (hi.const_mul _),integral_const_mul,he₂,he]
  simp only [pow_zero,one_mul,hz.2]
  norm_num
  field_simp
  ring

private lemma ramp_sq {b : ℝ} (hl : 0 < l) (hb : 0 ≤ b) :
    IntegrableOn (fun u => (u*(u-b))^2*exp (-l*u)) (Ici b) ∧
    (∫ u in Ici b, (u*(u-b))^2*exp (-l*u)) =
      exp (-l*b)*(24/l^4+12*b/l^3+2*b^2/l^2)/l := by
  obtain ⟨hi₂,he₂⟩ := second_tail hl b
  obtain ⟨hi₃,he₃⟩ := third_tail hl b
  obtain ⟨hi₄,he₄⟩ := fourth_tail hl hb
  have h (u : ℝ) : (u*(u-b))^2*exp (-l*u) = u^4*exp (-l*u)-2*b*(u^3*exp (-l*u))+
      b^2*(u^2*exp (-l*u)) := by ring
  simp only [h]
  refine ⟨(hi₄.sub (hi₃.const_mul _)).add (hi₂.const_mul _),?_⟩
  have hint : IntegrableOn (fun u => u^4*exp (-l*u)-2*b*(u^3*exp (-l*u))) (Ici b) :=
    hi₄.sub (hi₃.const_mul _)
  rw [integral_add hint (hi₂.const_mul _),
    integral_sub hi₄ (hi₃.const_mul _),integral_const_mul,integral_const_mul,he₄,he₃,he₂,tail4]
  field_simp
  ring

/-! ## Large range: explicit endpoint inequalities -/

private def bigTail := (Ici (40:ℝ)).indicator (fun u => (1/4:ℝ)*u^4)
private def bigRamp (b : ℝ) := (Ici b).indicator (fun u => 0.265/2*(u*(u-b)))

private lemma exp_small : exp (-0.496*(0.83/0.265)) ≤ 0.212 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.496*(0.83/0.265)) 7
  rw [neg_mul,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
  exact le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial]) h

private lemma exp_big : exp (-0.496*(2/0.265)) ≤ 0.024 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.496/0.265) 7
  rw [show -0.496*(2/0.265) = -((0.496/0.265:ℝ)+(0.496/0.265)) by ring,
    exp_neg,exp_add,← sq,inv_le_comm₀ (by positivity) (by norm_num)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma exp_tail : exp (-0.496*40) ≤ 0.0000000026 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.984) 7
  rw [show (-0.496:ℝ)*40 = -((10:ℕ):ℝ)*1.984 by norm_num,neg_mul,exp_neg,exp_nat_mul,
    inv_le_comm₀ (by positivity) (by norm_num)]
  have he : 7.24 ≤ exp 1.984 := le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial]) h
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 10)

private lemma tail_price : Charge 0.496 bigTail 0.0021 := by
  obtain ⟨hi,he⟩ := fourth_tail (by norm_num : (0:ℝ) < 0.496) (by norm_num : (0:ℝ) ≤ 40)
  apply Charge.tail (by norm_num) (by norm_num) hi (fun _ _ => by positivity)
  rw [he,tail4]
  refine le_trans (b := 1/4*(((0.496*40)^4+4*(0.496*40)^3+12*(0.496*40)^2+
    24*(0.496*40)+24)*0.0000000026/0.496^5)) ?_ (by norm_num)
  gcongr
  exact exp_tail

private lemma ramp_price :
    Charge 0.496 (bigRamp (0.83/0.265)) 0.406 := by
  have hb : (0:ℝ) ≤ 0.83/0.265 := by norm_num
  obtain ⟨hi,he⟩ := ramp (by norm_num : (0:ℝ) < 0.496) hb
  apply Charge.tail hb (by norm_num) hi (fun _ hu => mul_nonneg (hb.trans hu) (sub_nonneg.mpr hu))
  rw [he]
  refine le_trans (b := 0.265/2*(0.212*(2/0.496^2+0.83/0.265/0.496)/0.496)) ?_ (by norm_num)
  gcongr
  exact exp_small

private lemma square_price {θ : ℝ} (hθ : θ = 0.83 ∨ θ = 2) :
    Charge 0.496 (fun u => bigRamp (θ/0.265) u ^ 2) (4.79 - (θ^2/(4*0.497))^2) := by
  have hb : (0:ℝ) ≤ θ/0.265 := by rcases hθ with rfl|rfl <;> norm_num
  have hp : (fun u => bigRamp (θ/0.265) u ^ 2) =
      (Ici (θ/0.265)).indicator (fun u => (0.265/2)^2 * (u*(u-θ/0.265))^2) := by
    ext u
    by_cases h : u ∈ Ici (θ/0.265) <;> simp [bigRamp,h,mul_pow]
  rw [hp]
  obtain ⟨hi,he⟩ := ramp_sq (by norm_num : (0:ℝ) < 0.496) hb
  apply Charge.tail hb (by norm_num) hi (fun _ _ => by positivity)
  rw [he]
  rcases hθ with rfl|rfl
  · have h := exp_small
    norm_num at h ⊢
    linarith only [h]
  · have h := exp_big
    norm_num at h ⊢
    linarith only [h]

private lemma j_half (w : Data p n t K a) (hu : u ∈ Ioo (0:ℝ) n) : j n t u ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
  have h := sqrt_le_sqrt (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (c_pos w.dim_pos w.threshold).le (sq_nonneg t)) hu.1.le) :
    (1:ℝ) ≤ 1+c n t/t^2*u)
  rw [sqrt_one] at h
  linarith only [h]

lemma row_range (w : Data p n t K a) (hu : u ∈ Ioo (0:ℝ) n) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 2) :
    -(u^2/2) ≤ row n t θ u ∧ row n t θ u ≤ θ^2/(2*(1-2/n)) := by
  have hn : 0 < n := by linarith only [w.dim]
  have hj : 0 ≤ j n t u := by unfold j; positivity
  have h₀ := hu.1
  have hv : v n u ≤ 1 := (div_le_one (by positivity : 0 < 1+√(1-u/n))).mpr
    (le_add_of_nonneg_right (sqrt_nonneg _))
  have hd := (D₂_bounds w.dim_pos w.threshold hu hθ).2.trans
    (pow_le_pow_left₀ (by unfold v; positivity) hv 2)
  constructor
  · rw [row_eq w hu]
    linarith only [mul_nonneg (mul_nonneg hj h₀.le) hθ.1,
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ j n t u*u^2),
      mul_le_mul_of_nonneg_right (j_half w hu) (sq_nonneg u)]
  exact ref_upper w.dim_pos w.threshold w.t_pos hu (mul_div_cancel₀ _ hn.ne') hθ

private lemma ramp_bound (w : Data p n t K a) (hn : 400 ≤ n) (hu : u ∈ Ioo (0:ℝ) n)
    (hu' : u ≤ 40) {b θ : ℝ} (hθ : 0.265*b ≤ θ) (ht : θ ∈ Icc (0:ℝ) 2) :
    -row n t θ u ≤ bigRamp b u := by
  have hp : 0 < n := by linarith
  have h₀ := hu.1
  have hj : 0 ≤ j n t u := by unfold j; positivity
  have hr : 0.948 ≤ √(1-u/n) := by
    have h : u/n ≤ 0.1 := by rw [div_le_iff₀ hp]; linarith
    exact le_sqrt_of_sq_le (by linarith)
  have hv : v n u ≤ 1/(1+0.948) := one_div_le_one_div_of_le (by norm_num)
    (add_le_add le_rfl hr)
  have hd : D₂ n t θ u ≤ 0.265 := (D₂_bounds w.dim_pos w.threshold hu ht).2.trans
    ((pow_le_pow_left₀ (by unfold v; positivity) hv 2).trans (by norm_num))
  rw [row_eq w hu,bigRamp]
  have h := mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_right hd h₀.le) hθ)
    (mul_nonneg hj h₀.le)
  by_cases hbu : u ∈ Ici b
  · rw [indicator_of_mem hbu]
    linarith only [h,mul_le_mul_of_nonneg_right (j_half w hu)
      (mul_nonneg h₀.le (sub_nonneg.mpr (show b ≤ u from hbu)))]
  rw [indicator_of_notMem hbu]
  have he : u ≤ b := le_of_not_ge hbu
  linarith only [h,mul_nonneg (mul_nonneg hj h₀.le) (sub_nonneg.mpr he)]

private lemma exp_n (hn : 400 ≤ n) : exp (-0.496*n) ≤ 0.00001 :=
  (exp_le_exp.mpr (by linarith : -0.496*n ≤ -0.496*40)).trans (exp_tail.trans (by norm_num))

private lemma large_square (w : Data p n t K a) (hn : 400 ≤ n) {θ : ℝ} (hθ : θ = 0.83 ∨ θ = 2) :
    Check n 0.496 4.8 (fun u => (row n t θ u-0)^2) := by
  have ht : θ ∈ Icc (0:ℝ) 2 := by rcases hθ with rfl|rfl <;> norm_num
  have hr : Continuous (row n t θ) := ref_cont _ _ _
  apply (((Charge.const (by norm_num : (0:ℝ) < 0.496)
    (sq_nonneg (θ^2/(4*0.497)))).add (square_price hθ)).add tail_price).check
    (by norm_num) (by linarith) (by fun_prop) _ (by linarith only [exp_n hn])
  intro u hu
  rw [sub_zero]
  obtain ⟨hl,hp⟩ := row_range w hu ht
  have hh : row n t θ u ≤ θ^2/(4*0.497) := by
    refine hp.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) ?_)
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) < 400) hn]
  rcases le_total 0 (row n t θ u) with he|he
  · exact (pow_le_pow_left₀ he hh 2).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (tail_price.2.1 _ hu.1.le)))
  rw [← neg_sq (row n t θ u)]
  rcases le_total u 40 with hx|hx
  · have h := ramp_bound (b := θ/0.265) w hn hu hx
      (mul_div_cancel₀ θ (by norm_num : (0.265:ℝ) ≠ 0)).le ht
    exact (pow_le_pow_left₀ (neg_nonneg.mpr he) h 2).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (tail_price.2.1 _ hu.1.le)))
  rw [bigTail,indicator_of_mem (show u ∈ Ici (40:ℝ) from hx)]
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact (pow_le_pow_left₀ (neg_nonneg.mpr he) (neg_le.mp hl) 2).trans_eq (by ring)

private lemma large_mean (w : Data p n t K a) (hn : 400 ≤ n) (hθ : 0.83 ≤ theta n K t) :
    Check n 0.496 0.41 (fun u => -ref n t a u) := by
  apply (ramp_price.add tail_price).check (by norm_num) (by linarith) (ref_cont n t a).neg _
    (by linarith only [exp_n hn])
  intro u hu
  rw [← row_ref w]
  rcases le_total u 40 with hx|hx
  · apply le_trans _ (le_add_of_nonneg_right (tail_price.2.1 _ hu.1.le))
    exact ramp_bound w hn hu hx (by linarith) w.angle_range
  apply le_trans _ (le_add_of_nonneg_left (ramp_price.2.1 _ hu.1.le))
  rw [bigTail,indicator_of_mem (show u ∈ Ici (40:ℝ) from hx)]
  have h₂ : 2 ≤ u^2 := by nlinarith
  simp only [Pi.neg_apply]
  linarith only [(row_range w hu w.angle_range).1,mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg u)]

lemma angle_lower (w : Data p n t K a) (hk : 6 ≤ K) (hkn : K < n) :
    0.83 ≤ theta n K t := by
  have hn : 0 < n := by linarith only [w.dim]
  have hm : 0 < n-1 := by linarith only [w.dim]
  have hk' : 0 < n-K := by linarith
  let k := (n-1)*K/(n-K)
  have hk₁ : 6 ≤ k := by
    rw [show k = _ from rfl,le_div_iff₀ hk']
    nlinarith only [hk,mul_le_mul_of_nonneg_left hk hn.le]
  have hkp : 0 < k := by linarith
  have ha : a = (k-1)/(n+k-1) := by
    rw [w.param,eq_div_iff (by linarith : n+k-1 ≠ 0)]
    unfold k
    field_simp
    ring
  have ht := (root_bounds w.dim_pos w.threshold (by linarith : 1 < K) hkn w.root
    (κ := k) rfl).2
  let b := (k-1)/k
  have hb : 0.83 ≤ b := (le_div_iff₀ hkp).mpr (by linarith)
  have hc : b ≤ 1 := (div_le_one hkp).mpr (by linarith)
  have hId : n*a-b-(1-b/n)*((k-1)^2/(k+k^2/n)) =
      (k-1)^2*(k*n-2*k-n+1)/(k^2*(n+k-1)*(n+k)) := by
    have hd : 0 < n+k-1 := by linarith
    rw [ha]
    unfold b
    field_simp
    ring
  have hnn : 0 ≤ n*a-b-(1-b/n)*((k-1)^2/(k+k^2/n)) := by
    rw [hId]
    have hd : 0 < n+k-1 := by linarith
    have hw : 0 ≤ k*n-2*k-n+1 := by nlinarith only [w.dim,hk₁]
    positivity
  have hp : 0 ≤ 1-b/n := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith))
  apply hb.trans
  apply le_of_mul_le_mul_right _ (c_pos w.dim_pos w.threshold)
  have h := w.angle_id
  unfold c at h ⊢
  have he := mul_le_mul_of_nonneg_left ht hp
  have hid : b*(1-t^2/n) = b + (1-b/n)*t^2 - t^2 := by ring
  rw [hid]
  linarith only [h,hnn,he]

theorem large_of_angle (w : Data p n t K a) (hr : p.r ≤ 1/400) (hθ : 0.83 ≤ theta n K t)
    (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    Moment n t a 0 4.8 x ∧ -0.41 ≤ avg n x (ref n t a) := by
  have hp : 0 < n := by linarith only [w.dim]
  have hn : 400 ≤ n := (one_div_le_one_div (by positivity) (by norm_num)).mp (w.rho.trans hr)
  have hl : 0.496 ≤ (n-3)/(2*n) := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨moment w hl le_rfl (by norm_num) (by norm_num) ?_ hx hx0,
    mean w hl (large_mean w hn hθ) hx hx0⟩
  exact endpoints w (by norm_num : (0.83:ℝ) < 2) hθ (large_square w hn (Or.inl rfl))
    (large_square w hn (Or.inr rfl))

theorem large (w : Data p n t K a) (hr : p.r ≤ 1/400) (hk : 6 ≤ K) (hkn : K < n)
    (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    Moment n t a 0 4.8 x ∧ -0.41 ≤ avg n x (ref n t a) :=
  large_of_angle w hr (angle_lower w hk hkn) hx hx0

/-! ## Finite range: terminal interval certificate -/

/-- Worst shifted square over a rectangular product. -/
def rectangle (a b x z : ℝ) :=
  max (max ((a*x-1)^2) ((b*x-1)^2)) (max ((a*z-1)^2) ((b*z-1)^2))

private lemma interval_square {a b u t : ℝ} (h : u ∈ Icc a b) :
    (u*t-1)^2 ≤ max ((a*t-1)^2) ((b*t-1)^2) := by
  have aux {x y : ℝ} (hx : x ≤ u*t) (hy : u*t ≤ y) :
      (u*t-1)^2 ≤ max ((x-1)^2) ((y-1)^2) := by
    rcases le_total (u*t) 1 with he|he
    · exact le_max_of_le_left (by nlinarith only [hx,he])
    exact le_max_of_le_right (by nlinarith only [hy,he])
  rcases le_total 0 t with hp|hp
  · exact aux (mul_le_mul_of_nonneg_right h.1 hp) (mul_le_mul_of_nonneg_right h.2 hp)
  rw [max_comm]
  exact aux (mul_le_mul_of_nonpos_right h.2 hp) (mul_le_mul_of_nonpos_right h.1 hp)

lemma rectangle_bound {a b x z s : ℝ} (h : u ∈ Icc a b) (hs : s ∈ Icc x z) :
    (u*s-1)^2 ≤ rectangle a b x z := by
  rw [mul_comm u]
  apply (interval_square hs).trans
  unfold rectangle
  rw [mul_comm x,mul_comm z]
  exact max_le_max (interval_square h) (interval_square h)

/-- `L,R` enclose `c/t²`; `α` bounds `t²/n` from above. -/
def cell (L R α θ x z : ℝ) :=
  let j₀ := 1/(1+√(1+R*z))
  let j₁ := 1/(1+√(1+max 0 L*x))
  let v₁ := 1/(1+√(1-z/200))
  let d₀ := 0.99*j₀/2
  let d₁ := ((1-α)*j₁+α*v₁)*v₁
  rectangle (j₀*x) (j₁*z) (θ-d₁*z) (θ-d₀*x)

variable {L R α θ z b : ℝ}

lemma cell_bound (w : Data p n t K a) (ht : θ ∈ Icc (0:ℝ) 2)
    (hℓ : c n t/t^2 ∈ Icc L R) (hα : t^2/n ≤ α) (hα' : α ≤ 1)
    (hx : 0 ≤ x) (hz : z ≤ 40) (hu : u ∈ Ioc x z) :
    (row n t θ u-1)^2 ≤ cell L R α θ x z := by
  have hn : 0 < n := by linarith only [w.dim]
  have hn' : 200 ≤ n := by linarith only [w.dim]
  have hc := c_pos w.dim_pos w.threshold
  have hr : 0 ≤ c n t/t^2 := div_nonneg hc.le (sq_nonneg t)
  have ht' : 0 ≤ t^2/n := by positivity
  have hu' : u ∈ Ioo (0:ℝ) n := ⟨hx.trans_lt hu.1,lt_of_le_of_lt hu.2 (by linarith)⟩
  have hz' := hu'.1.le.trans hu.2
  let j₀ := 1/(1+√(1+R*z))
  let j₁ := 1/(1+√(1+max 0 L*x))
  let v₁ := 1/(1+√(1-z/200))
  have j₀p : 0 ≤ j₀ := by unfold j₀; positivity
  have jp : 0 ≤ j n t u := by unfold j; positivity
  have hj₀ : j₀ ≤ j n t u := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul hℓ.2 hu.2 hu'.1.le (hr.trans hℓ.2))))
  have hj₁ : j n t u ≤ j₁ := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (sqrt_le_sqrt (add_le_add le_rfl
      (mul_le_mul (max_le hr hℓ.1) hu.1.le hx hr)))
  have hv : v n u ≤ v₁ := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (sqrt_le_sqrt (sub_le_sub_left
      ((div_le_div_of_nonneg_right hu.2 hn.le).trans
        (div_le_div_of_nonneg_left hz' (by norm_num) hn')) _))
  have hjv : j₁ ≤ v₁ := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add le_rfl (sqrt_le_sqrt ((sub_le_self _ (by positivity : 0 ≤ z/200)).trans
      (le_add_of_nonneg_right (by positivity))))
  have hd₀ : 0.99*j₀/2 ≤ D₂ n t θ u := by
    apply le_trans _ (D₂_bounds w.dim_pos w.threshold hu' ht).1
    have hs := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 200) hn'
    exact div_le_div_of_nonneg_right (mul_le_mul (by linarith only [hs]) hj₀ j₀p
      (by linarith only [hs])) (by norm_num)
  have hd₁ : D₂ n t θ u ≤ ((1-α)*j₁+α*v₁)*v₁ := by
    have hb : c n t*j n t u+(1-c n t)*v n u ≤ (1-α)*j₁+α*v₁ := by
      unfold c
      linarith only [mul_le_mul_of_nonneg_left hj₁ (sub_nonneg.mpr hα'),
        mul_le_mul_of_nonneg_left hv ht',mul_nonneg (sub_nonneg.mpr hα)
          (sub_nonneg.mpr (hj₁.trans hjv))]
    have hp : 0 ≤ c n t*j n t u+(1-c n t)*v n u := add_nonneg (mul_nonneg hc.le jp)
      (mul_nonneg (by unfold c; linarith) (by unfold v; positivity))
    have hvp : 0 ≤ v n u := by unfold v; positivity
    rw [D₂]
    exact mul_le_mul ((mul_le_of_le_one_left hp (sub_le_self _
      (div_nonneg ht.1 hn.le))).trans hb) hv hvp (hp.trans hb)
  rw [row_eq w hu']
  apply rectangle_bound (show j n t u*u ∈ Icc (j₀*x) (j₁*z) from
    ⟨mul_le_mul hj₀ hu.1.le hx jp,mul_le_mul hj₁ hu.2 hu'.1.le (jp.trans hj₁)⟩)
  exact ⟨sub_le_sub_left (mul_le_mul hd₁ hu.2 hu'.1.le
    (le_trans (by positivity : 0 ≤ 0.99*j₀/2) (hd₀.trans hd₁))) _,
    sub_le_sub_left (mul_le_mul hd₀ hu.1.le hx (le_trans (by positivity) hd₀)) _⟩

/-- The only finite sum needed for each auxiliary-band endpoint.
Here `0.011` of the budget is reserved for the tail and normalization. -/
def Grid (L R α θ : ℝ) : Prop :=
  let q := exp (-0.492/40)
  (1-q)*(∑ i ∈ Finset.range 1600, cell L R α θ (i/40) ((i+1)/40)*q^i) ≤ 1.939

private lemma on_grid (hl : 0 < l) (hg : Continuous g) (A : ℕ → ℝ)
    (h : ∀ i : ℕ, i < 1600 → ∀ u ∈ Ioc (i/40:ℝ) ((i+1)/40), g u ≤ A i)
    (m : ℕ) (hm : m ≤ 1600) :
    (∫ u in Ioc (0:ℝ) (m/40), g u*exp (-l*u)) ≤
    (1-exp (-l/40))*(∑ i ∈ Finset.range m, A i*exp (-l/40)^i)/l := by
  have hi (a b : ℝ) : IntegrableOn (fun u => g u*exp (-l*u)) (Ioc a b) :=
    (show Continuous (fun u => g u*exp (-l*u)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (m : ℕ) : exp (-l*(m/40)) = exp (-l/40)^m := by rw [← exp_nat_mul]; congr 1; ring
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : (m:ℝ)/40 ≤ (m+1)/40 := by linarith
    have h₂ : 0 ≤ (m:ℝ)/40 := by positivity
    have h₃ : IntegrableOn (fun u => exp (-l*u)) (Ioc (m/40:ℝ) ((m+1)/40)) :=
      (zero_tail hl (m/40)).1.mono_set (fun _ hu => hu.1.le)
    have hh := setIntegral_mono_on (hi _ _) (Integrable.const_mul h₃ (A m)) measurableSet_Ioc
      (fun u hu => mul_le_mul_of_nonneg_right (h m hm u hu) (exp_pos _).le)
    rw [integral_const_mul,mass hl h₁,he,← Nat.cast_add_one,he,pow_succ] at hh
    rw [Nat.cast_add_one,← Ioc_union_Ioc_eq_Ioc h₂ h₁,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _),
      Finset.sum_range_succ]
    rw [Nat.cast_add_one] at hh
    exact (add_le_add (ih (Nat.le_of_succ_le hm)) hh).trans_eq (by ring)

private lemma tail_cost : tail4 0.492 40 ≤ 0.0105/0.492 ∧ exp (-0.492*40) ≤ 0.0001 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.968) 8
  have he : 7.14 ≤ exp 1.968 := le_trans (by norm_num [Finset.sum_range_succ,Nat.factorial]) h
  have hp : exp (-0.492*40) ≤ 0.000000003 := by
    rw [show (-0.492:ℝ)*40 = -((10:ℕ):ℝ)*1.968 by norm_num,neg_mul,exp_neg,exp_nat_mul,
      inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 10)
  refine ⟨?_,hp.trans (by norm_num)⟩
  rw [tail4]
  norm_num at hp ⊢
  linarith only [hp]

lemma grid_check (w : Data p n t K a) (ht : θ ∈ Icc (0:ℝ) 2)
    (hℓ : c n t/t^2 ∈ Icc L R) (hα : t^2/n ≤ α) (hα' : α ≤ 1)
    (h : Grid L R α θ) : Check n 0.492 1.95 (fun u => (row n t θ u-1)^2) := by
  let g := fun u => (row n t θ u-1)^2
  have hn : 40 ≤ n := by linarith only [w.dim]
  have hl : (0:ℝ) < 0.492 := by norm_num
  have hr : Continuous (row n t θ) := ref_cont _ _ _
  have hg : Continuous g := by unfold g; fun_prop
  have hi (a b : ℝ) : IntegrableOn (fun u => g u*exp (-0.492*u)) (Ioc a b) :=
    (show Continuous (fun u => g u*exp (-0.492*u)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfirst : (∫ u in Ioc (0:ℝ) 40, g u*exp (-0.492*u)) ≤ 1.939/0.492 := by
    have he := on_grid hl hg (fun i => cell L R α θ (i/40) ((i+1)/40)) (by
      intro i hi u hu
      have hi' : (i:ℝ) < 1600 := by exact_mod_cast hi
      have hil : (i:ℝ)+1 ≤ 1600 := by exact_mod_cast hi
      exact cell_bound w ht hℓ hα hα' (by positivity) (by linarith) hu) 1600 le_rfl
    rw [show ((1600:ℕ):ℝ)/40 = 40 by norm_num] at he
    exact he.trans (div_le_div_of_nonneg_right h hl.le)
  have hlast : (∫ u in Ioc (40:ℝ) n, g u*exp (-0.492*u)) ≤ 0.0105/0.492 := by
    obtain ⟨hi₄,he₄⟩ := fourth_tail hl (by norm_num : (0:ℝ) ≤ 40)
    have hs : Ioo (40:ℝ) n ⊆ Ici 40 := fun _ hu => hu.1.le
    have hm := setIntegral_mono_set hi₄ (Eventually.of_forall (fun _ => by
      change 0 ≤ _^4*exp _
      positivity)) (Eventually.of_forall hs)
    rw [integral_Ioc_eq_integral_Ioo]
    refine le_trans ?_ (hm.trans (he₄.le.trans tail_cost.1))
    apply setIntegral_mono_on ((hi 40 n).mono_set Ioo_subset_Ioc_self) (hi₄.mono_set hs)
      measurableSet_Ioo
    intro u hu
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    obtain ⟨h₁,h₂⟩ := row_range w (show u ∈ Ioo (0:ℝ) n from
      ⟨lt_trans (by norm_num) hu.1,hu.2⟩) ht
    have hu₂ : 2 ≤ u^2 := by nlinarith [hu.1]
    have hh : θ^2/(2*(1-2/n)) ≤ 3 := by
      have h' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
        (by norm_num : (0:ℝ) < 40) hn
      rw [div_le_iff₀ (by linarith)]
      linarith only [h',pow_le_pow_left₀ ht.1 ht.2 2]
    unfold g
    rw [show u^4 = (u^2)^2 by ring]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (sq_nonneg u)]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
  apply check_of_integral hl (by linarith) hg
  rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 40) hn,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _)]
  have he := (exp_le_exp.mpr (by linarith : -0.492*n ≤ -0.492*40)).trans tail_cost.2
  refine (add_le_add hfirst hlast).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) hl.le

theorem finite (w : Data p n t K a) (hb : b ∈ Ico (0:ℝ) 2) (hθ : b ≤ theta n K t)
    (hℓ : c n t/t^2 ∈ Icc L R) (hα : t^2/n ≤ α) (hα' : α ≤ 1)
    (h₁ : Grid L R α b) (h₂ : Grid L R α 2) (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    Moment n t a 1 1.95 x := by
  have hn : 0 < n := by linarith only [w.dim]
  have hl : 0.492 ≤ (n-3)/(2*n) := by rw [le_div_iff₀ (by positivity)]; linarith only [w.dim]
  exact moment w hl zero_le_one (by norm_num) (by norm_num) (endpoints w hb.2 hθ
    (grid_check w ⟨hb.1,hb.2.le⟩ hℓ hα hα' h₁) (grid_check w (by norm_num) hℓ hα hα' h₂)) hx hx0

/-- Scalar input only: no expectations and no conditioning variable. -/
def Test (_w : Data p n t K a) (A B : ℝ) : Prop :=
  (A = 16 ∧ B = 5.6 ∧ p.r ≤ 1/400 ∧ 1.88^2 ≤ p.t₂ ∧ 6 ≤ K ∧ K < n) ∨
  (A = 11 ∧ B = 2.3 ∧ p.r ≤ 1/200 ∧ 4.49 ≤ p.t₂ ∧
    ∃ b L R α : ℝ, b ∈ Ico (0:ℝ) 2 ∧ b ≤ theta n K t ∧ c n t/t^2 ∈ Icc L R ∧
      t^2/n ≤ α ∧ α ≤ 1 ∧ Grid L R α b ∧ Grid L R α 2)

theorem Test.moments {w : Data p n t K a} {A B : ℝ} (h : Test w A B) :
    (A = 16 ∧ B = 5.6 ∧ p.r ≤ 1/400 ∧ 1.88^2 ≤ p.t₂ ∧
      ∀ y ∈ band n, 0 ≤ y → Moment n t a 0 4.8 y ∧ -0.41 ≤ avg n y (ref n t a)) ∨
    (A = 11 ∧ B = 2.3 ∧ p.r ≤ 1/200 ∧ 4.49 ≤ p.t₂ ∧
      ∀ y ∈ band n, 0 ≤ y → Moment n t a 1 1.95 y) := by
  rcases h with ⟨ha,hb,hr,ht,hk,hkn⟩ | ⟨ha,hb,hr,ht,b,L,R,α,hb',hθ,hℓ,hα,hα',h₁,h₂⟩
  · exact Or.inl ⟨ha,hb,hr,ht,fun _ => large w hr hk hkn⟩
  exact Or.inr ⟨ha,hb,hr,ht,fun _ => finite w hb' hθ hℓ hα hα' h₁ h₂⟩

end SphericalCovering.SignedTilt
end

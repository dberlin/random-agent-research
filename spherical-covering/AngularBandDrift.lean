module

public import AngularBandStability
public import AngularRootCut
import all AngularRootDiagonal
import all AngularRootCharge
import all AngularBandsPolynomial

/-! Stability of the initial divided angular fields on a nondegenerate parameter
interval. Only the undivided numerators are differentiated. The two varying
secants are pulled back to the same unit interval before taking differences. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Drift
open Real Set Filter Topology MeasureTheory Exterior Exterior.Diagonal AngularBands
open Exterior.C16.Cone (diffAt)

local notation "I" => Icc (0:ℝ) 1
local notation "J" => Icc (-3.5:ℝ) 3.5
local notation "A" => Icc (6:ℝ) 7
variable {K k T u x a b ε : ℝ}

private lemma covered (h : K ∈ A) : Band.initial.Covers ((46:ℕ):ℝ) K :=
  ⟨by norm_num [Band.row],by norm_num [Band.row],h⟩

private lemma inside (hx : x ∈ J) : x ∈ SignedTangent.band (↑(46:ℕ):ℝ) :=
  abs_lt.mp ((abs_le.mpr hx).trans_lt ((lt_sqrt (by norm_num)).mpr (by norm_num)))

private lemma origin_mono (hk : k ∈ A) (hK : K ∈ A) (h : k ≤ K) :
    expansion 46 k 0 0 30 proposal.H 0 1 ≤ expansion 46 K 0 0 30 proposal.H 0 1 := by
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  have hx := inside (x := 0) (by norm_num)
  let F (r : ℝ) (z : ℝ × ℝ) := z.1^0*z.2^1*value 30 proposal.H (S 46 r 0 z)
  have hc (r : ℝ) : Continuous (F r) := by
    unfold F S
    have := value_continuous 30 proposal.H
    fun_prop
  have hm : MonotoneOn (value 30 proposal.H) I := by
    have hd : Differentiable ℝ (value 30 proposal.H) := by unfold value; fun_prop
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn (fun z hz => (by norm_num : (0:ℝ) ≤ 0.637).trans
        (field_bounds (interior_subset hz)).2.2.2.1.1)
  rw [← expansion_exact hn hx,← expansion_exact hn hx]
  apply integral_mono_ae (Diagonal.integrable hn hx (hc k)) (Diagonal.integrable hn hx (hc K))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : (0:ℝ) < y := hy
  have hz : 0 ≤ y*angularZ 46 0 y := by unfold angularZ; positivity
  have mem (r : ℝ) (hr : r ∈ A) : √r/((46:ℕ):ℝ)*(y*angularZ 46 0 y) ∈ I := by
    refine ⟨by positivity,?_⟩
    rw [angularZ,← mul_assoc,← div_eq_mul_inv]
    apply (div_le_one (by positivity)).mpr
    apply le_sqrt_of_sq_le
    rw [mul_pow,div_pow,sq_sqrt (by linarith only [hr.1])]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hr.2 (sq_nonneg y),sq_nonneg y]
  dsimp only [F,S]
  simp only [zero_mul,zero_add,pow_zero,pow_one,one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm (mem k hk) (mem K hK)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sqrt_le_sqrt h) (by positivity)) hz)) hz)
      (rpow_nonneg (by simp only [mul_zero,zero_mul,zero_add]; positivity) _)

/-- Already at T = 0 the unchanged proposal cannot have two valid price
budgets more than `5e-15` apart. This is a restriction on *reuse*, not on
parameter-dependent proposals or the size of the angular strip. -/
theorem fixed_width (hk : k ∈ A) (hK : K ∈ A) (h : k ≤ K)
    (bk : proposal.Budgets 46 k) (bK : proposal.Budgets 46 K) : K-k ≤ 5e-15 := by
  have hm : 0.16 ≤ angularM 46 0 := by
    simpa only [Slope.M,axis,mul_zero] using
      (AngularBands.mass (covered hk)).1.val 0 (by norm_num)
  have hl : proposal.L ≤ 0.045 := by norm_num [proposal,price,scale]
  have hp (r : ℝ) : proposal.u 46 r 0 = proposal.L +
      (1-1/46)*√r*expansion 46 r 0 0 30 proposal.H 0 1-angularM 46 0 := by
    simp only [Data.u,Data.U,axis,numerator,Diagonal.correction,mul_zero,zero_mul,sub_zero,
      zero_sub,sub_neg_eq_add,Nat.cast_ofNat,angularG₀,zero_pow (by decide : 2 ≠ 0),zero_div,
      one_rpow,mul_one]
    rfl
  have h₁ := (abs_le.mp (bk.price.val 0 (by norm_num))).1
  have h₂ := (abs_le.mp (bK.price.val 0 (by norm_num))).2
  rw [hp] at h₁ h₂
  have hs := sqrt_le_sqrt h
  have hu : √K ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hK.2]⟩
  have hd : 0.115*(√K-√k) ≤ 9e-17 := by
    have h₃ := mul_le_mul_of_nonneg_left (origin_mono hk hK h)
      (show 0 ≤ (1-1/46)*√k*√K by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg K),
      mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg k),h₃,hu,hs,
      mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hs)]
  have he : (√K+√k)*(√K-√k) = K-k := by
    rw [← sq_sub_sq,sq_sqrt (by linarith only [hK.1]),sq_sqrt (by linarith only [hk.1])]
  linarith only [he,hd,mul_le_mul_of_nonneg_right (show √K+√k ≤ 6 by linarith only [hu,hs])
    (sub_nonneg.mpr hs)]

/-- The point on the segment at a common fraction of the two displacements. -/
def along (a x s : ℝ) := a+s*(x-a)

private lemma along_mem (ha : a ∈ J) (hx : x ∈ J) {s : ℝ} (hs : s ∈ I) : along a x s ∈ J := by
  have h := (convex_Icc (-3.5:ℝ) 3.5) ha hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simpa only [smul_eq_mul,show (1-s)*a+s*x = along a x s by unfold along; ring] using h

private lemma along_deriv (a x s : ℝ) : HasDerivAt (along a x) (x-a) s := by
  exact (((hasDerivAt_id' s).mul_const (x-a)).const_add a).congr_deriv (one_mul _)

private lemma unit_bound {F G : ℝ → ℝ} (hd : ∀ s ∈ I, HasDerivAt F (G s) s)
    (hb : ∀ s ∈ I, |G s| ≤ ε) {s : ℝ} (hs : s ∈ I) : |F s-F 0| ≤ ε := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := G) (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) (left_mem_Icc.mpr zero_le_one) hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at h
  exact h.trans (mul_le_of_le_one_right ((abs_nonneg _).trans (hb s hs)) hs.2)

private def pull (f : ℝ → ℝ) (a x s : ℝ) := f (along a x s)/(x-a)

private lemma pull_deriv {f : ℝ → ℝ} {s : ℝ} (ha : x ≠ a)
    (hf : DifferentiableAt ℝ f (along a x s)) :
    HasDerivAt (pull f a x) (deriv f (along a x s)) s := by
  exact ((hf.hasDerivAt.comp s (along_deriv a x s)).div_const (x-a)).congr_deriv
    (mul_div_cancel_right₀ _ (sub_ne_zero.mpr ha))

private lemma pull_sub (f : ℝ → ℝ) (ha : x ≠ a) :
    pull f a x 1-pull f a x 0 = diffAt a f x := by
  simp [pull,along,diffAt,ha,← sub_div]

/-- No reciprocal distance enters the bound even when the two axes are on
opposite sides of x. Both secants use the same parameter s. -/
theorem first_drift {f g : ℝ → ℝ} (ha : x ≠ a) (hb : x ≠ b)
    (hf : ∀ s ∈ I, DifferentiableAt ℝ f (along a x s))
    (hg : ∀ s ∈ I, DifferentiableAt ℝ g (along b x s))
    (h : ∀ s ∈ I, |deriv f (along a x s)-deriv g (along b x s)| ≤ ε) :
    |diffAt a f x-diffAt b g x| ≤ ε := by
  have hd := unit_bound (fun s hs => (pull_deriv ha (hf s hs)).fun_sub (pull_deriv hb (hg s hs)))
    h (right_mem_Icc.mpr zero_le_one)
  rwa [sub_sub_sub_comm,pull_sub f ha,pull_sub g hb] at hd

private def remainder (f : ℝ → ℝ) (a x s : ℝ) := (pull f a x s-s*deriv f a)/(x-a)

private lemma remainder_deriv {f : ℝ → ℝ} {s : ℝ} (ha : x ≠ a)
    (hf : DifferentiableAt ℝ f (along a x s)) : HasDerivAt (remainder f a x)
      (pull (deriv f) a x s-pull (deriv f) a x 0) s := by
  refine (((pull_deriv ha hf).fun_sub ((hasDerivAt_id' s).mul_const _)).div_const _).congr_deriv ?_
  simp [pull,along,sub_div]

private lemma remainder_sub (f : ℝ → ℝ) (ha : x ≠ a) :
    remainder f a x 1-remainder f a x 0 = diffAt a (diffAt a f) x := by
  rw [remainder,remainder,one_mul,zero_mul,sub_zero,← sub_div,sub_right_comm,pull_sub f ha]
  simp [diffAt,ha]

theorem second_drift {f g : ℝ → ℝ} (ha : x ≠ a) (hb : x ≠ b)
    (hf : ∀ s ∈ I, ContDiffAt ℝ 2 f (along a x s))
    (hg : ∀ s ∈ I, ContDiffAt ℝ 2 g (along b x s))
    (h : ∀ s ∈ I, |deriv (deriv f) (along a x s)-deriv (deriv g) (along b x s)| ≤ ε) :
    |diffAt a (diffAt a f) x-diffAt b (diffAt b g) x| ≤ ε := by
  have hd := unit_bound (ε := ε) (fun s hs => (remainder_deriv ha ((hf s hs).differentiableAt (by decide))).fun_sub
    (remainder_deriv hb ((hg s hs).differentiableAt (by decide))))
  have h₁ {t : ℝ} (ht : t ∈ I) := unit_bound (fun s hs => (pull_deriv ha (((hf s hs).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by decide))).fun_sub (pull_deriv hb (((hg s hs).derivWithin
    (m := 1) (by norm_num)).differentiableAt (by decide)))) h ht
  have h₂ := hd (fun s hs => by rw [sub_sub_sub_comm]; exact h₁ hs)
    (right_mem_Icc.mpr zero_le_one)
  rwa [sub_sub_sub_comm,remainder_sub f ha,remainder_sub g hb] at h₂

/-! Joint regularity, obtained from the moment recurrence on the open band. -/
private abbrev Params := ℝ × ℝ
private abbrev Point := Params × ℝ

private def part {E : Type} (F : E × ℝ → ℝ) (z : E × ℝ) :=
  deriv (fun t => F (z.1,t)) z.2

private lemma smooth_part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {z : E × ℝ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n F z) (h : m+1 ≤ n) : ContDiffAt ℝ m (part F) z := by
  let G := fun (p : E × ℝ) (t : ℝ) => F (p.1,t)
  have hg : ContDiffAt ℝ n (Function.uncurry G) (z,z.2) :=
    hf.comp (z,z.2) (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)
  have hd := (hg.fderiv (f := G) (g := Prod.snd) contDiffAt_id.snd h).clm_apply
    (contDiffAt_const (c := (1:ℝ)))
  simp only [fderiv_apply_one_eq_deriv,G] at hd
  exact hd

private lemma slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {z : E} {s : ℝ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n F (z,s)) :
    ContDiffAt ℝ n (fun t => F (z,t)) s :=
  hf.comp s (contDiffAt_const.prodMk contDiffAt_id)

private lemma smooth_moment (l : ℕ) {m j : ℕ} (hj : j ≤ m) :
    ContDiffOn ℝ l (fun t => moment 46 t m j) (SignedTangent.band (↑(46:ℕ):ℝ)) := by
  have hd (x : ℝ) (hx : x ∈ SignedTangent.band (↑(46:ℕ):ℝ)) :=
    moment_deriv (n := 46) (by norm_num) hx hj
  induction l generalizing m j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  | succ l ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen
      (show IsOpen (SignedTangent.band (↑(46:ℕ):ℝ)) from isOpen_Ioo)]
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have h₁ := ih (m := m+2) (j := j+1) (by omega)
      (fun t ht => moment_deriv (n := 46) (by norm_num) ht (by omega))
    exact ((contDiffOn_const (c := -(1+(m:ℝ)/(↑(46:ℕ):ℝ)))).mul h₁).congr
      (fun t ht => (hd t ht).deriv)

private def U (p : Data) (z : Point) := p.U 46 z.1.1 z.1.2 z.2
private def V (p : Data) (z : Point) := p.V 46 z.1.1 z.1.2 z.2
private def r (z : Params) := axis 46 z.1 z.2

private lemma smooth_axis {z : Params} (hk : 0 < z.1) : ContDiffAt ℝ 2 r z := by
  unfold r axis regularA
  have h : z.1 ≠ 0 := hk.ne'
  have h' := (sqrt_pos.mpr hk).ne'
  fun_prop (disch := norm_num <;> assumption)

private lemma smooth_fields (p : Data) {z : Point} (hk : 0 < z.1.1)
    (hx : z.2 ∈ SignedTangent.band (↑(46:ℕ):ℝ)) :
    ContDiffAt ℝ 2 (U p) z ∧ ContDiffAt ℝ 2 (V p) z := by
  have hx' := isOpen_Ioo.mem_nhds hx
  have hm {m j : ℕ} (hj : j ≤ m) : ContDiffAt ℝ 2 (fun y : Point => moment 46 y.2 m j) z := by
    have h := (smooth_moment 2 hj).contDiffAt hx'
    norm_num only [Nat.cast_ofNat] at h
    exact h.comp z contDiffAt_id.snd
  have hK : ContDiffAt ℝ 2 (fun y : Point => √y.1.1) z :=
    contDiffAt_id.fst.fst.sqrt hk.ne'
  have he (H : ℕ → ℝ) (a b : ℕ) :
      ContDiffAt ℝ 2 (fun y : Point => expansion 46 y.1.1 y.1.2 y.2 p.degree H a b) z := by
    unfold expansion mixed
    refine ContDiffAt.sum fun i _ => contDiffAt_const.mul (ContDiffAt.sum fun j hj => ?_)
    refine ContDiffAt.mul ?_ (hm (by have := Finset.mem_range.mp hj; omega))
    exact (contDiffAt_const.mul (contDiffAt_id.fst.snd.pow _)).mul ((hK.div_const _).pow _)
  have hM : ContDiffAt ℝ 2 (fun y : Point => angularM 46 y.2) z := by
    simpa only [base] using hm (le_refl 0)
  have hg : ContDiffAt ℝ 2 (fun y : Point => angularG₀ 46 y.2) z := by
    have hv : 0 < 1-z.2^2/(↑(46:ℕ):ℝ) := sub_pos.mpr
      ((div_lt_one (by norm_num : (0:ℝ) < (↑(46:ℕ):ℝ))).mpr
        (sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)))
    exact (contDiffAt_const.sub ((contDiffAt_id.snd.pow 2).div_const _)).rpow contDiffAt_const hv.ne'
  have hA : ContDiffAt ℝ 2 (fun y : Point => regularA 46 y.1.1) z := by
    unfold regularA; fun_prop
  have hr := (smooth_axis hk).comp z (contDiffAt_id.fst (x := z))
  constructor
  · unfold U Data.U numerator Diagonal.correction
    exact (((contDiffAt_const.mul hg).sub ((contDiffAt_id.fst.snd.mul (he p.H 1 0)).sub
      ((contDiffAt_const.mul hK).mul (he p.H 0 1)))).sub
      (((hK.mul contDiffAt_id.snd).sub ((contDiffAt_const.mul hA).mul contDiffAt_id.fst.snd)).mul
        (he p.C 1 0))).sub (hM.mul contDiffAt_const)
  unfold V Data.V third
  exact ((hK.mul (he p.C 0 1)).sub (he p.B 0 0)).add
    ((contDiffAt_const.mul (hK.mul (contDiffAt_id.snd.sub hr))).mul (he p.C 1 0))

private lemma axis_mem (hK : K ∈ A) (ht : T ∈ I) : axis 46 K T ∈ J := by
  have hr := covered hK
  have hs := speed_bounds hr
  have hu : √K ≤ 3.5 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hK.2]⟩
  exact ⟨(by norm_num : (-3.5:ℝ) ≤ 0).trans (axis_bounds hr ht).1,
    (mul_le_of_le_one_right hs.1 ht.2).trans (hs.2.1.trans hu)⟩

private lemma ux_axis (p : Data) (y : Params) (hk : 0 < y.1)
    (hy : r y ∈ SignedTangent.band (↑(46:ℕ):ℝ)) :
    p.ux 46 y.1 y.2 = part (U p) (y,r y) :=
  (second_exact (n := 46) (k := p.degree) (K := y.1) (T := y.2) (by norm_num)
    hk hy p.H p.C p.L 1).deriv.symm

private lemma restrict_axis {F : Point → ℝ} {z : Params} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n F (z,r z)) (hr : ContDiffAt ℝ n r z) :
    ContDiffAt ℝ n (fun y => F (y,r y)) z :=
  ContDiffAt.comp z hf (contDiffAt_id.prodMk hr)

private lemma ux_near (p : Data) {z : Params} (hp : 0 < z.1)
    (hx : r z ∈ SignedTangent.band (↑(46:ℕ):ℝ)) :
    (fun y : Params => p.ux 46 y.1 y.2) =ᶠ[𝓝 z] (fun y => part (U p) (y,r y)) := by
  filter_upwards [(smooth_axis hp).continuousAt.eventually (isOpen_Ioo.eventually_mem hx),
    (continuousAt_fst (p := z)).eventually (Ioi_mem_nhds hp)] with y hy hy'
  exact ux_axis p y hy' hy

private lemma smooth_diagonal (p : Data) {z : Params} (hk : z.1 ∈ A) (ht : z.2 ∈ I) :
    ContDiffAt ℝ 2 (fun y : Params => p.u 46 y.1 y.2) z ∧
    ContDiffAt ℝ 1 (fun y : Params => p.ux 46 y.1 y.2) z ∧
    ContDiffAt ℝ 2 (fun y : Params => p.v 46 y.1 y.2) z := by
  have hp : 0 < z.1 := by linarith only [hk.1]
  have hx : r z ∈ SignedTangent.band (↑(46:ℕ):ℝ) := inside (axis_mem hk ht)
  obtain ⟨hU,hV⟩ := smooth_fields p (z := (z,r z)) hp hx
  have hr := smooth_axis hp
  have hd := restrict_axis (smooth_part hU (m := 1) (by norm_num)) (hr.of_le (by norm_num))
  change ContDiffAt ℝ 2 (fun y => U p (y,r y)) z ∧ _ ∧ ContDiffAt ℝ 2 (fun y => V p (y,r y)) z
  exact ⟨restrict_axis hU hr,hd.congr_of_eventuallyEq (ux_near p hp hx),restrict_axis hV hr⟩

/-! The original exact integer checks have genuine reserve before widening. -/
open AngularBands.Polynomial Exterior.Slope

private lemma reserve :
    Two (proposal.u 46 6.5) 1e-17 7e-15 8e-12 ∧
    One (proposal.ux 46 6.5) 1e-17 7e-15 ∧ One (proposal.v 46 6.5) 1e-17 7e-15 := by
  have h₁ := (Expansion.close_of_passes Expansion.price_has Expansion.price).matches
    (by decide +kernel) (Expansion.eval_first (by decide) _ _)
  have h₂ := (Expansion.close_of_passes Expansion.partial_has Expansion.variation).matches
    (by decide +kernel) (Expansion.eval_second (by decide) _ _ _)
  have h₃ := (Expansion.close_of_passes Expansion.balance_has Expansion.balance).matches
    (by decide +kernel) (Expansion.eval_third (by decide) _ _)
  have hr := covered (K := 6.5) (by norm_num)
  refine ⟨Polynomial.recover_two ?_ (Polynomial.first_error hr small) (by norm_num)
      (by norm_num) (by norm_num),
    Polynomial.recover_one ?_ (Polynomial.second_error hr small) (by norm_num) (by norm_num),
    Polynomial.recover_one ?_ (Polynomial.third_error hr small).first (by norm_num) (by norm_num)⟩
  · exact Ticks.widen (h₁.bound Ticks.charges.1) (by norm_num) (by norm_num) (by norm_num)
  · exact (Ticks.widen (c := 1) (h₂.bound Ticks.charges.2.1) (by norm_num) (by norm_num)
      (by norm_num)).toOne
  exact (Ticks.widen (c := 1) (h₃.bound Ticks.charges.2.2) (by norm_num) (by norm_num)
    (by norm_num)).toOne

private def diagJet (z : Params) :=
  let f := fun y : Params => proposal.u 46 y.1 y.2
  let g := fun y : Params => proposal.ux 46 y.1 y.2
  let h := fun y : Params => proposal.v 46 y.1 y.2
  (f z,part f z,part (part f) z,g z,part g z,h z,part h z)

private lemma diag_continuous : ContinuousOn diagJet (A ×ˢ I) := by
  intro z hz
  obtain ⟨hu,hx,hv⟩ := smooth_diagonal proposal (z := z) hz.1 hz.2
  have du := smooth_part hu (m := 1) (by norm_num)
  have ddu := smooth_part du (m := 0) (by norm_num)
  have dx := smooth_part hx (m := 0) (by norm_num)
  have dv := smooth_part hv (m := 1) (by norm_num)
  exact (hu.continuousAt.prodMk (du.continuousAt.prodMk (ddu.continuousAt.prodMk
    (hx.continuousAt.prodMk (dx.continuousAt.prodMk
      (hv.continuousAt.prodMk dv.continuousAt)))))).continuousWithinAt

private lemma charge {x y a b : ℝ} (h : |x-y| ≤ 1e-18) (hy : |y| ≤ a)
    (hab : 1e-18+a ≤ b) : |x| ≤ b := by
  simpa only [sub_add_cancel] using
    (abs_add_le (x-y) y).trans ((add_le_add h hy).trans hab)

/-- Uniform persistence of all seven diagonal bounds, including derivatives
at the two endpoints. No continuity assumption on the divided fields. -/
theorem budgets_near : ∃ δ > (0:ℝ), ∀ K ∈ A, |K-6.5| ≤ δ → proposal.Budgets 46 K := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous diag_continuous)
    1e-18 (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro K hK hdist
  have close (t : ℝ) (ht : t ∈ I) := hd (K,t) ⟨hK,ht⟩ (6.5,t) ⟨by norm_num,ht⟩
    (by simpa only [Prod.dist_eq,dist_self,max_le_iff,Real.dist_eq] using And.intro hdist hδ.le)
  simp only [diagJet,part,Prod.dist_eq,Real.dist_eq,max_le_iff] at close
  obtain ⟨h₁,h₂,h₃⟩ := reserve
  have reg (t : ℝ) (ht : t ∈ I) := smooth_diagonal proposal (z := (K,t)) hK ht
  have hu (t : ℝ) (ht : t ∈ I) : ContDiffAt ℝ 2 (proposal.u 46 K) t :=
    slice (reg t ht).1
  refine ⟨⟨⟨fun t ht => charge (close t ht).1 (h₁.val t ht) (by norm_num),
      fun t ht => (hu t ht).differentiableAt (by decide),
      fun t ht => charge (close t ht).2.1 (h₁.slope t ht) (by norm_num)⟩,?_,
      fun t ht => ((hu t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by decide),
      fun t ht => charge (close t ht).2.2.1 (h₁.slope₂ t ht) (by norm_num)⟩,
    ⟨fun t ht => charge (close t ht).2.2.2.1 (h₂.val t ht) (by norm_num),
      fun t ht => (slice (reg t ht).2.1).differentiableAt (by decide),
      fun t ht => charge (close t ht).2.2.2.2.1 (h₂.slope t ht) (by norm_num)⟩,
    ⟨fun t ht => charge (close t ht).2.2.2.2.2.1 (h₃.val t ht) (by norm_num),
      fun t ht => (slice (reg t ht).2.2).differentiableAt (by decide),
      fun t ht => charge (close t ht).2.2.2.2.2.2 (h₃.slope t ht) (by norm_num)⟩⟩
  intro t ht
  filter_upwards [(hu t ht).eventually (by norm_num)] with y hy
  exact hy.differentiableAt (by decide)

/-- Both residual corrections are charged separately at the two moving
axes. The same mass secant estimates work at either axis. -/
theorem correction_bound {p : Data} (hk : K ∈ A) (hb : p.Budgets 46 K)
    (ht : T ∈ I) (hx : x ∈ J) (hne : x ≠ axis 46 K T) :
    let a := axis 46 K T
    |p.D 46 K T x-diffAt a (diffAt a (p.U 46 K T)) x| ≤ 2.5e-9 ∧
    |p.E 46 K T x-diffAt a (p.V 46 K T) x| ≤ 2e-10 := by
  have ha := axis_mem hk ht
  obtain ⟨hf,hg,hj⟩ := hb.bounds (covered hk)
  have hs : √K ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hk.2]⟩
  have h₁ := mul_le_mul (hf.val T ht) (middleDiffMM ha hx hne) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul hs (hg.val T ht) (abs_nonneg _) (by norm_num))
    (middleDiffN ha hx hne) (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (hj.val T ht) (middleDiffM ha hx hne) (abs_nonneg _) (by norm_num)
  dsimp only [Data.D,Data.E]
  constructor
  · rw [show ∀ z a b : ℝ, z-a-b-z = -(a+b) by intros; ring,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add h₁ h₂).trans (by norm_num)
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  exact h₃.trans (by norm_num)

/-- It suffices to compare the second x derivatives of U and the first x
derivatives of V on paired segments. The target polynomial may change. -/
theorem drift_of_derivatives {p : Data} (hk : K ∈ A) (hb : p.Budgets 46 K)
    (ht : T ∈ I) (hu : u ∈ I) (hx : x ∈ J) (ha : x ≠ axis 46 K T)
    (hb' : x ≠ axis 46 6.5 u)
    (h : ∀ s ∈ I,
      let y := along (axis 46 K T) x s
      let z := along (axis 46 6.5 u) x s
      |deriv (deriv (p.U 46 K T)) y-deriv (deriv (proposal.U 46 6.5 u)) z| ≤ 4e-9 ∧
      |deriv (p.V 46 K T) y-deriv (proposal.V 46 6.5 u) z| ≤ 8.6e-9) :
    |p.D 46 K T x-proposal.D 46 6.5 u x| ≤ 9e-9 ∧
    |p.E 46 K T x-proposal.E 46 6.5 u x| ≤ 9e-9 := by
  have hk₀ : (6.5:ℝ) ∈ A := by norm_num
  have reg (q : Data) {r v s : ℝ} (hr : r ∈ A) (hv : v ∈ I) (hs : s ∈ I) :=
    smooth_fields q (z := ((r,v),along (axis 46 r v) x s)) (by dsimp; linarith only [hr.1])
      (inside (along_mem (axis_mem hr hv) hx hs))
  have hd := second_drift (f := p.U 46 K T) (g := proposal.U 46 6.5 u) ha hb'
    (fun _ hs => slice (reg p hk ht hs).1) (fun _ hs => slice (reg proposal hk₀ hu hs).1)
    (fun s hs => (h s hs).1)
  have he := first_drift (f := p.V 46 K T) (g := proposal.V 46 6.5 u) ha hb'
    (fun _ hs => (slice (reg p hk ht hs).2).differentiableAt (by decide))
    (fun _ hs => (slice (reg proposal hk₀ hu hs).2).differentiableAt (by decide))
    (fun s hs => (h s hs).2)
  obtain ⟨hd₁,he₁⟩ := correction_bound hk hb ht hx ha
  obtain ⟨hd₂,he₂⟩ := correction_bound hk₀ residuals hu hx hb'
  rw [abs_sub_comm] at hd₂ he₂
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add hd₁ ((abs_sub_le _ _ _).trans
    (add_le_add hd hd₂))).trans (by norm_num)),
    (abs_sub_le _ _ _).trans ((add_le_add he₁ ((abs_sub_le _ _ _).trans
      (add_le_add he he₂))).trans (by norm_num))⟩

private def path (z : Params × (ℝ × ℝ)) : Point := (z.1,along (r z.1) z.2.1 z.2.2)

private def derivatives (z : Params × (ℝ × ℝ)) :=
  (part (part (U proposal)) (path z),part (V proposal) (path z))

private lemma derivatives_continuous : ContinuousOn derivatives ((A ×ˢ I) ×ˢ (J ×ˢ I)) := by
  intro z hz
  have hk : 0 < z.1.1 := by linarith only [hz.1.1.1]
  have hp : ContinuousAt path z := by
    have hr := (smooth_axis (z := z.1) hk).continuousAt.comp (continuousAt_fst (p := z))
    exact continuousAt_fst.prodMk (hr.add (continuousAt_snd.snd.mul (continuousAt_snd.fst.sub hr)))
  obtain ⟨hU,hV⟩ := smooth_fields proposal (z := path z) hk
    (inside (along_mem (axis_mem hz.1.1 hz.1.2) hz.2.1 hz.2.2))
  have hU' := smooth_part hU (m := 1) (by norm_num)
  have hU'' := smooth_part hU' (m := 0) (by norm_num)
  have hV' := smooth_part hV (m := 1) (by norm_num)
  exact ((hU''.continuousAt.comp hp).prodMk (hV'.continuousAt.comp hp)).continuousWithinAt

/-- A genuine closed neighborhood with the complete seven residual tests
and both divided-field estimates. The radius is existential, not a suggested
step size for a numerical cover. -/
theorem positive_width :
    ∃ δ > (0:ℝ), δ ≤ 0.5 ∧ ∀ K ∈ Icc (6.5-δ) (6.5+δ), proposal.Budgets 46 K ∧
      ∀ T ∈ I, ∀ x ∈ J, x ≠ axis 46 K T → ∀ u ∈ I, |T-u| ≤ |K-6.5|/16 →
        x ≠ axis 46 6.5 u →
        |proposal.D 46 K T x-proposal.D 46 6.5 u x| ≤ 9e-9 ∧
        |proposal.E 46 K T x-proposal.E 46 6.5 u x| ≤ 9e-9 := by
  obtain ⟨d,hd,hb⟩ := budgets_near
  have compact : IsCompact ((A ×ˢ I) ×ˢ (J ×ˢ I)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨e,he,hc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (compact.uniformContinuousOn_of_continuous derivatives_continuous) 4e-9 (by norm_num)
  let δ := min 0.5 (min d e)
  have hδ : δ ≤ 0.5 := min_le_left _ _
  have hd' : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have he' : δ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min (by norm_num) (lt_min hd he),hδ,?_⟩
  intro K hK
  have hk : K ∈ A := ⟨by linarith only [hK.1,hδ],by linarith only [hK.2,hδ]⟩
  have hdist : |K-6.5| ≤ δ := abs_le.mpr (by constructor <;> linarith only [hK.1,hK.2])
  have h := hb K hk (hdist.trans hd')
  refine ⟨h,?_⟩
  intro T ht x hx ha u hu hu' hne
  apply drift_of_derivatives hk h ht hu hx ha hne
  intro s hs
  have h₀ := hc ((K,T),x,s) ⟨⟨hk,ht⟩,hx,hs⟩ ((6.5,u),x,s) ⟨⟨by norm_num,hu⟩,hx,hs⟩
    (by simp only [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
        exact ⟨⟨hdist.trans he',by linarith only [hdist,hu',he',he]⟩,he.le⟩)
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at h₀
  exact ⟨h₀.1,h₀.2.trans (by norm_num)⟩

/-- The reference middle certificate now needs no parameter-variation
hypothesis. Only the two tail estimates must still be extended. -/
theorem cones_near {dt dx : ℕ} {a : Tables dt dx} (hf : a.Fits) (hc : ∀ b, a.Checked b) :
    ∃ δ > (0:ℝ), ∀ K ∈ Icc (6.5-δ) (6.5+δ), proposal.Budgets 46 K ∧
      ((∀ hr : Band.initial.Covers ((46:ℕ):ℝ) K, ∀ hb : proposal.Budgets 46 K,
        ∀ T x, Data.Feasible 46 K T x → (x ≤ -3.5 ∨ 3.5 ≤ x) →
          Nonempty (proposal.RayBounds hr hb 0.75 T x)) →
      proposal.Cones .initial 46 K 0.75) := by
  obtain ⟨δ,hd,hu,h⟩ := positive_width
  refine ⟨δ,hd,?_⟩
  intro K hK
  have hk : K ∈ A := ⟨by linarith only [hK.1,hu],by linarith only [hK.2,hu]⟩
  have hb := (h K hK).1
  refine ⟨hb,?_⟩
  intro tails
  refine Tables.cones_on_Icc (P := fun _ => proposal) (B := fun _ => 0.75)
    hf hc residuals hk.1 hk.2 (fun _ _ => by norm_num [proposal,price,scale])
    (fun _ _ => by norm_num) ?_ ?_ K ⟨le_rfl,le_rfl⟩
  · intro L hL T x ht hx u hu' hut htu hne
    obtain rfl := le_antisymm hL.2 hL.1
    obtain ⟨hd',he'⟩ := (h L hK).2 T ht.unit x (Ioo_subset_Icc_self hx) ht.offAxis u hu'
      (by rwa [abs_of_nonneg (sub_nonneg.mpr hut)]) hne
    exact ⟨by linarith only [(abs_le.mp hd').1],he'⟩
  intro L hL hr T x ht hx
  obtain rfl := le_antisymm hL.2 hL.1
  exact ⟨hb,tails hr hb T x ht hx⟩
end SphericalCovering.AngularLoss.AngularRoot.Cell.Drift

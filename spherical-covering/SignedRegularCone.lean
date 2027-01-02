module

public import AngularCone
public import SignedPerpLaw
public import ChartExitLaw
public import Mathlib.MeasureTheory.Integral.MeanValue

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedRegularCone
open MeasureTheory Finset Real AngularLoss ConeTransfer
open scoped Classical

/-! `p` denotes the number of remaining coordinates; the regular price
is in dimension `p+1`. The direction measure is the true law (sig:true),
not the projected Gaussian before tilting. -/

structure Range (p : ℕ) (K : ℝ) : Prop where
  dim : 3 < ((p+1:ℕ) : ℝ)
  lower : 1 < K
  upper : K < ((p+1:ℕ) : ℝ)

def V {p : ℕ} (b : Fin p → ℝ) := p * (∑ i, b i ^ 2) / (∑ i, b i)^2

def X (p : ℕ) (K v : ℝ) :=
  let n := (p+1:ℕ)
  √((n:ℝ) * regularA n K ^ 2 / (regularA n K + regularD n K * v / p))

def form (p : ℕ) (K : ℝ) :=
  gramQuadratic (0 : Operator (Fin p)) (regularD (p+1:ℕ) K) (regularA (p+1:ℕ) K)

def mass (p : ℕ) (K : ℝ) := ∫ b in positiveCone p, SphericalCovering.density (form p K) b

def expect (p : ℕ) (K : ℝ) (f : ℝ → ℝ) :=
  (∫ b in positiveCone p, f (V b) * SphericalCovering.density (form p K) b) / mass p K

/-- Only ratios of these kernels occur, so the common factors depending
on dimension alone are omitted from F and G. -/
def F (p : ℕ) (K v : ℝ) := angularG₀ (p+1) (X p K v)
def G (p : ℕ) (K v : ℝ) := angularM (p+1) (X p K v)
def H (p : ℕ) (K v : ℝ) :=
  SignedTangent.L (p+1:ℕ) (X p K v) / SignedTangent.H (p+1:ℕ) (X p K v)

variable {p : ℕ} {K : ℝ}
local notation "N" => (p+1 : ℕ)
local notation "d" => regularD N K
local notation "a" => regularA N K
local notation "Q" => gramQuadratic (0 : Operator (Fin N)) d a
local notation "gauss" => SphericalCovering.density

lemma form_eq (b : Fin p → ℝ) : form p K b = d*(∑ i, b i^2) + a*(∑ i, b i)^2 :=
  regular_quadratic _ _ b

lemma V_nonneg (b : Fin p → ℝ) : 0 ≤ V b := by unfold V; positivity

lemma V_scale (b : Fin p → ℝ) {r : ℝ} (hr : 0 < r) : V (r • b) = V b := by
  simp only [V,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  rw [mul_left_comm,mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

lemma V_bounds (b : Fin p → ℝ) (hb : b ∈ positiveCone p) (hp : 0 < p) :
    1 ≤ V b ∧ V b ≤ p := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have h : 0 < ∑ i, b i := sum_pos (fun i _ => hb i) univ_nonempty
  rw [V,le_div_iff₀ (sq_pos_of_pos h),div_le_iff₀ (sq_pos_of_pos h),one_mul]
  constructor
  · simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin p => (1:ℝ)) b
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq, sum_mul]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := b) (fun j _ => (hb j).le) (mem_univ i))
      (hb i).le

private lemma pd {n : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w : Fin n → ℝ) (hw : w ≠ 0) :
    0 < gramQuadratic 0 u v w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have h : 0 < ∑ j, w j^2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  rw [regular_quadratic]
  positivity

variable (h : Range p K)
include h

lemma Range.hp : 0 < (p:ℝ) := by have := h.dim; push_cast at this; linarith
lemma Range.hn : 0 < (N:ℝ) := by linarith [h.dim]
lemma Range.hk : 0 < K := zero_lt_one.trans h.lower
lemma Range.hd : 0 < d := div_pos (sub_pos.mpr h.upper) (by linarith [h.dim])
lemma Range.ha : 0 < a := div_pos (sub_pos.mpr h.lower) (by linarith [h.dim])
lemma Range.da : d + a = 1 := by
  have : 0 < (N:ℝ)-1 := by linarith [h.dim]
  unfold regularD regularA
  field_simp
  ring

lemma Range.row : d + N*a = K := by
  have : 0 < (N:ℝ)-1 := by linarith [h.dim]
  unfold regularD regularA
  field_simp
  ring

lemma Range.full : Q = regularForm N K := by
  funext w
  rw [regular_quadratic,show d = 1-a by linarith [h.da]]
  rfl

lemma Range.geom : Geometry (0 : Operator (Fin N)) K := by
  refine ⟨h.dim,h.hk,regular_signed h.hd.le (by rw [Fintype.card_fin];exact h.row),
    by intro u v; simp,by intro i; simp,pd h.hd h.ha,?_⟩
  rw [h.full]
  exact regular_integrable (by exact_mod_cast (show 1 < (N:ℝ) by linarith [h.dim])) h.hk h.upper

lemma Range.integrable : Integrable (gauss (form p K)) := by
  refine density_integrable (gramQuadratic_continuous _ _ _) h.hd (fun b => ?_)
  rw [form_eq]
  exact le_add_of_nonneg_right (mul_nonneg h.ha.le (sq_nonneg _))

lemma Range.mass_pos : 0 < mass p K := density_mass_pos h.integrable

lemma X_sq {v : ℝ} (hv : 0 ≤ v) :
    X p K v ^ 2 = (N:ℝ) * a^2 / (a+d*v/p) := by
  have := h.ha
  have := h.hd
  exact sq_sqrt (by positivity)

lemma X_mem {v : ℝ} (hv : 0 ≤ v) : X p K v ∈ Set.Icc 0 (√((N:ℝ)*a)) := by
  have ha := h.ha
  have hd := h.hd
  have hdp : 0 ≤ d*v/p := by positivity
  refine ⟨sqrt_nonneg _,sqrt_le_sqrt ?_⟩
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg ha hdp)).mpr
  linarith only [mul_nonneg (mul_nonneg h.hn.le ha.le) hdp]

lemma X_band {v : ℝ} (hv : 0 ≤ v) : X p K v ∈ SignedTangent.band N := by
  obtain ⟨hl,hu⟩ := X_mem h hv
  have ha := h.ha
  exact ⟨(neg_lt_zero.mpr (sqrt_pos.mpr h.hn)).trans_le hl,
    hu.trans_lt (sqrt_lt_sqrt (by positivity) (mul_lt_of_lt_one_right h.hn (by linarith [h.da,h.hd])))⟩

lemma X_direction (b : Fin p → ℝ) (hb : b ∈ positiveCone p) :
    X p K (V b) = √(N:ℝ)*a*(∑ i, b i) / √(form p K b) := by
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (by exact_mod_cast h.hp)
  have hs : 0 < ∑ i, b i := sum_pos (fun i _ => hb i) univ_nonempty
  have hp := h.hp
  have ha := h.ha
  have hd := h.hd
  have hq : 0 < form p K b := by rw [form_eq]; positivity
  apply (sq_eq_sq₀ (X_mem h (V_nonneg b)).1 (by positivity)).mp
  rw [X_sq h (V_nonneg _),div_pow,mul_pow,mul_pow,sq_sqrt h.hn.le,sq_sqrt hq.le,form_eq,V]
  field_simp
  ring

private lemma bounded {f : ℝ → ℝ} (hf : ContinuousOn f (SignedTangent.band N)) :
    Measurable (fun b : Fin p → ℝ => f (X p K (V b))) ∧
    ∃ M, ∀ b : Fin p → ℝ, |f (X p K (V b))| ≤ M := by
  have ha := h.ha
  have hsub : Set.Icc (0:ℝ) √((N:ℝ)*a) ⊆ SignedTangent.band N := by
    intro x hx
    exact ⟨(neg_lt_zero.mpr (sqrt_pos.mpr h.hn)).trans_le hx.1,
      hx.2.trans_lt (sqrt_lt_sqrt (by positivity) (mul_lt_of_lt_one_right h.hn (by linarith [h.da,h.hd])))⟩
  have hm : Measurable (fun b : Fin p → ℝ => X p K (V b)) := by
    unfold X V
    fun_prop
  have hf' := hf.mono hsub
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf'.abs
  exact ⟨hf'.domRestrict.measurable.comp (hm.subtype_mk (h := fun b => X_mem h (V_nonneg b))),M,
    fun b => hM ⟨_,X_mem h (V_nonneg b),rfl⟩⟩

lemma integrable_true {f : ℝ → ℝ} (hf : ContinuousOn f (SignedTangent.band N)) :
    Integrable (fun b : Fin p → ℝ => f (X p K (V b)) * gauss (form p K) b) := by
  obtain ⟨hm,M,hM⟩ := bounded h hf
  refine (h.integrable.norm.const_mul M).mono'
    (hm.aestronglyMeasurable.mul h.integrable.aestronglyMeasurable) ?_
  filter_upwards with b
  rw [norm_mul,Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_right (hM b) (norm_nonneg _)

omit h

private lemma chart {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) (z : Fin m → ℝ) :
    let v := deletedChart j k z
    let b := insertAt 0 1 z
    v ∈ freedCone (j.succAbove k) ↔ b ∈ positiveCone (m+1) := by
  intro v b
  have h₁ : v ∈ freedCone (j.succAbove k) ↔ z ∈ positiveCone m := by
    constructor
    · intro hv l
      have h₀ := hv (j.succAbove (k.succAbove l)) (fun he =>
        k.succAbove_ne l (Fin.succAbove_right_injective he))
      simpa [v,deletedChart] using h₀
    intro hz i hi
    by_cases hj : i = j
    · simp [hj,v,deletedChart]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq (show l ≠ k by rintro rfl;exact hi rfl)
    simpa [v,deletedChart] using hz u
  rw [h₁]
  constructor
  · intro hz i
    by_cases he : i = 0
    · simp [he,b]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
    simpa only [b,insertAt_other] using hz l
  intro hb l
  simpa only [b,insertAt_other] using hb ((0 : Fin (m+1)).succAbove l)

private lemma chart_sum {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) (z : Fin m → ℝ)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (deletedChart j k z i) = ∑ i, f (insertAt 0 1 z i) := by
  rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove (fun i => f (insertAt 0 1 z i)) 0]
  simp only [deletedChart,insertAt_self,insertAt_other]
  rw [Fin.sum_univ_succAbove (fun i => f (insertAt k 0 z i)) k]
  simp only [insertAt_self,insertAt_other,hf,zero_add]

def factor (p : ℕ) := radialConstant (p+1) / (√((p+1:ℕ):ℝ) * radialConstant p)

private lemma factor_pos (p : ℕ) : 0 < factor p :=
  div_pos (radialConstant_pos _) (mul_pos (sqrt_pos.mpr (by positivity)) (radialConstant_pos _))

private lemma jacobian {m : ℕ} (j : Fin (m+2)) (k : Fin (m+1)) (z : Fin m → ℝ)
    (h : Range (m+1) K) :
    let n := (m+2:ℕ)
    let d₁ := regularD n K
    let a₁ := regularA n K
    let v := deletedChart j k z
    let b := insertAt 0 1 z
    rayJacobian 0 d₁ a₁ K v = factor (m+1) *
      (radialConstant (m+1) * form (m+1) K b ^ (-((m+1:ℕ):ℝ)/2)) ∧
    (b ∈ positiveCone (m+1) → exitX 0 d₁ a₁ K (j.succAbove k) v = X (m+1) K (V b)) := by
  intro n d₁ a₁ v b
  have he : (∑ i, v i) = ∑ i, b i := chart_sum j k z id rfl
  have hq : gramQuadratic 0 d₁ a₁ v = form (m+1) K b := by
    rw [regular_quadratic,form_eq,he]
    rw [show (∑ i, v i^2) = ∑ i, b i^2 from chart_sum j k z (fun t => t^2) (by norm_num)]
  have hk := h.hk
  have hn : 0 < (n:ℝ) := h.hn
  have hp : 0 < form (m+1) K b := pd h.hd h.ha b (fun he => by simpa [b] using congrFun he 0)
  constructor
  · rw [rayJacobian,rayScale,hq,sqrt_mul hn.le]
    have hr : √(form (m+1) K b) * form (m+1) K b ^ (-(n:ℝ)/2) =
        form (m+1) K b ^ (-((m+1:ℕ):ℝ)/2) := by
      rw [sqrt_eq_rpow,← Real.rpow_add hp]
      congr 1
      unfold n
      push_cast
      ring
    rw [← hr,factor]
    have h₁ := radialConstant_pos (m+1)
    change √(form (m+1) K b)/(√(n:ℝ)*√K)*√K*radialConstant n*_ =
      radialConstant n/(√(n:ℝ)*radialConstant (m+1))*_
    field_simp
    rfl
  intro hb
  have hz : v (j.succAbove k) = 0 := by simp [v,deletedChart]
  rw [regular_exitX _ _ hk,exitT,deleteCoord,hz,zero_smul,sub_zero,angularW,hq,X_direction h _ hb]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,he]
  rw [sqrt_mul hn.le]
  change (n:ℝ)*a₁/√K*(√(n:ℝ)*√K/√(form (m+1) K b)*(∑ i, b i)/n) =
    √(n:ℝ)*a₁*(∑ i,b i)/√(form (m+1) K b)
  field_simp

include h

/-- Disintegration against the true law. The same constant multiplies the
whole and positive rays because the chart radial power drops by one. -/
private theorem transfer (i : Fin N) {s : Set ℝ} (hs : MeasurableSet s)
    (hrs : ∀ r : ℝ, 0 < r → ∀ y, r*y ∈ s ↔ y ∈ s)
    {U : (Fin N → ℝ) → ℝ} (hu : Measurable U)
    (hr : ∀ r : ℝ, 0 < r → ∀ w, U (r • w) = U w)
    (hi : IntegrableOn (fun w => U w * gauss Q w) (raySection i s))
    {f : ℝ → ℝ} (hf : ContinuousOn f (SignedTangent.band N))
    (he : ∀ v ∈ freedCone i, v i = 0 → v ≠ 0 →
      (∫ y in s, U (Function.update v i (rayScale 0 d a K v*y)) *
        angularKernel N (exitX 0 d a K i v) y) = f (exitX 0 d a K i v)) :
    (∫ w in raySection i s, U w * gauss Q w) =
      factor p * (mass p K * expect p K (fun v => f (X p K v))) := by
  have hp := h.hp
  have hg := h.geom
  have hm := (bounded h hf).1
  have ht := integrable_true h hf
  unfold expect
  rw [mul_div_cancel₀ _ h.mass_pos.ne']
  obtain _ | m := p
  · simp at hp
  have hdim : 1 < m+1 := by have := h.dim; push_cast at this; exact_mod_cast
    (show (1:ℝ) < m+1 by linarith)
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj.symm
  obtain ⟨_,e₁⟩ := conditional_ray_integral hg.symm hg.diag hg.da hg.pos hg.pd j k hs hrs hu hr hi
  let A := positiveCone (m+1)
  let B := fun b : Fin (m+1) → ℝ => f (X (m+1) K (V b))
  let D := form (m+1) K
  have hA := (open_positiveCone (n := m+1)).measurableSet
  have hfr (r : ℝ) (hr : 0 < r) (b) : A.indicator B (r • b) = A.indicator B b := by
    have hm' : r • b ∈ A ↔ b ∈ A := by
      simp only [A,positiveCone,Set.mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hr]
    simp only [Set.indicator,hm',B,V_scale b hr]
  have hfi : Integrable (fun b => A.indicator B b * gauss D b) := by
    exact (ht.indicator hA).congr (Filter.Eventually.of_forall fun _ => Set.indicator_mul_left A B (gauss D))
  have h₀ (b : Fin (m+1) → ℝ) (hb : b 0 ≤ 0) : A.indicator B b = 0 :=
    Set.indicator_of_notMem (fun hz : b ∈ A => hb.not_gt (hz 0)) B
  obtain ⟨_,e₂⟩ := projective_gaussian hdim 0 («Q» := D) (gramQuadratic_continuous _ _ _)
    (pd h.hd h.ha) (gramQuadratic_smul _ _ _) (hm.indicator hA) hfr hfi h₀
  have e₃ : (∫ b in A, B b * gauss D b) = ∫ b, A.indicator B b * gauss D b := by
    rw [← integral_indicator hA]
    simp only [Set.indicator_mul_left,A]
  rw [e₁,e₃,e₂,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  let v := deletedChart j k z
  let b := insertAt 0 1 z
  obtain ⟨hJ,hX⟩ := jacobian j k z h
  have hv : v (j.succAbove k) = 0 := by simp [v,deletedChart]
  have hv' : v ≠ 0 := fun hzero => by simpa [v,deletedChart] using congrFun hzero j
  have hc : v ∈ freedCone (j.succAbove k) ↔ b ∈ A := chart j k z
  by_cases hb : b ∈ A
  · have hv₁ := hc.mpr hb
    rw [rayMarginal,ite_eq_left hv₁,he v hv₁ hv hv',hX hb,hJ,Set.indicator_of_mem hb]
    unfold b D
    ring
  rw [rayMarginal,ite_eq_right (mt hc.mp hb),Set.indicator_of_notMem hb,zero_mul,mul_zero]

private lemma F_cont : ContinuousOn (angularG₀ N) (SignedTangent.band N) := by
  have hn := h.hn
  unfold angularG₀
  refine (show Continuous (fun x : ℝ => 1-x^2/(N:ℝ)) by fun_prop).continuousOn.rpow_const ?_
  intro x hx
  have hxx : x^2 < (N:ℝ) := sub_pos.mp (SignedTangent.rad_pos hn hx)
  exact Or.inl (sub_pos.mpr ((div_lt_one hn).mpr hxx)).ne'

private lemma G_cont : ContinuousOn (angularM N) (SignedTangent.band N) := by
  have hn := h.hn
  have hm : 2 < (N:ℝ)-1 := by linarith [h.dim]
  have hw (x) (hx : x ∈ SignedTangent.band N) : 0 < angularTailWeight N x :=
    mul_pos (div_pos (SignedTangent.rad_pos hn hx) hn) (SignedTangent.f_pos hn hx)
  have hc : Continuous (angularTailWeight N) :=
    ((show Continuous (SignedTangent.rad N) by unfold SignedTangent.rad; fun_prop).div_const _).mul
      (SignedTangent.f_cont N hm)
  refine ((SignedTangent.q_cont N hm).continuousOn.div hc.continuousOn
    (fun x hx => (hw x hx).ne')).congr ?_
  intro x hx
  exact (eq_div_iff (hw x hx).ne').mpr ((mul_comm _ _).trans (angular_tail_mass h.dim hx))

/-- The full, freed cone is the true-law average of the whole ray. -/
theorem freed_integral (i : Fin N) :
    (∫ w in freedCone i, gauss (regularForm N K) w) =
      factor p * (mass p K * (2 * angularM N 0 * expect p K (F p K))) := by
  have hg := h.geom
  have hf := (F_cont h).const_mul (2 * angularM N 0)
  have he := transfer h i (s := Set.univ) MeasurableSet.univ (fun _ _ _ => Iff.rfl)
    (U := fun _ => 1) measurable_const (fun _ _ _ => rfl) (hg.finite.const_mul 1).integrableOn hf
    (by
      intro v hv hz hne
      have hD : Deleted i v := ⟨fun j => by
        by_cases hj : j = i
        · simp [hj,hz]
        exact (hv j hj).le,hz,hne⟩
      have hb := ConeTransfer.band hg hD
      simp only [one_mul,Measure.restrict_univ]
      exact angularKernel_whole (by exact_mod_cast (show 1 < (N:ℝ) by linarith [h.dim]))
        (sub_pos.mp (SignedTangent.rad_pos h.hn hb)))
  simp only [raySection_univ,one_mul,h.full,expect] at he
  unfold expect F
  simp only [mul_assoc,integral_const_mul,mul_div_assoc] at he ⊢
  exact he

/-- The positive cone is the average of the positive ray with the same
Jacobian and true-law normalizer. -/
theorem paid_integral (i : Fin N) :
    (∫ w in positiveCone N, gauss (regularForm N K) w) =
      factor p * (mass p K * expect p K (G p K)) := by
  have he := transfer h i (s := Set.Ioi 0) measurableSet_Ioi
    (fun _ hr _ => mul_pos_iff_of_pos_left hr) (U := fun _ => 1) measurable_const
    (fun _ _ _ => rfl) (h.geom.finite.const_mul 1).integrableOn (G_cont h)
    (by intro v _ _ _; simp only [one_mul]; rfl)
  unfold G
  simpa only [raySection_Ioi,one_mul,h.full] using he

lemma G_pos : 0 < expect p K (G p K) := by
  have hi := h.geom.finite
  rw [h.full] at hi
  have hm := density_mass_pos hi
  rw [paid_integral h 0] at hm
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hm (factor_pos _).le) h.mass_pos.le

theorem price :
    regularPrice N K / N = 2 * angularM N 0 * expect p K (F p K) / expect p K (G p K) := by
  have hi := h.geom.finite
  rw [h.full] at hi
  rw [regularPrice,← freed_price hi,paid_integral h 0]
  simp only [freed_integral h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ := h.mass_pos
  have h₂ := factor_pos p
  have h₃ := G_pos h
  have h₄ := h.hn
  field_simp

omit h in
theorem cap_tail {n : ℕ} (hn : 3 < (n:ℝ)) {t : ℝ} (ht : t ∈ SignedTangent.band n) :
    SignedPerpLaw.tail n (t/√(n:ℝ)) = angularM n t / (2 * angularM n 0 * angularG₀ n t) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0,by exact_mod_cast hn'⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [Module.finrank_eq_card_basis o.toBasis,Fintype.card_fin]
  have hu : ‖o i‖ = 1 := o.orthonormal.1 i
  rw [← SignedPerpLaw.zonal_tail_unit hd hn hu,
    SignedPair.zonal_tail hn hd _ hu ht,SignedCutoff.sphericalTail]
  have hnorm := ChartConcentration.q_total (show 3 < n by exact_mod_cast hn)
  have hw : 0 < angularTailWeight n t :=
    mul_pos (div_pos (SignedTangent.rad_pos hn' ht) hn') (SignedTangent.f_pos hn' ht)
  rw [hnorm,← angular_tail_mass hn ht,← angular_tail_price hn ht,mul_div_mul_left _ _ hw.ne']

/-- Exact normalized regular-cone price (sig:price). At the unique tangent
threshold `t`, the denominator and numerator are normalized by their values
at the corresponding reference direction. -/
theorem price_ratio {t : ℝ} (ht : t ∈ SignedTangent.band N) :
    SignedPerpLaw.tail N (t/√(N:ℝ)) * regularPrice N K / N =
      (expect p K (F p K) / angularG₀ N t) / (expect p K (G p K) / angularM N t) := by
  have h₀ : 0 < angularM N 0 :=
    angularM_zero_pos (by exact_mod_cast (show 1 < (N:ℝ) by linarith [h.dim]))
  have h₁ := mass_pos_ray h.dim ht
  have h₂ := G_pos h
  have h₃ : 0 < angularG₀ N t := rpow_pos_of_pos
    (sub_pos.mpr ((div_lt_one h.hn).mpr (sub_pos.mp (SignedTangent.rad_pos h.hn ht)))) _
  rw [mul_div_assoc,price h,cap_tail h.dim ht]
  field_simp

/-- Only an integral test for the true law remains in `FrameTest.regular`. -/
theorem regular {q₀ t δ₀ : ℝ} (ht : t ∈ SignedTangent.band N)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ)))
    (test : expect p K (F p K) / angularG₀ N t ≤
      (1 + δ₀) * (expect p K (G p K) / angularM N t)) :
    q₀ * regularPrice N K / N - 1 ≤ δ₀ := by
  rw [hq,price_ratio h ht,sub_le_iff_le_add,add_comm δ₀,
    div_le_iff₀ (div_pos (G_pos h) (mass_pos_ray h.dim ht))]
  exact test

private def response (n : ℕ) (x : ℝ) := SignedTangent.L n x / SignedTangent.H n x

private lemma response_cont :
    ContinuousOn (response N) (SignedTangent.band N) := by
  have hm : 2 < (N:ℝ) := by linarith [h.dim]
  have hc : ContinuousOn (SignedTangent.R N N) (SignedTangent.band N) :=
    (SignedTangent.q_cont N hm).continuousOn.div
      (SignedTangent.J_cont N hm).continuousOn (fun _ hx =>
        (SignedTangent.J_pos h.hn hm hx).ne')
  refine (show ContinuousOn (fun x => 1-((N:ℝ)-1)/N*x*SignedTangent.R N N x)
    (SignedTangent.band N) from continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).mul hc)).congr ?_
  intro x hx
  rw [response,SignedTangent.L_formula,mul_div_cancel_left₀ _ (SignedTangent.H_pos h.dim hx).ne']

private def coef (p : ℕ) (K : ℝ) := √K / (1-1/((p+1:ℕ):ℝ))

private lemma coef_pos : 0 < coef p K :=
  div_pos (sqrt_pos.mpr h.hk) (sub_pos.mpr ((div_lt_one h.hn).mpr (by linarith [h.dim])))

private lemma response_eq {x : ℝ} (hx : x ∈ SignedTangent.band N) :
    (∫ y in Set.Ioi (0:ℝ), (√K * (x+y) * angularZ N x y -
      K * (√K * y * angularZ N x y)) * angularKernel N x y) =
      coef p K * (1-K*response N x) := by
  have hw : 0 < angularTailWeight N x :=
    mul_pos (div_pos (SignedTangent.rad_pos h.hn hx) h.hn) (SignedTangent.f_pos h.hn hx)
  have he := angular_tail_affine h.dim hx K (-K) 1 0
  simp only [add_zero,one_mul,neg_mul,neg_add_eq_sub] at he
  rw [← angular_tail_mass h.dim hx,mul_assoc] at he
  refine (mul_left_cancel₀ hw.ne' he).trans ?_
  have hu : 0 < 1-1/(N:ℝ) := sub_pos.mpr ((div_lt_one h.hn).mpr (by linarith [h.dim]))
  have hh := SignedTangent.H_pos h.dim hx
  have hm := angular_h_mass h.dim hx
  have hc : coef p K = angularM N x * (√K * SignedTangent.H N x) := by
    rw [coef,div_eq_iff hu.ne']
    linear_combination -√K * hm
  rw [hc,response]
  field_simp

/-- Under the true law the first-coefficient/first-coordinate ratio
averages to 1/K. This is the regular row-sum identity after conditioning. -/
theorem response_mean : expect p K (H p K) = 1/K := by
  let W := angularW (0 : Operator (Fin N)) d a K
  let U := fun i w => gram 0 d a (W w) i - K * W w i
  let f := fun x => coef p K * (1-K*response N x)
  have g := h.geom
  have hg := gram_continuous (0 : Operator (Fin N)) d a
  have hu (i : Fin N) : Good (U i) :=
    angular_good g (f := fun z => gram 0 d a z i - K * z i) (by fun_prop)
  have hi (i) := (homogeneous_gaussian_integral g.signed h.hn g.pos (hu i).scale
    (mean_int g (hu i))).1
  have he (i : Fin N) : (∫ w in positiveCone N, U i w * gauss Q w) =
      factor p * (mass p K * expect p K (fun v => f (X p K v))) := by
    rw [← raySection_Ioi i]
    refine transfer h i measurableSet_Ioi (fun _ hr _ => mul_pos_iff_of_pos_left hr)
      (hu i).meas (hu i).scale (by rw [raySection_Ioi]; exact hi i)
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_const.mul (response_cont h)))) ?_
    intro v hv hz hne
    have hD : Deleted i v := ⟨fun j => by
      by_cases hj : j = i
      · simp [hj,hz]
      exact (hv j hj).le,hz,hne⟩
    refine Eq.trans ?_ (response_eq h (ConeTransfer.band g hD))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with y hy
    obtain ⟨_,hY,hX,_⟩ := ray_coords g hD hy
    change (gram 0 d a (W (along 0 K i v y)) i - K * W (along 0 K i v y) i)*_ = _
    unfold W
    rw [hY,hX]
    rfl
  have hz : ∑ i, (∫ w in positiveCone N, U i w * gauss Q w) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    have hu' (w) : ∑ i, U i w = 0 := by
      simp only [U,gram,LinearMap.zero_apply,Pi.zero_apply,zero_add,sum_sub_distrib,
        sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith only [congrArg (fun r => r * ∑ i, W w i) h.row]
    simp only [← sum_mul,hu',zero_mul,integral_zero]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hz
  have hzero : expect p K (fun v => f (X p K v)) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h.hn.ne')).resolve_left
      (factor_pos _).ne')).resolve_left h.mass_pos.ne'
  have hint := (integrable_true h (response_cont h)).integrableOn (s := positiveCone p)
  unfold expect f at hzero
  simp only [mul_assoc,sub_mul,one_mul,integral_const_mul,
    integral_sub h.integrable.integrableOn (hint.const_mul K)] at hzero
  have hn := (div_eq_zero_iff.mp hzero).resolve_right h.mass_pos.ne'
  have hn' := (mul_eq_zero.mp hn).resolve_left (coef_pos h).ne'
  rw [expect,div_eq_div_iff h.mass_pos.ne' h.hk.ne']
  unfold H mass
  unfold response at hn'
  linarith only [hn']

/-- The reference direction is realized inside the same range of V as the
true law. Its abscissa is forced by uniqueness of the tangent threshold. -/
theorem reference {t : ℝ} (ht : t ∈ SignedTangent.band N) (ht₀ : 0 < t)
    (he : SignedTangent.H N t = K * SignedTangent.L N t) :
    ∃ v ∈ Set.Icc (1:ℝ) p, H p K v = 1/K ∧ X p K v = t ∧
      SignedPerpLaw.tail N (t/√(N:ℝ)) * regularPrice N K / N =
        (expect p K (F p K) / F p K v) / (expect p K (G p K) / G p K v) := by
  have hp : 0 < p := by exact_mod_cast h.hp
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hc : Convex ℝ (positiveCone p) := by
    intro b hb c hc r u hr hu hsum i
    change 0 < r*b i + u*c i
    rcases hr.eq_or_lt with hr|hr
    · rw [← hr,zero_mul,zero_add]
      exact mul_pos (by linarith) (hc i)
    exact add_pos_of_pos_of_nonneg (mul_pos hr (hb i)) (mul_nonneg hu (hc i).le)
  have hs := hc.isConnected ⟨fun _ => 1,fun _ => zero_lt_one⟩
  have hv : ContinuousOn (V (p := p)) (positiveCone p) := by
    unfold V
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    exact fun b hb => (sq_pos_of_pos (sum_pos (fun i _ => hb i) univ_nonempty)).ne'
  have hx : ContinuousOn (fun b : Fin p → ℝ => X p K (V b)) (positiveCone p) := by
    unfold X
    refine ContinuousOn.sqrt (continuousOn_const.div
      (continuousOn_const.add ((continuousOn_const.mul hv).div_const _)) ?_)
    exact fun b _ => (add_pos_of_pos_of_nonneg h.ha (div_nonneg
      (mul_nonneg h.hd.le (V_nonneg b)) h.hp.le)).ne'
  have hf : ContinuousOn (fun b => H p K (V b)) (positiveCone p) :=
    (response_cont h).comp hx (fun b _ => X_band h (V_nonneg b))
  obtain ⟨b,hb,heq⟩ := exists_eq_const_mul_setIntegral_of_nonneg hs open_positiveCone.measurableSet
    hf h.integrable.integrableOn (integrable_true h (response_cont h)).integrableOn
    (fun _ _ => (exp_pos _).le)
  have hr : H p K (V b) = 1/K := by
    rw [← response_mean h,expect,heq]
    exact (mul_div_cancel_right₀ _ h.mass_pos.ne').symm
  have hband := X_band h (V_nonneg b)
  have hpos : 0 < X p K (V b) := by
    rw [X_direction h b hb]
    have h₀ : 0 < ∑ i, b i := sum_pos (fun i _ => hb i) univ_nonempty
    have h₁ : 0 < form p K b := by
      rw [form_eq]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h.hd.le (by positivity))
        (mul_pos h.ha (sq_pos_of_pos h₀))
    exact div_pos (mul_pos (mul_pos (sqrt_pos.mpr h.hn) h.ha) h₀) (sqrt_pos.mpr h₁)
  have he' : SignedTangent.H N (X p K (V b)) = K * SignedTangent.L N (X p K (V b)) := by
    have eq := (div_eq_div_iff (SignedTangent.H_pos h.dim hband).ne' h.hk.ne').mp hr
    linarith only [eq]
  have ht' := (SignedTangent.threshold h.dim h.lower h.upper).unique
    ⟨hband,hpos,he'⟩ ⟨ht,ht₀,he⟩
  refine ⟨V b,V_bounds b hb hp,hr,ht',?_⟩
  rw [price_ratio h ht,F,G,ht']

/-- An unnormalized one-coordinate factor of the comparison product law. -/
def bell (p : ℕ) (K m x : ℝ) :=
  exp (-(regularD (p+1:ℕ) K * x^2)/2 - (K-1)*m*x)

def product (p : ℕ) (K m : ℝ) (f : (Fin p → ℝ) → ℝ) :=
  (∫ b in positiveCone p, f b * ∏ i, bell p K m (b i)) /
    (∫ x in Set.Ioi (0:ℝ), bell p K m x)^p

def tilt (p : ℕ) (K m : ℝ) (b : Fin p → ℝ) :=
  exp (-(regularA (p+1:ℕ) K * ((∑ i, b i) - p*m)^2)/2)

def normalizer (p : ℕ) (K m : ℝ) := product p K m (tilt p K m)

variable {m : ℝ}

private lemma bell_integrable (hm : 0 < m) : IntegrableOn (bell p K m) (Set.Ioi 0) := by
  refine (integrable_exp_neg_mul_sq (half_pos h.hd)).integrableOn.mono'
    (show Continuous (bell p K m) by unfold bell; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [bell,Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
  linarith only [mul_pos (mul_pos (sub_pos.mpr h.lower) hm) hx']

lemma bell_mass_pos (hm : 0 < m) : 0 < ∫ x in Set.Ioi (0:ℝ), bell p K m x := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (show 0 < bell p K m x from exp_pos _).le)
    (bell_integrable h hm)).mpr ?_
  rw [show Function.support (bell p K m) = Set.univ from
    Set.eq_univ_of_forall fun _ => (exp_pos _).ne',Set.univ_inter]
  exact isOpen_Ioi.measure_pos volume ⟨1,zero_lt_one⟩

omit h in
theorem product_factors (p : ℕ) (K m : ℝ) (f : Fin p → ℝ → ℝ) :
    product p K m (fun b => ∏ i, f i (b i)) =
      ∏ i, ((∫ x in Set.Ioi (0:ℝ), f i x * bell p K m x) /
        (∫ x in Set.Ioi (0:ℝ), bell p K m x)) := by
  have hs : positiveCone p = Set.univ.pi (fun _ : Fin p => Set.Ioi (0:ℝ)) := by
    ext x; simp [positiveCone,Set.mem_pi]
  unfold product
  simp_rw [← prod_mul_distrib]
  rw [hs,volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => f i x * bell p K m x),prod_div_distrib,prod_const,card_univ,Fintype.card_fin]

lemma product_one (hm : 0 < m) : product p K m (fun _ => 1) = 1 := by
  have he := product_factors p K m (fun _ _ => 1)
  simpa only [prod_const_one,one_mul,div_self (bell_mass_pos h hm).ne'] using he

lemma tilt_eq (hm : 0 < m) (b : Fin p → ℝ) :
    tilt p K m b =
      exp (-((p:ℝ)*((K-1)*m^2)*(((∑ i,b i/m)/p)-1)^2)/2) := by
  have hp := h.hp
  unfold tilt regularA
  rw [← sum_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  congr 1
  field_simp

lemma tilt_product (m : ℝ) (b : Fin p → ℝ) :
    tilt p K m b * (∏ i, bell p K m (b i)) =
      exp (-((p:ℝ)*(K-1)*m^2)/2) * gauss (form p K) b := by
  have hp := h.hp
  unfold tilt bell SphericalCovering.density
  rw [← Real.exp_sum,← exp_add,← exp_add,sum_sub_distrib,← sum_div,sum_neg_distrib,
    ← mul_sum,← mul_sum,form_eq]
  congr 1
  unfold regularA
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  ring

private lemma tilted_integral (m : ℝ) (f : ℝ → ℝ) :
    product p K m (fun b => f (V b) * tilt p K m b) =
      exp (-((p:ℝ)*(K-1)*m^2)/2) * (mass p K * expect p K f) /
        (∫ x in Set.Ioi (0:ℝ), bell p K m x)^p := by
  unfold product expect
  rw [mul_div_cancel₀ _ h.mass_pos.ne',← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with b
  rw [mul_assoc,tilt_product h,mul_left_comm]

lemma normalizer_eq (m : ℝ) :
    normalizer p K m = exp (-((p:ℝ)*(K-1)*m^2)/2) * mass p K /
      (∫ x in Set.Ioi (0:ℝ), bell p K m x)^p := by
  have he := tilted_integral h m (fun _ => 1)
  rw [show expect p K (fun _ => 1) = 1 by
    simp only [expect,one_mul]
    exact div_self h.mass_pos.ne'] at he
  simpa only [one_mul,mul_one,normalizer] using he

lemma normalizer_pos (hm : 0 < m) : 0 < normalizer p K m := by
  rw [normalizer_eq h]
  exact div_pos (mul_pos (exp_pos _) h.mass_pos) (pow_pos (bell_mass_pos h hm) _)

/-- Exact change of law (sig:norm). The completion of the square is
valid for every positive trial mean, hence in particular at the fixed point. -/
theorem product_transfer (hm : 0 < m) (f : ℝ → ℝ) :
    expect p K f = product p K m (fun b => f (V b) * tilt p K m b) / normalizer p K m := by
  rw [eq_div_iff (normalizer_pos h hm).ne']
  rw [tilted_integral h,normalizer_eq h]
  ring

/-- The regular price comparison may equally be checked on independent
one-coordinate factors: the normalization of the tilt cancels. -/
theorem regular_product {t q₀ δ₀ : ℝ} (ht : t ∈ SignedTangent.band N)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ))) (hm : 0 < m)
    (test : product p K m (fun b => F p K (V b) * tilt p K m b) / angularG₀ N t ≤
      (1+δ₀) * (product p K m (fun b => G p K (V b) * tilt p K m b) / angularM N t)) :
    q₀ * regularPrice N K / N - 1 ≤ δ₀ := by
  apply regular h ht hq
  rw [product_transfer h hm,product_transfer h hm (G p K),div_right_comm,
    div_right_comm _ (normalizer p K m),← mul_div_assoc]
  exact div_le_div_of_nonneg_right test (normalizer_pos h hm).le

def zeroMoment (p : ℕ) (K m : ℝ) := ∫ x in Set.Ioi (0:ℝ), bell p K m x
def firstMoment (p : ℕ) (K m : ℝ) := ∫ x in Set.Ioi (0:ℝ), x * bell p K m x

private lemma bell_dom {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    bell p K m x ≤ exp (-(d/2)*x^2) := by
  rw [bell,exp_le_exp]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h.lower.le) hm) hx]

private lemma continuous_moment {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x > 0, 0 ≤ f x)
    (hint : Integrable (fun x => f x * exp (-(d/2)*x^2))) :
    ContinuousOn (fun m => ∫ x in Set.Ioi (0:ℝ), f x * bell p K m x) (Set.Ici (0:ℝ)) ∧
    ∀ m ≥ 0, IntegrableOn (fun x => f x * bell p K m x) (Set.Ioi 0) := by
  have hc (m : ℝ) : Continuous (fun x => f x * bell p K m x) := by unfold bell; fun_prop
  have hb (m : ℝ) (hm : 0 ≤ m) :
      ∀ᵐ x ∂volume.restrict (Set.Ioi (0:ℝ)), ‖f x * bell p K m x‖ ≤ f x * exp (-(d/2)*x^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
    have hx' : 0 < x := hx
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x hx') (show 0 ≤ bell p K m x from (exp_pos _).le))]
    exact mul_le_mul_of_nonneg_left (bell_dom h hm hx'.le) (hf₀ _ hx')
  constructor
  · exact continuousOn_of_dominated (fun m _ => (hc m).aestronglyMeasurable) hb
      hint.integrableOn (Filter.Eventually.of_forall fun _ =>
        (show Continuous (fun m => f _ * bell p K m _) by unfold bell; fun_prop).continuousOn)
  exact fun m hm => hint.integrableOn.mono' (hc m).aestronglyMeasurable (hb m hm)

private lemma first_data :
    ContinuousOn (firstMoment p K) (Set.Ici (0:ℝ)) ∧
    ∀ m ≥ 0, IntegrableOn (fun x => x * bell p K m x) (Set.Ioi 0) := by
  refine continuous_moment h continuous_id (fun _ hx => hx.le) ?_
  simpa only [Real.rpow_one,id_eq] using integrable_rpow_mul_exp_neg_mul_sq
    (half_pos h.hd) (show (-1:ℝ) < 1 by norm_num)

private lemma zero_data :
    ContinuousOn (zeroMoment p K) (Set.Ici (0:ℝ)) ∧
    ∀ m ≥ 0, IntegrableOn (bell p K m) (Set.Ioi 0) := by
  have he := continuous_moment h (f := fun _ => 1) continuous_const (fun _ _ => zero_le_one)
    (by simpa only [one_mul] using integrable_exp_neg_mul_sq (half_pos h.hd))
  unfold zeroMoment
  simpa only [one_mul] using he

private lemma move_mean {u v z : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    firstMoment p K v - z * zeroMoment p K v ≤
      exp (-((K-1)*(v-u)*z)) * (firstMoment p K u - z * zeroMoment p K u) := by
  let J := fun w x => x * bell p K w x - z * bell p K w x
  have hi (w : ℝ) (hw : 0 ≤ w) : IntegrableOn (J w) (Set.Ioi 0) :=
    ((first_data h).2 w hw).sub (((zero_data h).2 w hw).const_mul z)
  have he (w : ℝ) (hw : 0 ≤ w) :
      firstMoment p K w - z * zeroMoment p K w = ∫ x in Set.Ioi (0:ℝ), J w x := by
    rw [firstMoment,zeroMoment,← integral_const_mul,
      ← integral_sub ((first_data h).2 w hw) (((zero_data h).2 w hw).const_mul z)]
  have hv := hu.trans huv
  rw [he v hv,he u hu,← integral_const_mul]
  apply integral_mono (hi v hv) ((hi u hu).const_mul _)
  intro x
  change J v x ≤ _ * J u x
  unfold J
  have hbell : bell p K v x = exp (-((K-1)*(v-u)*x)) * bell p K u x := by
    unfold bell
    rw [← exp_add]
    congr 1
    ring
  rw [← sub_mul,← sub_mul,hbell,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have hk := mul_nonneg (sub_nonneg.mpr h.lower.le) (sub_nonneg.mpr huv)
  rw [mul_comm (exp _)]
  rcases le_total z x with hz|hz
  · exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hk))) (sub_nonneg.mpr hz)
  exact mul_le_mul_of_nonpos_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hk))) (sub_nonpos.mpr hz)

/-- The self-consistent mean of the comparison product law exists and is
unique, without a derivative-under-the-integral assumption. -/
theorem mean_exists : ∃! m : ℝ, 0 < m ∧ firstMoment p K m = m * zeroMoment p K m := by
  have h₀ : 0 < zeroMoment p K 0 := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (show 0 < bell p K 0 x from exp_pos _).le)
      ((zero_data h).2 0 le_rfl)).mpr ?_
    rw [show Function.support (bell p K 0) = Set.univ from
      Set.eq_univ_of_forall fun _ => (exp_pos _).ne',Set.univ_inter]
    exact isOpen_Ioi.measure_pos volume ⟨1,zero_lt_one⟩
  have h₁ : 0 < firstMoment p K 0 := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((first_data h).2 0 le_rfl)).mpr ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi («a» := (0:ℝ)))] with x hx
      exact (mul_pos (show 0 < x from hx) (exp_pos _)).le
    refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume
      (show (Set.Ioi (0:ℝ)).Nonempty from ⟨1,zero_lt_one⟩)) (measure_mono ?_)
    intro x hx
    exact ⟨(mul_pos (show 0 < x from hx) (exp_pos _)).ne',hx⟩
  let M := firstMoment p K 0 / zeroMoment p K 0
  have hM : 0 < M := div_pos h₁ h₀
  let J := fun m => firstMoment p K m - m * zeroMoment p K m
  have hJ : ContinuousOn J (Set.Icc 0 M) := ((first_data h).1.sub
    (continuousOn_id.mul (zero_data h).1)).mono Set.Icc_subset_Ici_self
  have hleft : 0 < J 0 := by simpa only [J,zero_mul,sub_zero] using h₁
  have hright : J M ≤ 0 := by
    have e := move_mean h (z := M) le_rfl hM.le
    rw [show M * zeroMoment p K 0 = firstMoment p K 0 from div_mul_cancel₀ _ h₀.ne',
      sub_self,mul_zero] at e
    exact e
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc' hM.le hJ (show (0:ℝ) ∈ Set.Icc (J M) (J 0) from
    ⟨hright,hleft.le⟩)
  have hp : 0 < m := hm.1.lt_of_ne (fun h₀ => hleft.ne' (h₀.symm ▸ he))
  have he' : firstMoment p K m = m * zeroMoment p K m := sub_eq_zero.mp he
  have unique {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
      (h₁ : firstMoment p K u = u * zeroMoment p K u)
      (h₂ : firstMoment p K v = v * zeroMoment p K v) : u = v := by
    have h₃ := move_mean h (z := v) hu.le huv
    rw [h₁,h₂,sub_self,← sub_mul] at h₃
    have h₄ := nonneg_of_mul_nonneg_right h₃ (exp_pos _)
    exact le_antisymm huv (sub_nonneg.mp (nonneg_of_mul_nonneg_left h₄ (bell_mass_pos h hu)))
  refine ⟨m,⟨hp,he'⟩,?_⟩
  rintro z ⟨hz,hez⟩
  rcases le_total z m with hzm|hzm
  · exact unique hz hzm hez he'
  exact (unique hp hzm he' hez).symm

end SphericalCovering.SignedRegularCone

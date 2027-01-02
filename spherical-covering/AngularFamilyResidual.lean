module

public import AngularFamilyDeriv
public import AngularFamilyProof
public import AngularFamilyJet
public import AngularRootGuideTail
public import AngularRootMiddleTail

/-! The signed second residual of the dimension-46 family. The order-1122
route uses the exact power rows in z, so it needs neither interpolation in
the dimension nor a new fit in K. Only errors, not the large cancelling
terms of the residual, are estimated by absolute values. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal Exterior.C14 IntegerMatrix Real Set Finset
open Filter Topology
local notation "I" => Icc (0:ℝ) 2.33
local notation "A" => Icc (6:ℝ) 7
local notation "ε" => ((1:ℝ)/10^100)
variable {K r z : ℝ} {k j : ℕ}

private def modest (p : List (List ℤ)) :=
  p.all fun row => row.all fun v => decide (|v| ≤ 10^20 * den)

private lemma inputs : modest h ∧ modest c := by decide +kernel

private lemma decoded {p : List (List ℤ)} (hp : modest p) (hk : K ∈ A) (k : ℕ) :
    |decode p K k| ≤ 10^22 := by
  have hd : (0:ℝ) < den := by norm_num [den]
  have h₁ : (p[k]?.getD []).all (fun v => decide (|v| ≤ 10^20 * den)) = true := by
    cases he : p[k]? with
    | none => rfl
    | some row => exact List.all_eq_true.mp hp row (List.mem_of_getElem? he)
  unfold decode
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b := ∑ _i ∈ range 23, (10:ℝ)^20) (sum_le_sum fun i _ => ?_) (by norm_num)
  have h₂ : |(p[k]?.getD [])[i]?.getD 0| ≤ 10^20 * den := by
    cases he : (p[k]?.getD [])[i]? with
    | none => norm_num [den]
    | some v => exact of_decide_eq_true (List.all_eq_true.mp h₁ v (List.mem_of_getElem? he))
  rw [abs_mul,abs_pow]
  apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr (parameter hk)))).trans
  rw [coeff₂,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact_mod_cast h₂

/-- One absolute allowance for both the function and its radial derivative. -/
private structure Bound (r a : ℝ) (f : ℝ → ℝ) : Prop where
  diff : DifferentiableAt ℝ f r
  val : |f r| ≤ a
  slope : |deriv f r| ≤ a

namespace Bound
variable {f g : ℝ → ℝ} {a b : ℝ}

private lemma mono (hf : Bound r a f) (h : a ≤ b) : Bound r b f :=
  ⟨hf.diff,hf.val.trans h,hf.slope.trans h⟩

private lemma sub (hf : Bound r a f) (hg : Bound r b g) : Bound r (a+b) (fun y => f y-g y) := by
  refine ⟨hf.diff.sub hg.diff,(abs_sub _ _).trans (add_le_add hf.val hg.val),?_⟩
  rw [deriv_fun_sub hf.diff hg.diff]
  exact (abs_sub _ _).trans (add_le_add hf.slope hg.slope)

private lemma add (hf : Bound r a f) (hg : Bound r b g) : Bound r (a+b) (fun y => f y+g y) := by
  refine ⟨hf.diff.add hg.diff,(abs_add_le _ _).trans (add_le_add hf.val hg.val),?_⟩
  rw [deriv_fun_add hf.diff hg.diff]
  exact (abs_add_le _ _).trans (add_le_add hf.slope hg.slope)

private lemma scale (hf : Bound r a f) {c : ℝ} (hc : |c| ≤ b) : Bound r (b*a) (fun y => c*f y) := by
  refine ⟨hf.diff.const_mul _,?_,?_⟩
  · rw [abs_mul]; exact mul_le_mul hc hf.val (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [(hf.diff.hasDerivAt.const_mul c).deriv,abs_mul]
  exact mul_le_mul hc hf.slope (abs_nonneg _) ((abs_nonneg _).trans hc)

private lemma mul (hf : Bound r a f) (hg : Bound r b g) : Bound r (a*b+a*b) (fun y => f y*g y) := by
  have ha := (abs_nonneg _).trans hf.val
  have hb := (abs_nonneg _).trans hg.val
  refine ⟨hf.diff.mul hg.diff,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hf.val hg.val (abs_nonneg _) ha).trans (le_add_of_nonneg_right (mul_nonneg ha hb))
  rw [(hf.diff.hasDerivAt.fun_mul hg.diff.hasDerivAt).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hf.slope hg.val (abs_nonneg _) ha)
    (mul_le_mul hf.val hg.slope (abs_nonneg _) ha)

private lemma sum {l : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ i ∈ range l, Bound r a (f i)) :
    Bound r (l*a) (fun y => ∑ i ∈ range l, f i y) := by
  have hd := HasDerivAt.fun_sum fun i hi => (hf i hi).diff.hasDerivAt
  refine ⟨hd.differentiableAt,?_,?_⟩
  · exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => (hf i hi).val).trans_eq
      (by rw [sum_const,card_range,nsmul_eq_mul]))
  rw [hd.deriv]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => (hf i hi).slope).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul]))

end Bound

private lemma power (hr : r ∈ I) (hk : k ≤ 30) : Bound r (30*3^30) (fun y => y^k) := by
  have le (i : ℕ) (hi : i ≤ 30) : |r^i| ≤ 3^30 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (show |r| ≤ 3 by
      rw [abs_of_nonneg hr.1]; linarith only [hr.2]) i).trans (pow_le_pow_right₀ (by norm_num) hi)
  refine ⟨(hasDerivAt_pow k r).differentiableAt,(le k hk).trans (by norm_num),?_⟩
  rw [(hasDerivAt_pow k r).deriv,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul (by exact_mod_cast hk) (le _ (by omega)) (abs_nonneg _) (by norm_num)

private lemma weight (hk : K ∈ A) (hi : k ≤ 30) (j : ℕ) :
    |Family.w 46 K k j| ≤ 2^30 := by
  have hs : |(K-1)/((↑(46:ℕ):ℝ)-1)| ≤ 1 := by
    push_cast
    exact abs_le.mpr (by constructor <;> linarith only [hk.1,hk.2])
  rw [Family.w,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (k.choose j) : (0:ℝ) ≤ k.choose j)]
  apply (mul_le_of_le_one_left (Nat.cast_nonneg (k.choose j)) (pow_le_one₀ (abs_nonneg _) hs)).trans
  exact_mod_cast (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right (by decide) hi)

/-- Signed linear form, evaluated either on exact fields, Taylor polynomials
or the errors. X is the partial derivative of M before the diagonal restriction. -/
def partialForm (K : ℝ) (G : ℝ → ℝ) (M X : ℕ → ℕ → ℝ → ℝ) (r : ℝ) :=
  family.L K*G r - X 0 0 r + ∑ k ∈ range 31, ∑ j ∈ range (k+1),
    Family.w 46 K k j * r^(k-j) * ((K-1)*family.h K k*X (k+1) (j+1) r -
      r*family.h K k*X (k+1) j r - family.c K k*M (k+1) j r)

private lemma form_sub (K : ℝ) (G H : ℝ → ℝ) (M X N Y : ℕ → ℕ → ℝ → ℝ) :
    (fun r => partialForm K G M X r - partialForm K H N Y r) =
      partialForm K (fun r => G r-H r) (fun m j r => M m j r-N m j r)
        (fun m j r => X m j r-Y m j r) := by
  funext r
  unfold partialForm
  rw [add_sub_add_comm,← sum_sub_distrib]
  apply congrArg₂ (· + ·) (by ring)
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

private lemma form_bound {G : ℝ → ℝ} {M X : ℕ → ℕ → ℝ → ℝ} (hk : K ∈ A) (hr : r ∈ I)
    (hg : Bound r ε G) (hm : ∀ m ≤ 31, ∀ j ≤ m, Bound r ε (M m j) ∧ Bound r ε (X m j)) :
    Bound r (1/10^40) (partialForm K G M X) := by
  have hl : |family.L K| ≤ 1 := by
    rw [abs_of_pos (L_pos hk)]; exact (L_bounds hk).2.le.trans (by norm_num)
  have hs : |K-1| ≤ 6 := abs_le.mpr (by constructor <;> linarith only [hk.1,hk.2])
  have hv : Bound r 3 (fun y => y) := by
    refine ⟨(hasDerivAt_id' r).differentiableAt,?_,?_⟩
    · rw [abs_of_nonneg hr.1]; linarith only [hr.2]
    rw [(hasDerivAt_id' r).deriv]; norm_num
  have term (k : ℕ) (hi : k ∈ range 31) (j : ℕ) (hj : j ∈ range (k+1)) :
      Bound r (1/10^44) (fun y => Family.w 46 K k j * y^(k-j) *
        ((K-1)*family.h K k*X (k+1) (j+1) y - y*family.h K k*X (k+1) j y -
          family.c K k*M (k+1) j y)) := by
    have h₁ : k ≤ 30 := Nat.le_of_lt_succ (mem_range.mp hi)
    have h₂ : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    have hh : |family.h K k| ≤ 10^22 := decoded inputs.1 hk k
    have hc : |family.c K k| ≤ 10^22 := decoded inputs.2 hk k
    obtain ⟨m₀,m₁⟩ := hm (k+1) (by omega) j (by omega)
    have m₂ := (hm (k+1) (by omega) (j+1) (by omega)).2
    have hw := (power hr (by omega : k-j ≤ 30)).scale (weight hk h₁ j)
    have h₃ := hw.mul ((((m₂.scale hh).scale hs).sub (hv.mul (m₁.scale hh))).sub (m₀.scale hc))
    simp only [mul_assoc] at h₃ ⊢
    exact h₃.mono (by norm_num)
  have row (k : ℕ) (hi : k ∈ range 31) := (Bound.sum (term k hi)).mono
    (show ((k+1:ℕ):ℝ)*(1/10^44) ≤ 31*(1/10^44) from mul_le_mul_of_nonneg_right
      (by exact_mod_cast mem_range.mp hi) (by norm_num))
  exact (((hg.scale hl).sub (hm 0 (by decide) 0 le_rfl).2).add (Bound.sum row)).mono (by norm_num)

def taylorUx (K : ℝ) := partialForm K (deriv (C16.Gseries 46 1122))
  (fun m j => series 46 m j 1122) (fun m j => deriv (series 46 m j 1122))

private lemma radial_band (hr : r ∈ I) : r ∈ SignedTangent.band (↑(46:ℕ):ℝ) :=
  ⟨(neg_neg_of_pos (sqrt_pos.mpr (by norm_num : (0:ℝ) < (↑(46:ℕ):ℝ)))).trans_le hr.1,
    hr.2.trans_lt (lt_sqrt_of_sq_lt (by norm_num))⟩

private lemma taylor_error (hk : K ∈ A) (hr : r ∈ I) :
    Bound r (1/10^40) (fun y => family.axisUx 46 K y-taylorUx K y) := by
  have hx : r ∈ Icc (-3.5:ℝ) 3.5 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h₀ : family.axisUx 46 K = partialForm K (Gx 46)
      (fun m j y => moment 46 y m j) (fun m j y => Family.momentX 46 y m j) := by
    funext y
    simp only [Family.axisUx,Family.uxTerm,partialForm,Family.momentX,Nat.cast_zero,zero_div,
      add_zero,neg_mul,one_mul,sub_neg_eq_add]
    rfl
  rw [h₀,taylorUx,form_sub]
  apply form_bound hk hr
  · have hp : 0 < 1-r^2/(↑(46:ℕ):ℝ) := sub_pos.mpr ((div_lt_one (by norm_num)).mpr
      (sub_pos.mp (SignedTangent.rad_pos (by norm_num) (radial_band hr))))
    obtain ⟨hd,hdd⟩ := guide_derivatives hp
    obtain ⟨_,hv,hs⟩ := guide_tail hx
    rw [hd.deriv] at hv
    rw [hdd.deriv] at hs
    have h₁ := C16.Gx_diff hp
    have h₂ := C16.Gseries_diff₂ 46 1121 r
    exact ⟨h₁.sub h₂,hv,by rw [deriv_fun_sub h₁ h₂]; exact hs⟩
  intro m hm j hj
  obtain ⟨_,_,hd,hdd⟩ := middle_diff hj hx
  obtain ⟨hv,hs,hss⟩ := middle_tail (by omega : m ≤ 33) hj hx
  refine ⟨⟨hd,hv,hs⟩,?_⟩
  have he : (fun y => Family.momentX 46 y m j-deriv (series 46 m j 1122) y) =ᶠ[𝓝 r]
      deriv (fun y => moment 46 y m j-series 46 m j 1122 y) := by
    filter_upwards [isOpen_Ioo.eventually_mem (radial_band hr)] with y hy
    exact ((moment_deriv (by norm_num) hy hj).fun_sub
      (series_deriv 46 m j 1121 y).differentiableAt.hasDerivAt).deriv.symm
  exact ⟨hdd.congr_of_eventuallyEq he,by rw [he.eq_of_nhds]; exact hs,by rw [he.deriv_eq]; exact hss⟩

/-- The actual Taylor truncation loss is under 10⁻⁴⁰ for the two signed
forms on the entire rectangle, not just the physical axis. -/
theorem taylor_bounds (hk : K ∈ A) (hr : r ∈ I) :
    |family.axisUx 46 K r - taylorUx K r| ≤ 1/10^40 ∧
    |family.axisUxR 46 K r - deriv (taylorUx K) r| ≤ 1/10^40 := by
  have he := taylor_error hk hr
  have h := family.axisUx_deriv (by norm_num) (radial_band hr) K
  have ht : DifferentiableAt ℝ (taylorUx K) r := by
    simpa only [sub_sub_cancel] using h.differentiableAt.fun_sub he.diff
  have hs := he.slope
  rw [deriv_fun_sub h.differentiableAt ht,h.deriv] at hs
  exact ⟨he.val,hs⟩

/-- Radial powers in rows, parameter powers in columns. Both degrees are
inclusive. The two signed scans use the same input, before differentiation. -/
structure ResidualTable where
  dr : ℕ
  dz : ℕ
  denominator : ℤ
  rows : List (List ℤ)

namespace ResidualTable
variable (p : ResidualTable)

def eval (K r : ℝ) := Transform.eval p.dr p.dz (coeff₂ p.denominator p.rows) r (2*K-13)

def passes (a b : ℤ) : Bool :=
  FamilyBox.scan p.dr p.dz p.denominator a (10^18) p.rows &&
  FamilyJet.scan₁ p.dr p.dz p.denominator b (10^18) p.rows

theorem sound {a b : ℤ} (h : p.passes a b = true) (hk : K ∈ A) (hr : r ∈ I) :
    |p.eval K r| ≤ (a:ℝ)/10^18 ∧ |deriv (p.eval K) r| ≤ (b:ℝ)/10^18 := by
  simp only [passes,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁⟩ := h
  unfold eval
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    And.intro (FamilyBox.sound h₀ hr (parameter hk)) (FamilyJet.sound₁ h₁ hr (parameter hk))

/-- An identity of signed polynomials, with a single absolute charge for
the discarded or rounded coefficients and their radial derivatives. In
particular the derivative table need not be fitted independently. -/
def Fits : Prop := ∀ K ∈ A, ∃ m : ℕ, ∃ e : ℕ → ℝ,
  (∑ i ∈ range m, |e i| * (2.33^i + (i:ℝ)*2.33^(i-1))) ≤ 2e-18 ∧
  ∀ r, taylorUx K r - p.eval K r = ∑ i ∈ range m, e i * r^i

private lemma approximation (hf : p.Fits) (hk : K ∈ A) (hr : r ∈ I) :
    |taylorUx K r-p.eval K r| ≤ 2e-18 ∧
    |deriv (taylorUx K) r-deriv (p.eval K) r| ≤ 2e-18 := by
  obtain ⟨m,e,he,h⟩ := hf K hk
  have hd : HasDerivAt (fun y => ∑ i ∈ range m, e i * y^i)
      (∑ i ∈ range m, e i * ((i:ℝ)*r^(i-1))) r :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i r).const_mul (e i)
  have hp : DifferentiableAt ℝ (p.eval K) r :=
    (FamilyJet.hasDerivAt_first p.dr p.dz p.denominator p.rows r (2*K-13)).differentiableAt
  have ht : DifferentiableAt ℝ (taylorUx K) r := by
    have h₀ : taylorUx K = fun y => (∑ i ∈ range m, e i*y^i) + p.eval K y :=
      funext fun y => (sub_eq_iff_eq_add.mp (h y))
    rw [h₀]
    exact hd.differentiableAt.add hp
  constructor
  · rw [h]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans he)
    rw [abs_mul,abs_pow,abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr.1 hr.2 _).trans
      (le_add_of_nonneg_right (by positivity))) (abs_nonneg _)
  rw [← deriv_fun_sub ht hp,funext h,hd.deriv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans he)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i),abs_pow,abs_of_nonneg hr.1]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 _)
    (Nat.cast_nonneg i)).trans (le_add_of_nonneg_left (by positivity))) (abs_nonneg _)

/-- Direct dimension-46 route: 112 and 14000 attounits for the signed
polynomial and its derivative, two more for coefficient replacement. -/
theorem partialX (hf : p.Fits) (hs : p.passes 112 14000 = true) (hk : K ∈ A) :
    Slope.One ((family.data 46 K).ux 46 K) 1.2e-16 2.5e-13 := by
  apply family.partialX (covers hk)
  intro r hr
  obtain ⟨h₀,h₁⟩ := taylor_bounds hk hr
  obtain ⟨e₀,e₁⟩ := p.approximation hf hk hr
  obtain ⟨b₀,b₁⟩ := p.sound hs hk hr
  constructor
  · linarith only [(abs_sub_abs_le_abs_sub _ _).trans h₀,(abs_sub_abs_le_abs_sub _ _).trans e₀,b₀]
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h₁,(abs_sub_abs_le_abs_sub _ _).trans e₁,b₁]

end ResidualTable

/-- The alternate uniform62 route has two channels: the signed partial
and its total radial derivative. Both are linear in the dimension weights. -/
def channel (d : Bool) (f : ℝ → ℝ) (r : ℝ) := if d then deriv f r else f r

/-- For the 88-node method, the stage errors are needed on the same
target slice as the concrete coefficients. Allow four partials per stage
on the diagonal, each charged the paper's uniform error of 2e-20. -/
structure Interpolation (p : Fin 88 → ResidualTable) where
  weight : Fin 88 → ℝ
  surrogate : ℝ → ℝ → ℝ
  surrogateNode : Fin 88 → ℝ → ℝ → ℝ
  trueNode : Fin 88 → ℝ → ℝ → ℝ
  norm : (∑ i, |weight i|) ≤ 14
  replace : ∀ K ∈ A, ∀ r ∈ I, ∀ d,
    |channel d (family.axisUx 46 K) r-channel d (surrogate K) r| ≤ 4*2e-20
  interpolate : ∀ K ∈ A, ∀ r ∈ I, ∀ d,
    |channel d (surrogate K) r - ∑ i, weight i * channel d (surrogateNode i K) r| ≤ 4*2e-20
  restore : ∀ i, ∀ K ∈ A, ∀ r ∈ I, ∀ d,
    |channel d (surrogateNode i K) r-channel d (trueNode i K) r| ≤ 4*2e-20
  spatial : ∀ i, ∀ K ∈ A, ∀ r ∈ I, ∀ d,
    |channel d (trueNode i K) r-channel d ((p i).eval K) r| ≤ 4*2e-20

namespace Interpolation
variable {p : Fin 88 → ResidualTable} (a : Interpolation p)

private lemma weighted {f : Fin 88 → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |f i| ≤ b) :
    |∑ i, a.weight i*f i| ≤ 14*b := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i, |a.weight i| * b) ?_ ?_)
  · exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right a.norm hb

/-- The replacement and interpolation on the target cost one charge each;
those at the nodes cost fourteen each. No cancellation in the node errors
is assumed, and the dimension weights need not have one sign. -/
theorem error (hk : K ∈ A) (hr : r ∈ I) (d : Bool) :
    |channel d (family.axisUx 46 K) r - ∑ i, a.weight i*channel d ((p i).eval K) r| ≤ 2.4e-18 := by
  have h₀ := (abs_sub_le _ _ _).trans
    (add_le_add (a.replace K hk r hr d) (a.interpolate K hk r hr d))
  have h₁ := a.weighted (by norm_num : (0:ℝ) ≤ 4*2e-20+4*2e-20)
    (f := fun i => channel d (a.surrogateNode i K) r-channel d ((p i).eval K) r)
    (fun i => (abs_sub_le _ _ _).trans
      (add_le_add (a.restore i K hk r hr d) (a.spatial i K hk r hr d)))
  simp only [mul_sub,sum_sub_distrib] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ h₁).trans (by norm_num))

include a in
theorem partialX (hs : ∀ i, (p i).passes 8 1000 = true) (hk : K ∈ A) :
    Slope.One ((family.data 46 K).ux 46 K) 1.2e-16 2.5e-13 := by
  apply family.partialX (covers hk)
  intro r hr
  have h₀ := a.error hk hr false
  have h₁ := a.error hk hr true
  have hx := radial_band hr
  simp only [channel,Bool.false_eq_true,↓reduceIte,(family.axisUx_deriv (by norm_num) hx K).deriv]
    at h₀ h₁
  have h (i) := (p i).sound (hs i) hk hr
  have b₀ := a.weighted (by norm_num : (0:ℝ) ≤ ((8:ℤ):ℝ)/10^18) (fun i => (h i).1)
  have b₁ := a.weighted (by norm_num : (0:ℝ) ≤ ((1000:ℤ):ℝ)/10^18) (fun i => (h i).2)
  constructor
  · linarith only [(abs_sub_abs_le_abs_sub _ _).trans h₀,b₀]
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans h₁,b₁]

end Interpolation
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

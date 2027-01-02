module

public import AngularAssembly
public import AngularBandsDiagonal
public import ExteriorConeAux
public import ExteriorConePrice
public import ExteriorConePositive

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands
open Exterior Exterior.Slope Exterior.Diagonal Real Set
open ConeTransfer (mass_pos_ray rayExcess_nonneg)
open Exterior.C16.Cone (diffAt diffAt_mul cost_exact priceNumerator aux_exact auxNumerator excess_formula)

variable {n : ℕ} {K T x t : ℝ} {R : Band}
local notation "I" => Icc (0 : ℝ) 1

private lemma second_diff (a x : ℝ) (f : ℝ → ℝ) :
    (x-a)^2 * diffAt a (diffAt a f) x = f x - f a - (x-a)*deriv f a := by
  rw [sq,mul_assoc,diffAt_mul,mul_sub,diffAt_mul,show diffAt a f a = deriv f a by simp [diffAt]]

namespace Data
variable (p : Data)

/-- The divided differences of the raw numerators require small corrections
from both masses. There is no interval division across `x = bT`. -/
def D (n : ℕ) (K T x : ℝ) :=
  let r := axis n K T
  diffAt r (diffAt r (p.U n K T)) x - p.error n K T * diffAt r (diffAt r (angularM n)) x -
    √K * p.g n K T * diffAt r (angularN n) x

def E (n : ℕ) (K T x : ℝ) :=
  let r := axis n K T
  diffAt r (p.V n K T) x - p.j n K T * diffAt r (angularM n) x

private def profile (hr : R.Covers n K) (h : p.Budgets n K) : Fields :=
  let he := (h.bounds hr).1
  let hg := (h.bounds hr).2.1
  let hj := (h.bounds hr).2.2
  { H := value p.degree p.H, C := value p.degree p.C, b := value p.degree p.B
    F := fun t => 1 + p.error n K (Kernel.clip t)
    g := fun t => p.g n K (Kernel.clip t)
    j := fun t => p.j n K (Kernel.clip t)
    hH := value_continuous _ _, hC := value_continuous _ _, hb := value_continuous _ _
    hF := continuous_const.add (continuous_clip he.diff)
    hg := continuous_clip hg.diff, hj := continuous_clip hj.diff }

lemma scale (hn : 3 < (n:ℝ)) : p.c n * (2 * angularM n 0) = p.L := by
  exact div_mul_cancel₀ _ (mul_pos two_pos (angularM_zero_pos
    (by exact_mod_cast (show 1 < (n:ℝ) by linarith)))).ne'

private lemma price (hr : R.Covers n K) (h : p.Budgets n K) (hT : T ∈ I)
    (hx : x ∈ SignedTangent.band n) :
    angularM n x * (p.fields hr h).rayP (p.c n) (value p.degree p.H) (value p.degree p.C) T x =
      p.U n K T x - angularM n x * p.error n K T - p.g n K T * rayV n K T x * angularN n x := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hk : 0 < K := by linarith [hr.bounds.2.1]
  have he : (p.fields hr h).rayP (p.c n) (value p.degree p.H) (value p.degree p.C) T x =
      (p.profile hr h).cost n K (p.c n) T x := by
    unfold DiagonalFields.rayP Fields.cost
    apply congrArg (fun z => tangentValue n (p.c n) x - z)
    apply congrArg (rayAverage n x)
    funext y
    dsimp only [fields,profile]
    ring
  rw [he,cost_exact (k := p.degree) hn hk hx _ p.H p.C 0 0 (by simp [profile]) (by simp [profile]),
    p.scale hn]
  simp only [priceNumerator,profile,Kernel.clip_eq hT,U,numerator,zero_mul,zero_add]
  ring

private lemma balance (hr : R.Covers n K) (h : p.Budgets n K) (hT : T ∈ I)
    (hx : x ∈ SignedTangent.band n) :
    angularM n x * (p.fields hr h).rayJ (value p.degree p.C) (value p.degree p.B) T x =
      p.V n K T x - p.j n K T * angularM n x := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hθ : Strip.second.b.theta = theta := by norm_num [Strip.b,theta]
  have he : (p.fields hr h).rayJ (value p.degree p.C) (value p.degree p.B) T x =
      (p.profile hr h).aux .second n K T x := by
    simp only [DiagonalFields.rayJ,Fields.aux,profile,fields,hθ,sub_add_cancel]
  rw [he,aux_exact (k := p.degree) (C := p.C) (B := p.B) (dc := 0) (db := 0) hn hx _
    (by simp [profile]) (by simp [profile])]
  simp only [auxNumerator,profile,Kernel.clip_eq hT,hθ,V,base,zero_mul,mul_zero,zero_add,add_zero]

/-- Exact identities, including at coincidence, for the two corrected rays. -/
theorem factors (hr : R.Covers n K) (h : p.Budgets n K) (hT : T ∈ I)
    (hx : x ∈ SignedTangent.band n) :
    let φ := p.fields hr h
    angularM n x * φ.rayP (p.c n) (value p.degree p.H) (value p.degree p.C) T x =
      (x-axis n K T)^2 * p.D n K T x ∧
    angularM n x * φ.rayJ (value p.degree p.C) (value p.degree p.B) T x =
      (x-axis n K T) * p.E n K T x := by
  intro φ
  have hm := (mass hr).1
  have ha := (mass hr).2.2.2.1
  have hr₀ : 0 < √K := sqrt_pos.mpr (by linarith [hr.bounds.2.1])
  have hm₀ := (hm.pos.trans_le (hm.val T hT)).ne'
  have hn₀ := (mul_pos hr₀ (ha.pos.trans_le (ha.val T hT))).ne'
  have hu : angularM n (axis n K T) * p.error n K T = p.U n K T (axis n K T) :=
    mul_div_cancel₀ _ hm₀
  have hv : angularM n (axis n K T) * p.j n K T = p.V n K T (axis n K T) :=
    mul_div_cancel₀ _ hm₀
  have hg : √K * angularN n (axis n K T) * p.g n K T =
      p.ux n K T - deriv (angularM n) (axis n K T) * p.error n K T := mul_div_cancel₀ _ hn₀
  dsimp only [φ,D,E]
  rw [p.price hr h hT hx,p.balance hr h hT hx]
  constructor
  · rw [mul_sub,mul_sub,second_diff,mul_left_comm _ (p.error n K T),second_diff,
      (p.partial_deriv hr hT).deriv,← hu,show rayV n K T x = √K * (x-axis n K T) from rfl]
    have hh := diffAt_mul (axis n K T) x (angularN n)
    linear_combination -(x-axis n K T) * hg + (x-axis n K T)*√K*p.g n K T * hh
  rw [mul_sub,diffAt_mul,mul_left_comm _ (p.j n K T),diffAt_mul,← hv]
  ring

theorem diagonal (hr : R.Covers n K) (h : p.Budgets n K) :
    (p.fields hr h).DiagonalTest (p.c n) (value p.degree p.H) (value p.degree p.C) := by
  intro T hT
  have hx := (axis_bounds hr hT).2.2.2
  change (p.fields hr h).rayP (p.c n) (value p.degree p.H) (value p.degree p.C) T (axis n K T) = 0
  apply mul_left_cancel₀ (mass_pos_ray (by linarith [hr.bounds.1]) hx).ne'
  rw [(p.factors hr h hT hx).1,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]

/-- A single lower weight valid also on the tails. On middle cells one may
drop the second term, or replace the linear term with the strip minorant. -/
def weight (n : ℕ) (K β x : ℝ) :=
  let d := √K * ((K-1)/(1-1/(n:ℝ))-K*x*angularN n x)
  angularM n x + 2 * max 0 (p.L * angularG₀ n x - angularM n x + min (0.55*d) (β*d))

variable {β : ℝ}

lemma mass_le_weight (n : ℕ) (K β x : ℝ) : angularM n x ≤ p.weight n K β x :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left _ _))

/-- For the stronger middle test `α Q₀ - M`, positivity of the tested
weight suffices even on the cells extending to positive `x`. -/
lemma linear_le_weight (hr : R.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hL : 0 < p.L) (hb : 0.55 ≤ β) {α k : ℝ} (hk : 0 < k) (hK : k ≤ K)
    (ha : 0 < α) (hu : α ≤ 1.1 * √K)
    (hw : 0 ≤ α * ((k-1)/(1-1/(n:ℝ))-k*x*angularN n x) - angularM n x) :
    α * ((k-1)/(1-1/(n:ℝ))-k*x*angularN n x) - angularM n x ≤ p.weight n K β x := by
  let q := fun u : ℝ => (u-1)/(1-1/(n:ℝ))-u*x*angularN n x
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hn₀ : 0 < (n:ℝ) := by linarith
  have h₀ : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hn₀).mpr (by linarith))
  have hq : 0 < q k := pos_of_mul_pos_right (lt_of_lt_of_le (mass_pos_ray hn hx)
    (sub_nonneg.mp hw)) ha.le
  have e (u : ℝ) : q u = u*(1/(1-1/(n:ℝ))-x*angularN n x) - 1/(1-1/(n:ℝ)) := by
    unfold q
    ring
  have hs : 0 < 1/(1-1/(n:ℝ))-x*angularN n x := by
    apply pos_of_mul_pos_right _ hk.le
    rw [e k] at hq
    exact (one_div_pos.mpr h₀).trans (sub_pos.mp hq)
  have hm : q k ≤ q K := by
    rw [e k,e K]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hK hs.le) le_rfl
  have hd := mul_nonneg (sqrt_nonneg K) (hq.le.trans hm)
  have hg : 0 ≤ p.L * angularG₀ n x := by
    have h : 0 < 1-x^2/(n:ℝ) :=
      sub_pos.mpr ((div_lt_one hn₀).mpr (sub_pos.mp (SignedTangent.rad_pos hn₀ hx)))
    unfold angularG₀
    positivity
  change α * q k - angularM n x ≤ angularM n x +
    2 * max 0 (p.L * angularG₀ n x - angularM n x + min (0.55*(√K*q K)) (β*(√K*q K)))
  rw [min_eq_left (mul_le_mul_of_nonneg_right hb hd)]
  linarith only [hg,mul_le_mul hu hm hq.le (by positivity),
    le_max_right 0 (p.L * angularG₀ n x - angularM n x + 0.55*(√K*q K))]

lemma weight_le (hr : R.Covers n K) (ht : t ∈ SignedTangent.band n)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) (hc : 0 < p.c n)
    (hf : tangentValue n (p.c n) t ≤ 1) (hb : tangentBeta n K (p.c n) t ∈ Icc 0.55 β)
    (hx : x ∈ SignedTangent.band n) :
    p.weight n K β x ≤ angularM n x * (1 + 2 * rayExcess n K (p.c n) t x) := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hm := mass_pos_ray hn hx
  have hg := tangent_exact (c := p.c n) hn hx
  rw [p.scale hn] at hg
  have hD : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  let d := √K * ((K-1)/(1-1/(n:ℝ))-K*x*angularN n x)
  have hd : angularM n x*(K*(√K*SignedTangent.L n x)-√K*SignedTangent.H n x) = d := by
    rw [excess_formula hn hx]
    have hz : SignedTangent.H n x*angularM n x = 1/(1-1/(n:ℝ)) := by
      rw [eq_div_iff hD.ne']
      linarith only [angular_h_mass hn hx]
    unfold d
    field_simp at hz ⊢
    linear_combination (K-1)*√K*hz
  have hβ : min (0.55*d) (β*d) ≤ tangentBeta n K (p.c n) t*d := by
    rcases le_total 0 d with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hb.1 h)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb.2 h)
  rw [mul_add,mul_one,mul_left_comm (angularM n x) 2]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num : (0:ℝ) ≤ 2)) _
  · exact mul_nonneg hm.le (rayExcess_nonneg hn (by linarith [hr.bounds.2.1]) ht he hc hx)
  change p.L*angularG₀ n x - angularM n x + min (0.55*d) (β*d) ≤ _
  unfold rayExcess
  linarith only [hg,mul_le_mul_of_nonneg_left hf hm.le,hβ,
    congrArg (fun z => tangentBeta n K (p.c n) t*z) hd]

/-- Independent of the root. Only noncoincident pairs need a cone check. -/
def Cones (R : Band) (n : ℕ) (K β : ℝ) : Prop :=
  ∀ T ∈ I, ∀ x : ℝ, x^2 < n →
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → T ≤ 1-(√K-x)^2/(2*n) → x ≠ axis n K T →
    0 ≤ p.D n K T x ∧
    K * angularN n x ^ 2 ≤ R.row.av * p.weight n K β x * p.D n K T x ∧
    p.E n K T x ^ 2 ≤ R.row.aj * p.weight n K β x * p.D n K T x

private theorem transfer {m d j N W P J w a b r : ℝ} (hm : 0 < m)
    (hb : 0 ≤ b) (hp : m * P = r^2 * d) (hj : m * J = r * j)
    (hw : W ≤ m * w) (h : r ≠ 0 → 0 ≤ d ∧ (a*N)^2 ≤ b * W * d ∧ j^2 ≤ K * W * d)
    (hk : 0 ≤ K) :
    0 ≤ P ∧ (a*r * (N/m))^2 ≤ b * w * P ∧ J^2 ≤ K * w * P := by
  by_cases hr : r = 0
  · rw [hr,zero_pow (by decide : 2 ≠ 0),zero_mul] at hp
    rw [hr,zero_mul] at hj
    simp [hr,(mul_eq_zero.mp hp).resolve_left hm.ne',(mul_eq_zero.mp hj).resolve_left hm.ne']
  obtain ⟨hd,hv,hj'⟩ := h hr
  refine ⟨nonneg_of_mul_nonneg_right (hp.ge.trans' (mul_nonneg (sq_nonneg _) hd)) hm,?_,?_⟩
  · have hv' := hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hb) hd)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    rw [← mul_pow,show m*(a*r*(N/m)) = r*(a*N) by field_simp,mul_pow]
    exact (mul_le_mul_of_nonneg_left hv' (sq_nonneg r)).trans_eq (by
      linear_combination -(b*w*m) * hp)
  have hu := hj'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hk) hd)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  rw [← mul_pow,hj,mul_pow]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg r)).trans_eq (by
    linear_combination -(K*w*m) * hp)

theorem cone_tests (hr : R.Covers n K) (h : p.Budgets n K) (ht : t ∈ SignedTangent.band n)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) (hc : 0 < p.c n)
    (hf : tangentValue n (p.c n) t ≤ 1) (hb : tangentBeta n K (p.c n) t ∈ Icc 0.55 β)
    (hc₁ : p.Cones R n K β) :
    (p.fields hr h).ConeTests R (p.c n) t (value p.degree p.H) (value p.degree p.C)
      (value p.degree p.B) := by
  intro T hT x hx h₁ h₂ P e
  have hk : 0 < K := by linarith [hr.bounds.2.1]
  have ha : x ∈ SignedTangent.band n :=
    abs_lt.mp ((Real.lt_sqrt (abs_nonneg x)).mpr (by rwa [sq_abs]))
  obtain ⟨hp,hj⟩ := p.factors hr h hT ha
  apply transfer (N := angularN n x) (a := √K) (b := R.row.av) (K := R.row.aj)
    (mass_pos_ray (by linarith [hr.bounds.1]) ha)
    (by cases R <;> norm_num [Band.row]) hp hj (p.weight_le hr ht he hc hf hb ha) _
    (by cases R <;> norm_num [Band.row])
  intro hne
  rw [mul_pow,sq_sqrt hk.le]
  exact hc₁ T hT x hx h₁ h₂ (sub_ne_zero.mp hne)

/-- The raw tests use the polynomial proposal, without assuming the existence
of diagonal fields, their regular centering, or any conditional integrals. -/
structure Checks (R : Band) (n : ℕ) (K t : ℝ) where
  positive : 0 < p.L
  signs : CenterSigns n K (p.c n) t R
  price : tangentValue n (p.c n) t ≤ 1
  betaMax : ℝ
  beta : tangentBeta n K (p.c n) t ≤ betaMax
  residuals : p.Budgets n K
  cones : p.Cones R n K betaMax
  slope : ℝ
  nonneg : 0 ≤ slope
  cost : slope * SignedTangent.slope n t ≤ R.row.slopeCost
  support : ∀ s ∈ I, R.row.intercept + slope * (s - tangentRoot n K t) ≤ value p.degree p.B s

variable {p}

theorem Checks.fieldTest (h : p.Checks R n K t) (hr : R.Covers n K)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K * SignedTangent.L n t) : Nonempty (FieldTest n K t R) := by
  have hn : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hc : 0 < p.c n := div_pos h.positive (mul_pos two_pos (angularM_zero_pos
    (by exact_mod_cast (show 1 < (n:ℝ) by linarith))))
  have hb := (h.signs.bounds hn (by linarith [hr.bounds.2.1]) ht ht₀ he).2.1
  refine ⟨{
    c := p.c n, shift := p.shift n K, slope := h.slope
    H := value p.degree p.H, C := value p.degree p.C, b := value p.degree p.B
    fields := p.fields hr h.residuals, pos := hc, signs := h.signs
    hH := value_continuous _ _, hC := value_continuous _ _, hb := value_continuous _ _
    diagonal := p.diagonal hr h.residuals
    cone := p.cone_tests hr h.residuals ht he hc h.price ⟨by norm_num at hb ⊢; exact hb,h.beta⟩ h.cones
    nonneg := h.nonneg, cost := h.cost, support := h.support }⟩

end Data

theorem angularInputs (hr : R.Covers n K) (h : ∀ t ∈ SignedTangent.band n, 0 < t →
    SignedTangent.H n t = K * SignedTangent.L n t → ∃ p : Data, Nonempty (p.Checks R n K t)) :
    AngularInputs n K R := by
  intro t ht ht₀ he
  obtain ⟨_,⟨z⟩⟩ := h t ht ht₀ he
  exact z.fieldTest hr ht ht₀ he

end SphericalCovering.AngularLoss.AngularBands

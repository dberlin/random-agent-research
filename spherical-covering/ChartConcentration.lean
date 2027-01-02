module

public import CoverReduction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace SphericalCovering.ChartConcentration

open Finset Module MeasureTheory Real Filter Set
open scoped RealInnerProductSpace Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized reference data. The normalized price slope is `C * (l + h*b)`.
`k = 0` is allowed if the reference test passes without curvature. -/
structure Reference (n : ℕ) where
  h : ℝ
  l : ℝ
  b : ℝ
  C : ℝ
  ψ : ℝ
  k : ℝ
  hpos : 0 < h
  lpos : 0 < l
  bpos : 0 < b
  Cpos : 0 < C
  ψpos : 0 < ψ
  knonneg : 0 ≤ k
  test : C * ((n + 1 : ℝ) / (n : ℝ)^2) ≤ 2*h*(C*(l+h*b)+2*k*h)

namespace Reference

variable (r : Reference n)

def Q := r.C * r.h ^ 2 * r.b

def eta (Δ : ℝ) := √(Δ / (r.k + r.C*r.b)) / r.h

def step (Δ w : ℝ) := min w (Δ / (4*r.Q*(1-w)))

def fSq (Δ : ℝ) := Δ / (1 - r.step Δ (r.step Δ (r.eta Δ)))

def budget (K : ℝ) := regularPrice n K / r.ψ - n + n*r.C*r.h*(r.h/K-r.l)

/-- `p` is the unnormalized mean price of the exit. -/
def U (z p : ℝ) := p / r.ψ - 1 - r.C * (r.l + r.h*r.b) * z

def B (z a : ℝ) := a - r.l + r.b*z

def P (z a p : ℝ) := r.U z p + r.C*r.h*r.B z a

def J (z a p : ℝ) := r.P z a p - r.C*z*r.B z a + r.C*r.b*z^2

theorem Q_pos : 0 < r.Q := mul_pos (mul_pos r.Cpos (sq_pos_of_pos r.hpos)) r.bpos

theorem curvature_pos : 0 < r.k + r.C*r.b :=
  add_pos_of_nonneg_of_pos r.knonneg (mul_pos r.Cpos r.bpos)

theorem J_eq (z a p : ℝ) : r.J z a p = p/r.ψ - 1 + r.C*((r.h-z)*a-r.h*r.l) := by
  unfold J P U B
  ring

/-- The second branch is essential: convexity alone does not control the
negative coefficient of the `l` remainder when `z > h`. -/
theorem J_floor {z a p : ℝ} (hu : r.k*z^2 ≤ r.U z p) (hb : 0 ≤ r.B z a)
    (hm : (r.h+z)*a ≤ (n + 1 : ℝ)/(n : ℝ)^2) :
    (r.k+r.C*r.b)*min (z^2) (r.h^2) ≤ r.J z a p := by
  have hC := r.Cpos
  have hh := r.hpos
  rcases le_total z r.h with hz | hz
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) r.curvature_pos.le).trans
    unfold J P
    linarith only [hu, mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hz)) hb]
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) r.curvature_pos.le).trans
  have ha : r.C*a ≤ r.C*(r.l+r.h*r.b)+2*r.k*r.h := by
    apply le_of_mul_le_mul_left _ (show 0 < r.h+z by linarith)
    have ht := (mul_le_mul_of_nonneg_left hm hC.le).trans r.test
    have hs : 0 ≤ r.C*(r.l+r.h*r.b)+2*r.k*r.h := by
      have := r.lpos; have := r.bpos; have := r.knonneg; positivity
    linarith only [ht, mul_le_mul_of_nonneg_right hz hs]
  rw [J_eq]
  unfold U at hu
  linarith only [hu, mul_nonneg r.knonneg (sq_nonneg (z-r.h)),
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz)]

/-- Both pointwise estimates used in the two tightening passes. -/
theorem J_bounds {z a p w : ℝ} (hu : 0 ≤ r.U z p) (hb : 0 ≤ r.B z a)
    (hw : 0 ≤ w) (hz : z ≤ w*r.h) :
    (1-w)*r.P z a p ≤ r.J z a p ∧
    (1-r.P z a p/(4*r.Q))*r.P z a p ≤ r.J z a p := by
  have hC := r.Cpos
  have hh := r.hpos
  have hcb := mul_pos hC r.bpos
  constructor
  · unfold J P
    linarith only [mul_nonneg hw hu, mul_nonneg hcb.le (sq_nonneg z),
      mul_le_mul_of_nonneg_right hz (mul_nonneg hC.le hb)]
  have hs : (r.C*r.h*r.B z a)^2 ≤ (r.P z a p)^2 := by
    unfold P
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (le_add_of_nonneg_left hu)
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ (by have := r.Q_pos; positivity)]
  rw [← sq]
  apply le_trans _ hs
  unfold J Q
  linarith only [sq_nonneg (r.C*r.h*(r.B z a - 2*r.b*z))]

variable {z a p : Fin n → ℝ} {Δ : ℝ}

private theorem tighten {w : ℝ} (hw : w < 1)
    (hP : ∀ i, 0 ≤ r.P (z i) (a i) (p i))
    (hJ : ∑ i, r.J (z i) (a i) (p i) ≤ Δ)
    (h : ∀ i, (1-w)*r.P (z i) (a i) (p i) ≤ r.J (z i) (a i) (p i) ∧
      (1-r.P (z i) (a i) (p i)/(4*r.Q))*r.P (z i) (a i) (p i) ≤ r.J (z i) (a i) (p i)) :
    r.step Δ w < 1 ∧ ∀ i,
      (1-r.step Δ w)*r.P (z i) (a i) (p i) ≤ r.J (z i) (a i) (p i) ∧
      (1-r.P (z i) (a i) (p i)/(4*r.Q))*r.P (z i) (a i) (p i) ≤ r.J (z i) (a i) (p i) := by
  have hsum := (sum_le_sum (s := univ) fun i _ => (h i).1).trans hJ
  rw [← Finset.mul_sum] at hsum
  refine ⟨lt_of_le_of_lt (min_le_left _ _) hw, fun i => ⟨?_, (h i).2⟩⟩
  unfold step
  rcases le_total w (Δ/(4*r.Q*(1-w))) with he | he
  · rw [min_eq_left he]; exact (h i).1
  rw [min_eq_right he]
  apply le_trans _ (h i).2
  apply mul_le_mul_of_nonneg_right _ (hP i)
  apply sub_le_sub_left
  rw [mul_comm (4*r.Q), ← div_div Δ]
  exact div_le_div_of_nonneg_right ((single_le_sum (fun j _ => hP j) (mem_univ i)).trans
    ((le_div_iff₀' (sub_pos.mpr hw)).mpr hsum)) (mul_pos (by norm_num : (0:ℝ)<4) r.Q_pos).le

/-- The small-displacement test, two exact `min` updates, and the improved
mean-only bound. No fluctuation estimate is asserted for `l`. -/
theorem small_exits (hu : ∀ i, r.k*z i^2 ≤ r.U (z i) (p i))
    (hb : ∀ i, 0 ≤ r.B (z i) (a i))
    (hm : ∀ i, (r.h+z i)*a i ≤ (n + 1 : ℝ)/(n : ℝ)^2)
    (hJ : ∑ i, r.J (z i) (a i) (p i) ≤ Δ) (he : r.eta Δ < 1) :
    (∀ i, |z i| ≤ r.eta Δ*r.h) ∧ (∑ i, r.P (z i) (a i) (p i)) ≤ r.fSq Δ ∧
    (r.fSq Δ / r.Q + r.eta Δ ≤ 1 → (∑ i, (a i-r.l)^2) ≤ r.b*Δ/r.C) := by
  have hC := r.Cpos
  have hh := r.hpos
  have hq := r.Q_pos
  have hcur := r.curvature_pos
  have hu' (i) : 0 ≤ r.U (z i) (p i) := (mul_nonneg r.knonneg (sq_nonneg _)).trans (hu i)
  have hp (i) : 0 ≤ r.P (z i) (a i) (p i) := add_nonneg (hu' i)
    (mul_nonneg (mul_pos hC hh).le (hb i))
  have hj (i) := r.J_floor (hu i) (hb i) (hm i)
  have hj' (i) := (mul_nonneg hcur.le (le_min (sq_nonneg _) (sq_nonneg _))).trans (hj i)
  have hd := (sum_nonneg (s := univ) fun i _ => hj' i).trans hJ
  have hη : 0 ≤ r.eta Δ := div_nonneg (sqrt_nonneg _) hh.le
  have hz (i) : |z i| ≤ r.eta Δ*r.h := by
    have ht := ((hj i).trans (single_le_sum (fun j _ => hj' j) (mem_univ i))).trans hJ
    have hsmall := (div_lt_iff₀ hh).mp he
    rw [one_mul] at hsmall
    unfold eta
    rw [div_mul_cancel₀ _ hh.ne', Real.le_sqrt (abs_nonneg _) (div_nonneg hd hcur.le), sq_abs]
    exact (min_le_iff.mp ((le_div_iff₀' hcur).mpr ht)).resolve_right
      (not_le.mpr ((sqrt_lt' hh).mp hsmall))
  obtain ⟨hw, h1⟩ := r.tighten he hp hJ fun i =>
    r.J_bounds (hu' i) (hb i) hη ((le_abs_self _).trans (hz i))
  obtain ⟨hw', h2⟩ := r.tighten hw hp hJ h1
  have hf : (∑ i, r.P (z i) (a i) (p i)) ≤ r.fSq Δ := by
    apply (le_div_iff₀' (sub_pos.mpr hw')).mpr
    rw [Finset.mul_sum]
    exact (sum_le_sum fun i _ => (h2 i).1).trans hJ
  refine ⟨hz, hf, fun htest => ?_⟩
  rw [le_div_iff₀' hC]
  apply le_trans _ (mul_le_mul_of_nonneg_left hJ r.bpos.le)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hB : r.B (z i) (a i) ≤ r.b*(r.h+z i) := by
    apply le_of_mul_le_mul_left _ (mul_pos hC hh)
    apply (le_add_of_nonneg_left (hu' i)).trans
    apply ((single_le_sum (fun j _ => hp j) (mem_univ i)).trans hf).trans
    have htest' := (div_le_iff₀ hq).mp (le_sub_iff_add_le.mpr htest)
    unfold Q at htest'
    linarith only [htest', mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).1
      (mul_pos (mul_pos hC hh) r.bpos).le]
  have hpos := mul_nonneg (mul_nonneg hC.le (hb i)) (sub_nonneg.mpr hB)
  unfold J P
  unfold B at hpos ⊢
  linarith only [hpos, mul_nonneg r.bpos.le (hu' i)]

end Reference

variable {b : Basis (Fin n) ℝ E} {t : Fin n → ℝ} {lam : ℝ}

/-- Heights divided by the cap cosine. Using the functional on the original
coefficient space handles a norm strictly less than one without an extension. -/
def height (t x : Fin n → ℝ) := ∑ i, t i*x i

def transverse (b : Basis (Fin n) ℝ E) (t : Fin n → ℝ) (lam : ℝ) (x : Fin n → ℝ) :=
  basisForm b x - lam*(height t x)^2

structure Axis (b : Basis (Fin n) ℝ E) (t : Fin n → ℝ) (lam : ℝ) : Prop where
  lower : ∀ i, 1 ≤ t i
  nonneg : ∀ x, 0 ≤ transverse b t lam x

theorem axis_signed {r : ℝ} (h : SignedCondition b r) :
    Axis b (fun _ => 1) (cos r ^ 2) := by
  refine ⟨fun _ => le_rfl, fun x => ?_⟩
  simpa [transverse, height, sub_nonneg] using h x

theorem axis_cap {e : E} {c : ℝ} (he : ‖e‖ = 1) (hc : 0 < c)
    (hs : ∀ i, c ≤ ⟪e, b i⟫) : Axis b (fun i => ⟪e, b i⟫/c) (c^2) := by
  refine ⟨fun i => (one_le_div hc).mpr (hs i), fun x => sub_nonneg.mpr ?_⟩
  have heq : c * height (fun i => ⟪e, b i⟫/c) x = ⟪e, b.equivFun.symm x⟫ := by
    rw [height, Finset.mul_sum, Basis.equivFun_symm_apply, inner_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, ← mul_assoc, mul_div_cancel₀ _ hc.ne', mul_comm]
  rw [← mul_pow, heq, ← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (by rw [he, one_mul])) 2

/-- The convex cone stays in the cap. In particular the opposite face
condition is not needed for the initial exit comparison. -/
theorem Axis.exit_cosine (ax : Axis b t lam) (hlam : 0 ≤ lam)
    (hu : ∀ i, ‖b i‖ = 1) (i : Fin n) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hn : ‖b.equivFun.symm x‖ = 1) : 2*lam-1 ≤ ⟪b i, b.equivFun.symm x⟫ := by
  have ht : 1 ≤ height t x := by
    rw [← hn, Basis.equivFun_symm_apply]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg (hx _), mul_one]
    exact le_mul_of_one_le_left (hx _) (ax.lower _)
  have hi : 1 ≤ height t (b.equivFun (b i)) := by
    simpa [height, Basis.equivFun_apply, Finsupp.single_apply] using ax.lower i
  have hadd : height t (b.equivFun (b i) + x) = height t (b.equivFun (b i)) + height t x := by
    simp only [height, Pi.add_apply, mul_add, sum_add_distrib]
  have h := ax.nonneg (b.equivFun (b i) + x)
  rw [transverse, basisForm, map_add, LinearEquiv.symm_apply_apply, norm_add_sq_real,
    hu, hn, hadd] at h
  linarith only [h, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ height t (b.equivFun (b i)) + height t x by linarith) 2) hlam]

theorem Axis.transverse_add (ax : Axis b t lam) (hlam : 0 ≤ lam)
    (x y : Fin n → ℝ) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : transverse b t lam x ≤ A^2) (hy : basisForm b y ≤ B^2) :
    transverse b t lam (x+y) ≤ (A+B)^2 := by
  let u := ⟪b.equivFun.symm x, b.equivFun.symm y⟫ - lam*height t x*height t y
  have hd : ∀ s : ℝ, 0 ≤ transverse b t lam x*(s*s)+(2*u)*s+transverse b t lam y := by
    intro s
    have hs : height t (s • x + y) = s * height t x + height t y := by
      simp [height, mul_add, sum_add_distrib, Finset.mul_sum, mul_left_comm]
    have h := ax.nonneg (s • x + y)
    rw [transverse, basisForm, map_add, map_smul, norm_add_sq_real, real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs] at h
    unfold transverse basisForm u
    linarith only [h]
  have hd' := discrim_le_zero hd
  unfold discrim at hd'
  have hy' : transverse b t lam y ≤ B^2 :=
    (sub_le_self _ (mul_nonneg hlam (sq_nonneg _))).trans hy
  have hu : u ≤ A*B := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    linarith only [hd', mul_le_mul hx hy' (ax.nonneg y) (sq_nonneg A)]
  have hs : height t (x+y) = height t x + height t y := by
    simp [height, mul_add, sum_add_distrib]
  rw [transverse, basisForm, map_add, norm_add_sq_real, hs]
  unfold transverse basisForm at hx hy'
  unfold u at hu
  linarith only [hx, hy', hu]

theorem gram_initial (hu : ∀ i, ‖b i‖ = 1) (x : Fin n → ℝ) :
    basisForm b x ≤ (n : ℝ) * ∑ i, x i ^ 2 := by
  rw [basisForm, Basis.equivFun_symm_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa [norm_smul, Real.norm_eq_abs, hu, sq_abs] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)

def centroidSq (b : Basis (Fin n) ℝ E) := basisForm b (fun _ => (n : ℝ)⁻¹)

def meanParameter (b : Basis (Fin n) ℝ E) := n * centroidSq b

/-- The form of `K'` used in the Gaussian test. -/
theorem meanParameter_eq (hn : (0:ℝ) < n) :
    meanParameter b = basisForm b (fun _ => 1) / n := by
  have he : (fun _ : Fin n => (n:ℝ)⁻¹) = (n:ℝ)⁻¹ • (fun _ => (1:ℝ)) := by
    ext; simp
  rw [meanParameter, centroidSq, he, basisForm, basisForm, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

def zMean (b : Basis (Fin n) ℝ E) (r : Reference n) (a : Fin n → ℝ) (i : Fin n) :=
  ⟪b i, b.equivFun.symm a⟫ - r.h

/-- Analytic inputs to the square identity: `a` is the mean coefficient
vector, `p` the mean exit price, and `h` has mean `UᵀUa`. -/
structure ExitMeans (b : Basis (Fin n) ℝ E) (r : Reference n) (a p : Fin n → ℝ) : Prop where
  price_eq : ∑ i, p i = price (basisForm b)
  lower : ∀ i, (n : ℝ)⁻¹ ≤ a i
  moment : ∀ i, (r.h + zMean b r a i)*a i ≤ (n + 1 : ℝ)/(n : ℝ)^2
  price_tangent : ∀ i, r.k * zMean b r a i ^ 2 ≤ r.U (zMean b r a i) (p i)
  l_tangent : ∀ i, 0 ≤ r.B (zMean b r a i) (a i)

variable {a p : Fin n → ℝ} {r : Reference n} {Δ : ℝ}

/-- The square, split into its transverse and longitudinal components. -/
theorem ExitMeans.square (m : ExitMeans b r a p) (hn : 0 < (n : ℝ)) (hlam : 0 < lam)
    (t : Fin n → ℝ) (hprice : price (basisForm b) ≤ regularPrice n (n*lam)) :
    (∑ i, r.J (zMean b r a i) (a i) (p i)) +
      r.C * (transverse b t lam a + lam*(height t a-r.h/lam)^2) +
      2*r.C*r.h*(∑ i, a i*(t i-1)) ≤ r.budget (n*lam) := by
  have he : ∑ i, ⟪b i, b.equivFun.symm a⟫ * a i = basisForm b a := by
    rw [basisForm, ← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [Basis.equivFun_symm_apply]
    rw [sum_inner]
    exact sum_congr rfl fun _ _ => by rw [real_inner_smul_left, mul_comm]
  have hs : (∑ i, r.J (zMean b r a i) (a i) (p i)) =
      price (basisForm b)/r.ψ - n + r.C*(2*r.h*(∑ i, a i) - basisForm b a - n*r.h*r.l) := by
    have hm (i : Fin n) : r.h - zMean b r a i = 2*r.h - ⟪b i, b.equivFun.symm a⟫ := by
      unfold zMean; ring
    simp_rw [r.J_eq, hm, sub_mul]
    simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      he, m.price_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have ht : (∑ i, a i*(t i-1)) = height t a - ∑ i, a i := by
    simp [height, mul_sub, sum_sub_distrib, mul_comm]
  rw [hs, ht, transverse, Reference.budget]
  have heq : r.h^2/lam = n*r.h*(r.h/(n*lam)) := by field_simp
  have hdiv := div_le_div_of_nonneg_right hprice r.ψpos.le
  have hsq : lam*(height t a - r.h/lam)^2 =
      lam*(height t a)^2 - 2*r.h*height t a + r.h^2/lam := by field_simp; ring
  rw [hsq, heq]
  linarith only [hdiv]

theorem ExitMeans.concentration (m : ExitMeans b r a p) (hn : 0 < (n : ℝ)) (hlam : 0 < lam)
    (ax : Axis b t lam) (hprice : price (basisForm b) ≤ regularPrice n (n*lam))
    (hΔ : r.budget (n*lam) ≤ Δ) :
    0 ≤ Δ ∧ (∑ i, r.J (zMean b r a i) (a i) (p i)) ≤ Δ ∧
    transverse b t lam a ≤ Δ/r.C ∧
    height t (fun _ => (n:ℝ)⁻¹) ∈ Icc 1 (1+Δ/(2*r.C*r.h)) := by
  have hC := r.Cpos
  have hh := r.hpos
  have hs := (m.square hn hlam t hprice).trans hΔ
  have hJ : 0 ≤ ∑ i, r.J (zMean b r a i) (a i) (p i) := by
    refine sum_nonneg fun i _ => ?_
    exact (mul_nonneg r.curvature_pos.le (le_min (sq_nonneg _) (sq_nonneg _))).trans
      (r.J_floor (m.price_tangent i) (m.l_tangent i) (m.moment i))
  have ht := mul_nonneg hC.le (ax.nonneg a)
  have hl := mul_nonneg hC.le (mul_nonneg hlam.le (sq_nonneg (height t a-r.h/lam)))
  have hfac : 0 < 2*r.C*r.h := by positivity
  have hc : height t (fun _ => (n:ℝ)⁻¹)-1 = ∑ i, (n:ℝ)⁻¹*(t i-1) := by
    simp [height, mul_sub, sum_sub_distrib, mul_comm, hn.ne']
  have hp : 0 ≤ ∑ i, (n:ℝ)⁻¹*(t i-1) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (sub_nonneg.mpr (ax.lower i))
  have ht' := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (m.lower i) (sub_nonneg.mpr (ax.lower i))
  have hpos := mul_nonneg hfac.le (hp.trans ht')
  refine ⟨by linarith only [hs, ht, hl, hJ, hpos], by linarith only [hs, ht, hl, hpos],
    (le_div_iff₀' hC).mpr (by linarith only [hs, hl, hJ, hpos]), ?_, ?_⟩
  · exact sub_nonneg.mp (hc.symm ▸ hp)
  · rw [add_comm, ← sub_le_iff_le_add, hc, le_div_iff₀' hfac]
    apply (mul_le_mul_of_nonneg_left ht' hfac.le).trans
    linarith only [hs, ht, hl, hJ]

/-- `e` may be the generic `f * B_l` or the sharper mean-only bound. -/
def displacement (r : Reference n) (Δ D e lam u : ℝ) :=
  ((√(Δ/r.C) + √D*e)/(n*r.l))^2 + lam*((1+u)^2-1)

theorem ExitMeans.displacement (m : ExitMeans b r a p) (hn : 0 < (n : ℝ)) (hlam : 0 < lam)
    (ax : Axis b t lam) (hprice : price (basisForm b) ≤ regularPrice n (n*lam))
    (hΔ : r.budget (n*lam) ≤ Δ) {D e u : ℝ} (hD : 0 ≤ D)
    (hG : ∀ x, basisForm b x ≤ D * ∑ i, x i ^ 2)
    (he : 0 ≤ e) (herr : (∑ i, (a i-r.l)^2) ≤ e^2)
    (hu : Δ/(2*r.C*r.h) ≤ u ∨ (t = (fun _ => 1) ∧ u = 0)) :
    centroidSq b - lam ∈ Icc 0 (displacement r Δ D e lam u) ∧
    meanParameter b ∈ Icc (n*lam) (n*lam+n*displacement r Δ D e lam u) := by
  obtain ⟨hd, _, hx, ht, ht'⟩ := m.concentration hn hlam ax hprice hΔ
  let v : Fin n → ℝ := fun _ => (n:ℝ)⁻¹
  let y : Fin n → ℝ := fun i => r.l-a i
  have hh : height t v ≤ 1+u := by
    rcases hu with hu | ⟨rfl, rfl⟩
    · exact ht'.trans (by linarith)
    · simp [v, height, hn.ne']
  have hy : basisForm b y ≤ (√D*e)^2 := by
    rw [mul_pow, sq_sqrt hD]
    apply (hG _).trans
    apply mul_le_mul_of_nonneg_left _ hD
    simpa only [y, sub_sq_comm r.l] using herr
  have hC := r.Cpos
  have hl := r.lpos
  have ht0 : transverse b t lam a ≤ √(Δ/r.C)^2 := by
    rwa [sq_sqrt (div_nonneg hd hC.le)]
  have hbound := ax.transverse_add hlam.le a y (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) he) ht0 hy
  have hv : a+y = (n*r.l) • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, y]
    field_simp
    ring
  have hscale : transverse b t lam (a+y) = (n*r.l)^2 * transverse b t lam v := by
    have eh : height t ((n*r.l) • v) = (n*r.l)*height t v := by
      simp [height, Finset.mul_sum, mul_left_comm]
    rw [hv, transverse, eh, transverse, basisForm, basisForm, map_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hscale] at hbound
  have hlo : lam ≤ lam*(height t v)^2 := le_mul_of_one_le_right hlam.le (one_le_pow₀ ht)
  have hhi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ht) hh 2) hlam.le
  have h0 : 0 ≤ centroidSq b - lam :=
    sub_nonneg.mpr (hlo.trans (sub_nonneg.mp (ax.nonneg v)))
  have h1 : centroidSq b - lam ≤ ChartConcentration.displacement r Δ D e lam u := by
    have hperp := (le_div_iff₀' (show 0 < (n*r.l)^2 by positivity)).mpr hbound
    unfold ChartConcentration.displacement
    rw [div_pow]
    change basisForm b v - lam ≤ _
    unfold transverse at hperp
    linarith only [hperp, hhi]
  refine ⟨⟨h0, h1⟩, mul_le_mul_of_nonneg_left (sub_nonneg.mp h0) hn.le, ?_⟩
  rw [meanParameter, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h1]) hn.le

/-- The final radius comparison, including the degenerate `ε = 0` case.
The two moment inequalities are left in their unscaled form. -/
theorem radius {ε Θ β ν eL eT eJ ρ : ℝ} (hn : 0 < (n : ℝ))
    (hε : 0 ≤ ε) (hΘ : 0 ≤ Θ) (hβ : 0 < β) (hν : 0 ≤ ν)
    (hL : 0 ≤ eL) (hT : 0 ≤ eT) (hJ : 0 ≤ eJ) (hρ : 0 ≤ ρ)
    (hlo : ε^2*β - ν*ε*eL*Θ ≤ Θ^2)
    (hhi : Θ^2 ≤ eT*Θ + ε*ρ*eJ/n) :
    let σ := √(β + ν^2*eL^2/4) - ν*eL/2
    0 < σ ∧ σ*ε ≤ Θ ∧ ε ≤ eT/σ + ρ*eJ/(n*σ^2) := by
  let σ := √(β + ν^2*eL^2/4) - ν*eL/2
  have hs : 0 < σ := sub_pos.mpr ((le_or_gt (ν*eL/2) 0).elim
    (fun h => h.trans_lt (sqrt_pos_of_pos (by positivity)))
    (fun h => (sq_lt_sq₀ h.le (sqrt_nonneg _)).mp (by
      rw [sq_sqrt (by positivity)]; linarith)))
  have heq : σ^2 + ν*eL*σ = β := by
    unfold σ
    linarith only [sq_sqrt (show 0 ≤ β + ν^2*eL^2/4 by positivity)]
  have hσ : σ*ε ≤ Θ := by
    by_contra! h
    have ht := mul_pos (sub_pos.mpr h) (show 0 < σ*ε+Θ+ν*eL*ε by
      have := hΘ.trans_lt h; positivity)
    linarith only [ht, hlo, congrArg (fun x => x*ε^2) heq]
  refine ⟨hs, hσ, ?_⟩
  change ε ≤ eT/σ + ρ*eJ/(n*σ^2)
  rcases hΘ.eq_or_lt with hz | ht
  · have hz' : ε = 0 := by nlinarith [mul_nonneg hs.le hε]
    rw [hz']; positivity
  have h1 := mul_le_mul_of_nonneg_right hσ (show 0 ≤ ρ*eJ/n by positivity)
  have h2 : σ*Θ ≤ σ*eT + ρ*eJ/n := by
    apply le_of_mul_le_mul_right _ ht
    rw [show ε*ρ*eJ/n = ε*(ρ*eJ/n) by ring] at hhi
    linarith only [h1, mul_le_mul_of_nonneg_left hhi hs.le]
  have h3 := (mul_le_mul_of_nonneg_left hσ hs.le).trans h2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  rw [mul_add, show σ^2*(eT/σ) = σ*eT by field_simp,
    show σ^2*(ρ*eJ/(n*σ^2)) = ρ*eJ/n by field_simp, sq, mul_assoc]
  exact h3

/-- Both `W₂` choices, without a maximizer or a subdivision argument. As
long as the old sum is below one use the trivial square-of-sum bound;
afterwards the sharper assertion propagates by induction. -/
theorem weight_bounds {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    (∑ i, w i ^ 2) ≤ min (∑ i, w i) (1+((∑ i, w i)-1)^2) := by
  refine le_min (sum_le_sum fun i _ => ?_) ?_
  · nlinarith [(hw i).1, (hw i).2]
  suffices ∀ s : Finset (Fin n), (∑ i ∈ s, w i ^ 2) ≤ 1+((∑ i ∈ s, w i)-1)^2 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rcases le_total (∑ j ∈ s, w j) 1 with h | h
    · linarith only [sum_sq_le_sq_sum_of_nonneg (s := s) (f := w) (fun j _ => (hw j).1),
        mul_nonneg (sub_nonneg.mpr (hw i).2) (sub_nonneg.mpr h)]
    · linarith only [ih, mul_nonneg (hw i).1 (sub_nonneg.mpr h)]

private theorem dot_bound {u v : Fin n → ℝ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : ∑ i, u i ^ 2 ≤ U^2) (hv : ∑ i, v i ^ 2 ≤ V^2) :
    (∑ i, u i*v i) ≤ U*V := by
  apply le_of_sq_le_sq _ (mul_nonneg hU hV)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ u v).trans
    (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-- Only downward errors of the exit means enter the weighted trace. -/
theorem weighted_deficit {w κ : Fin n → ℝ} {κ₀ e W : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ^ 2 ≤ W) (he : 0 ≤ e)
    (herr : ∑ i, (max (κ₀-κ i) 0)^2 ≤ e^2) :
    κ₀*(∑ i, w i) - e*√W ≤ ∑ i, w i*κ i := by
  have hW' : 0 ≤ W := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hW
  have h := dot_bound he (sqrt_nonneg W) herr
    (show ∑ i, w i ^ 2 ≤ √W^2 by rwa [sq_sqrt hW'])
  rw [sub_le_comm, Finset.mul_sum, ← sum_sub_distrib]
  apply le_trans _ h
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (le_max_left (κ₀-κ i) 0) (hw i)]

/-- Apply the projected moment identities after removing the constant
components. `hL` and `hT` bound the two centered mixed moments; `hr` is
the operator bound on `N` applied to the error of the means. -/
theorem radius_from_moments {w κ row j : Fin n → ℝ}
    {ε Θ ν eL eT eJ eκ eℓ ρ κ₀ L₀ ℓ₀ j₀ W lMix tMix rowError : ℝ}
    (hn : 0 < (n:ℝ)) (hε : 0 ≤ ε) (hΘ : 0 ≤ Θ) (hν : 0 ≤ ν)
    (hLp : 0 ≤ eL) (hTp : 0 ≤ eT) (hJp : 0 ≤ eJ) (hκp : 0 ≤ eκ)
    (hρ : 0 ≤ ρ) (hL₀ : 0 ≤ L₀)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ^ 2 ≤ W)
    (hκ : ∑ i, (max (κ₀-κ i) 0)^2 ≤ eκ^2)
    (hj : ∑ i, (j i-j₀)^2 ≤ eJ^2) (hrow : ∑ i, row i = 0)
    (hrow₂ : ∑ i, row i ^ 2 = ρ^2)
    (hL : -(ν*ε*eL*Θ) ≤ lMix) (hT : tMix ≤ eT*Θ)
    (hr : -(ν*ε*eℓ*ρ) ≤ rowError)
    (hidL : Θ^2 = ε^2*(∑ i, w i*κ i) + L₀*ε*(ℓ₀*ε*ρ^2+rowError) + lMix)
    (hidT : Θ^2 = tMix + ε*(∑ i, row i*j i)/n)
    (hβ : 0 < κ₀*(∑ i, w i)-eκ*√W + L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ) :
    let β := κ₀*(∑ i, w i)-eκ*√W + L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ
    let σ := √(β + ν^2*eL^2/4)-ν*eL/2
    0 < σ ∧ σ*ε ≤ Θ ∧ ε ≤ eT/σ + ρ*eJ/(n*σ^2) := by
  refine radius hn hε hΘ hβ hν hLp hTp hJp hρ ?_ ?_
  · have h := weighted_deficit hw hW hκp hκ
    linarith only [hidL, hL, mul_le_mul_of_nonneg_left h (sq_nonneg ε),
      mul_le_mul_of_nonneg_left hr (mul_nonneg hL₀ hε)]
  · have h := dot_bound hρ hJp hrow₂.le hj
    simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, hrow, zero_mul, sub_zero] at h
    rw [hidT, mul_assoc ε ρ]
    exact add_le_add hT (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hε) hn.le)

private theorem decreases_right {g : ℝ → ℝ} {x u v : ℝ} (hx : x < u)
    (hd : HasDerivAt g v x) (hv : v < 0) : ∃ y ∈ Ioo x u, g y < g x := by
  have hs := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
    (eventually_lt_nhds hv)
  obtain ⟨y, hy, hxy, hyu⟩ := (hs.and ((show ∀ᶠ y in 𝓝[>] x, x < y from
    self_mem_nhdsWithin).and ((eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds))).exists
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hy
  exact ⟨y, ⟨hxy, hyu⟩, sub_neg.mp hy⟩

/-- Apply the crossing argument to `(1-c²) f`. A negative minimum would
admit a strict descent to its right. The bound `f ≥ -1` excludes the endpoint,
so neither an expansion at `1` nor a sign hypothesis near `1` is needed. -/
theorem positive_of_scaled_deriv {f : ℝ → ℝ}
    (hlo : ∀ c ∈ Ico (0:ℝ) 1, -1 ≤ f c)
    (hd : ∀ c ∈ Ico (0:ℝ) 1, ∃ v, HasDerivAt (fun t => (1-t^2)*f t) v c ∧
      (f c ≤ 0 → v < 0)) : ∀ c ∈ Ico (0:ℝ) 1, 0 < f c := by
  let g := fun t => (1-t^2)*f t
  intro c hc
  by_contra! h
  obtain ⟨v, hv, hneg⟩ := hd c hc
  obtain ⟨y, hy, hy'⟩ := decreases_right hc.2 hv (hneg h)
  have hg : g y < 0 := hy'.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (by nlinarith [hc.1, hc.2]) h)
  obtain ⟨u, hu, hu1⟩ := exists_between (max_lt hy.2 (show 1+g y/2 < 1 by linarith))
  have hyu := (le_max_left _ _).trans_lt hu
  have hsub : Icc y u ⊆ Ico (0:ℝ) 1 :=
    fun _ hs => ⟨(hc.1.trans hy.1.le).trans hs.1, hs.2.trans_lt hu1⟩
  have hcont : ContinuousOn g (Icc y u) := by
    intro t ht
    obtain ⟨_, hder, _⟩ := hd t (hsub ht)
    exact hder.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hyu.le) hcont
  have hzy : g z ≤ g y := hmin ⟨le_rfl, hyu.le⟩
  have hzu : z < u := by
    have h0 := hsub (right_mem_Icc.mpr hyu.le)
    have hu' := mul_le_mul_of_nonneg_left (hlo u h0)
      (show 0 ≤ 1-u^2 by nlinarith [h0.1])
    have hgu : g y < g u := by
      change g y < (1-u^2)*f u
      linarith only [hu', sq_nonneg (1-u), (le_max_right _ _).trans_lt hu]
    exact lt_of_le_of_ne hz.2 (by rintro rfl; exact hgu.not_ge hzy)
  obtain ⟨w, hw, hw'⟩ := hd z (hsub hz)
  have hz' : f z ≤ 0 := le_of_not_gt fun hpos => (hzy.trans hg.le).not_gt
    (mul_pos (show 0 < 1-z^2 by nlinarith [(hsub hz).1, (hsub hz).2]) hpos)
  obtain ⟨t, ht, ht'⟩ := decreases_right hzu hw (hw' hz')
  exact ht'.not_ge (hmin ⟨hz.1.trans ht.1.le, ht.2.le⟩)

/-- The two Riccati equations are the `h,H` derivative identities in
coordinates `x = (h-c)/(1-c²)`, `y = (H-c)/(1-c²)`. -/
def riccati (m c x : ℝ) := ((m+2)*c*x + m*(1-c^2)*x^2 - 1)/(1-c^2)

def excess (h : ℝ → ℝ) (c : ℝ) := (h c-c)/(1-c^2)

private theorem gap_pos {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) : 0 < 1-c^2 := by
  nlinarith [hc.1, hc.2]

theorem excess_deriv {m c : ℝ} {h : ℝ → ℝ} (hc : c ∈ Ico (0:ℝ) 1)
    (hd : HasDerivAt h (m*h c*excess h c) c) :
    HasDerivAt (excess h) (riccati m c (excess h c)) c := by
  have hh := gap_pos hc
  have hi := hasDerivAt_id' c
  convert (hd.fun_sub hi).div ((hi.fun_pow 2).const_sub 1) hh.ne' using 1
  · rfl
  unfold riccati excess
  norm_num
  field_simp
  ring

private theorem riccati_eq (m x : ℝ) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    (1-c^2)*riccati m c x = (m+2)*c*x + m*(1-c^2)*x^2 - 1 :=
  mul_div_cancel₀ _ (gap_pos hc).ne'

variable {N : ℝ} {x y : ℝ → ℝ}

/-- First sign safeguard in `chart:deficit`. -/
theorem excess_separation (hn : 3 ≤ N)
    (hx : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt x (riccati (N-1) c (x c)) c)
    (hy : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt y (riccati N c (y c)) c)
    (hxp : ∀ c ∈ Ico (0:ℝ) 1, x c ≤ 1)
    (hyp : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ y c) :
    ∀ c ∈ Ico (0:ℝ) 1, x c < 2*y c := by
  have hp : ∀ c ∈ Ico (0:ℝ) 1, 0 < 2*y c-x c := by
    apply positive_of_scaled_deriv (f := fun c => 2*y c-x c)
    · intro c hc
      linarith [hxp c hc, hyp c hc]
    intro c hc
    refine ⟨_, (((hasDerivAt_id' c).fun_pow 2).const_sub 1).fun_mul
      (((hy c hc).const_mul 2).fun_sub (hx c hc)), ?_⟩
    intro h
    change 2*y c-x c ≤ 0 at h
    have he := riccati_eq (N-1) (x c) hc
    have he' := riccati_eq N (y c) hc
    have hs := pow_le_pow_left₀ (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hyp c hc))
      (sub_nonpos.mp h) 2
    have hd := gap_pos hc
    norm_num
    linarith only [he, he', mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (show 0 ≤ N by linarith) hc.1) h,
      (mul_le_mul_of_nonneg_left (hxp c hc) hc.1), hc.2,
      mul_le_mul_of_nonneg_left hs (mul_nonneg (show 0 ≤ N-1 by linarith) hd.le),
      mul_nonneg (mul_nonneg (show 0 ≤ N-2 by linarith) hd.le) (sq_nonneg (y c))]
  exact fun c hc => sub_pos.mp (hp c hc)

private def slopeAux (N : ℝ) (x y : ℝ → ℝ) (c : ℝ) :=
  (N+1)*c*x c + (1-c^2)*x c*((N-1)*x c + N*y c) - 1

private theorem slopeAux_eq {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    slopeAux N x y c = (1-c^2)*(riccati (N-1) c (x c) + N*y c*x c) := by
  rw [mul_add, riccati_eq _ _ hc]
  unfold slopeAux
  ring

private theorem slopeAux_cross {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) (hn : 3 ≤ N)
    (hx : HasDerivAt x (riccati (N-1) c (x c)) c) (hy : HasDerivAt y (riccati N c (y c)) c)
    (hxp : 0 < x c) (hsep : x c < 2*y c) :
    ∃ v, HasDerivAt (fun t => (1-t^2)*slopeAux N x y t) v c ∧
      (slopeAux N x y c ≤ 0 → v < 0) := by
  have hd := gap_pos hc
  have hn' : 0 < N := by linarith
  have hcy : 0 < y c := by linarith
  have hi := hasDerivAt_id' c
  have hf := ((((hi.const_mul (N+1)).fun_mul hx).fun_add
    ((((hi.fun_pow 2).const_sub 1).fun_mul hx).fun_mul
      ((hx.const_mul (N-1)).fun_add (hy.const_mul N)))).sub_const 1)
  refine ⟨_, ((hi.fun_pow 2).const_sub 1).fun_mul hf, ?_⟩
  intro hz
  have hl : (N-1)*x c < N*(2*N-3)*y c := by
    have h1 := mul_lt_mul_of_pos_left hsep (show 0 < N-1 by linarith)
    have h2 : 2*(N-1) ≤ N*(2*N-3) := by nlinarith
    linarith only [h1, mul_le_mul_of_nonneg_right h2 hcy.le]
  have hc0 := hc.1
  have ha : 0 ≤ (N-3)*c*x c := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) hc0) hxp.le
  have hb : 0 ≤ N*c*y c := by positivity
  have hg : x c * (-(N-3)*c*x c - N*c*y c +
      (1-c^2)*x c*((N-1)*x c-N*(2*N-3)*y c)) < 0 := by
    apply mul_neg_of_pos_of_neg hxp
    linarith only [ha, hb, mul_neg_of_pos_of_neg (mul_pos hd hxp) (sub_neg.mpr hl)]
  have hcoef : 0 ≤ (N-1)*c + (1-c^2)*((2*N-3)*x c + N*y c) := by
    have h1 : 0 < N-1 := by linarith
    have h2 : 0 < 2*N-3 := by linarith
    positivity
  have hneg := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hd hg)
    (mul_nonpos_of_nonneg_of_nonpos hcoef hz)
  unfold slopeAux at hneg ⊢
  norm_num
  linarith only [hneg,
    congrArg (fun w => ((N+1)*c+(1-c^2)*((2*N-2)*x c+N*y c))*w) (riccati_eq (N-1) (x c) hc),
    congrArg (fun w => (1-c^2)*N*x c*w) (riccati_eq N (y c) hc)]

/-- Second crossing, for the derivative of `H*x`. -/
theorem slope_positive (hn : 3 ≤ N)
    (hx : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt x (riccati (N-1) c (x c)) c)
    (hy : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt y (riccati N c (y c)) c)
    (hxp : ∀ c ∈ Ico (0:ℝ) 1, x c ∈ Ioc (0:ℝ) 1)
    (hyp : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ y c) :
    ∀ c ∈ Ico (0:ℝ) 1, 0 < riccati (N-1) c (x c) + N*y c*x c := by
  have hsep := excess_separation hn hx hy (fun c hc => (hxp c hc).2) hyp
  have hf : ∀ c ∈ Ico (0:ℝ) 1, 0 < slopeAux N x y c := by
    apply positive_of_scaled_deriv
    · intro c hc
      have hc' := hc.1
      have hd := gap_pos hc
      have hx' := (hxp c hc).1
      have hy' := hyp c hc
      have hn' : 0 < N := by linarith
      have hn'' : 0 < N-1 := by linarith
      unfold slopeAux
      exact neg_le_sub_iff_le_add.mpr (by
        linarith only [show 0 ≤ (N+1)*c*x c+(1-c^2)*x c*((N-1)*x c+N*y c) by positivity])
    · exact fun c hc => slopeAux_cross hc hn (hx c hc) (hy c hc) (hxp c hc).1 (hsep c hc)
  intro c hc
  have h := hf c hc
  rw [slopeAux_eq hc] at h
  exact pos_of_mul_pos_right h (gap_pos hc).le

/-- The `chart:deficit` derivative sign, on the full half-open interval.
All analytic inputs are identities and bounds on `h,H`;
there is no monotonicity assumption on the deficit. -/
theorem kappa_strictAnti (hn : 3 ≤ N) {h H : ℝ → ℝ}
    (hh : ∀ c ∈ Ico (0:ℝ) 1, h c ∈ Ioc c 1)
    (hH : ∀ c ∈ Ico (0:ℝ) 1, c < H c)
    (dh : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt h ((N-1)*h c*excess h c) c)
    (dH : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt H (N*H c*excess H c) c) :
    StrictAntiOn (fun c => 1/N - H c * excess h c) (Ico 0 1) := by
  have dx := fun c hc => excess_deriv hc (dh c hc)
  have dy := fun c hc => excess_deriv hc (dH c hc)
  have hp (c) (hc : c ∈ Ico (0:ℝ) 1) : excess h c ∈ Ioc (0:ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr (hh c hc).1) (gap_pos hc), (div_le_one (gap_pos hc)).mpr ?_⟩
    nlinarith [hc.1, hc.2, (hh c hc).2]
  have haux := slope_positive hn dx dy hp fun c hc =>
    div_nonneg (sub_nonneg.mpr (hH c hc).le) (gap_pos hc).le
  have d (c) (hc : c ∈ Ico (0:ℝ) 1) :=
    ((dH c hc).fun_mul (dx c hc)).const_sub (1/N)
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (fun c hc => (d c hc).continuousAt.continuousWithinAt)
  intro c hc
  have hc' := interior_subset hc
  rw [(d c hc').deriv]
  linarith only [mul_pos (hc'.1.trans_lt (hH c hc')) (haux c hc')]

/-- `exitI m c` is the manuscript's `I_{m/2}(c)`. Writing the numerator
as a sine power avoids fractional powers even in odd dimensions. -/
def exitI (m : ℕ) (c : ℝ) := ∫ v in (0:ℝ)..arccos c, sin v ^ (m-1)

def exitH (m : ℕ) (c : ℝ) := sin (arccos c)^m / (m * exitI m c)

def kappaOne (n : ℕ) (c : ℝ) := 1/(n:ℝ) - exitH n c * excess (exitH (n-1)) c

theorem exitI_pos (m : ℕ) {c : ℝ} (hc : c < 1) : 0 < exitI m c := by
  have hp := arccos_pos.mpr hc
  apply intervalIntegral.integral_pos hp (by fun_prop)
  · intro v hv
    exact pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hv.1.le (hv.2.trans (arccos_le_pi _))) _
  obtain ⟨v, hv, hv'⟩ := exists_between hp
  exact ⟨v, ⟨hv.le, hv'.le⟩, pow_pos (sin_pos_of_pos_of_lt_pi hv
    (hv'.trans_le (arccos_le_pi _))) _⟩

theorem exitH_bounds {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    exitH m c ∈ Ioc c 1 := by
  have ht := arccos_pos.mpr hc.2
  have hπ := arccos_le_pi c
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hi := exitI_pos m hc.2
  have he : (∫ v in (0:ℝ)..arccos c, cos v * sin v^(m-1)) =
      sin (arccos c)^m / (m:ℝ) := by
    have hd (v : ℝ) : HasDerivAt (fun u => sin u^m / (m:ℝ))
        (cos v * sin v^(m-1)) v := by
      convert ((hasDerivAt_sin v).fun_pow m).div_const (m:ℝ) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (by exact (show Continuous (fun v => cos v * sin v^(m-1)) by fun_prop).intervalIntegrable _ _)]
    simp [hm.ne']
  have hcos := cos_arccos (show -1 ≤ c by linarith [hc.1]) hc.2.le
  rw [exitH, ← div_div, ← he, Set.mem_Ioc, lt_div_iff₀ hi, div_le_one hi]
  unfold exitI
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
      (by fun_prop) (by fun_prop)
    · intro v hv
      have hs := sin_nonneg_of_nonneg_of_le_pi hv.1.le (hv.2.trans hπ)
      exact mul_le_mul_of_nonneg_right (hcos ▸ cos_le_cos_of_nonneg_of_le_pi hv.1.le hπ hv.2)
        (pow_nonneg hs _)
    obtain ⟨v, hv, hv'⟩ := exists_between ht
    exact ⟨v, ⟨hv.le, hv'.le⟩, mul_lt_mul_of_pos_right
      (hcos ▸ cos_lt_cos_of_nonneg_of_le_pi hv.le hπ hv')
      (pow_pos (sin_pos_of_pos_of_lt_pi hv (hv'.trans_le hπ)) _)⟩
  · apply intervalIntegral.integral_mono_on ht.le
      ((show Continuous (fun v => cos v * sin v^(m-1)) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun v => sin v^(m-1)) by fun_prop).intervalIntegrable _ _)
    exact fun v hv => mul_le_of_le_one_left (pow_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans hπ)) _) (cos_le_one _)

theorem exitH_deriv {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    HasDerivAt (exitH m) (m * exitH m c * excess (exitH m) c) c := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hi := exitI_pos m hc.2
  have hco : Continuous (fun v => sin v ^ (m-1)) := by fun_prop
  have ht := hasDerivAt_arccos (show c ≠ -1 by linarith [hc.1]) hc.2.ne
  have hd : HasDerivAt (exitI m) (sin (arccos c)^(m-1) * -(1/√(1-c^2))) c :=
    (intervalIntegral.integral_hasDerivAt_right (hco.intervalIntegrable 0 (arccos c))
      (hco.stronglyMeasurableAtFilter _ _) hco.continuousAt).comp c ht
  have hs := ((hasDerivAt_sin (arccos c)).fun_pow m).comp c ht
  have hpos := gap_pos hc
  have hr := sqrt_pos_of_pos hpos
  convert hs.fun_div (hd.const_mul (m:ℝ)) (mul_pos hm' hi).ne' using 1
  · rfl
  unfold excess exitH
  simp only [Function.comp_apply, sin_arccos, cos_arccos (show -1 ≤ c by linarith [hc.1]) hc.2.le]
  have he : √(1-c^2)^m = √(1-c^2)^(m-1)*√(1-c^2) := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [he]
  conv_lhs => rhs; rhs; rw [← sq_sqrt hpos.le]
  field_simp
  ring

/-- `chart:deficit` for the actual exit integrals, unconditionally. -/
theorem kappaOne_strictAnti (hn : 3 ≤ n) : StrictAntiOn (kappaOne n) (Ico 0 1) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < n-1 := by omega
  refine kappa_strictAnti hn' (h := exitH (n-1)) (H := exitH n)
    (fun _ hc => exitH_bounds hm hc) (fun _ hc => (exitH_bounds (by omega : 0 < n) hc).1)
    (fun c hc => ?_) (fun _ hc => exitH_deriv (by omega) hc)
  simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using exitH_deriv hm hc

def exitPsi (n : ℕ) (c : ℝ) := exitI (n-1) (-1) / exitI (n-1) c

def exitEll (n : ℕ) (c : ℝ) :=
  exitH (n-1) c * (1 - ((n-1 : ℝ)/n)*c/exitH n c)

def exitP (r : Reference n) (c : ℝ) :=
  exitPsi n c/r.ψ - 1 + r.C*(r.h*exitEll n c-r.l*exitH (n-1) c)

def kappaTwo (n : ℕ) (c : ℝ) := 1/(n:ℝ) - exitH n c*exitEll n c

def exitSlope (n : ℕ) (c : ℝ) :=
  kappaTwo n c / (exitH n c * (exitH (n-1) c-c))

def multiplier (n : ℕ) (c : ℝ) :=
  1 / ((exitH (n-1) c-c)*(exitEll n c + exitH (n-1) c*exitSlope n c))

private theorem adjacent_exit_order (hn : 3 ≤ n) :
    ∀ c ∈ Ico (0:ℝ) 1, exitH n c < exitH (n-1) c := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < n-1 := by omega
  have ho : ∀ c ∈ Ico (0:ℝ) 1, 0 < exitH (n-1) c - exitH n c := by
    apply positive_of_scaled_deriv (f := fun c => exitH (n-1) c - exitH n c)
    · intro c hc
      linarith [hc.1, (exitH_bounds hm hc).1, (exitH_bounds (by omega : 0 < n) hc).2]
    intro c hc
    have hx := exitH_deriv hm hc
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hx
    have hy := exitH_deriv (by omega : 0 < n) hc
    have hh := (exitH_bounds hm hc).1
    have hH := (exitH_bounds (by omega : 0 < n) hc).1
    have hd := gap_pos hc
    refine ⟨_, (((hasDerivAt_id' c).fun_pow 2).const_sub 1).fun_mul (hx.fun_sub hy), ?_⟩
    intro h
    change exitH (n-1) c - exitH n c ≤ 0 at h
    have hfac : 0 ≤ ((n:ℝ)-1)*(exitH (n-1) c + exitH n c-c)-2*c := by
      nlinarith [hc.1]
    have hneg := sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hfac h)
      (mul_pos (hc.1.trans_lt hH) (sub_pos.mpr hH)))
    norm_num
    unfold excess
    field_simp
    linarith only [hneg]
  exact fun c hc => sub_pos.mp (ho c hc)

private theorem exit_variance (hn : 3 ≤ n) :
    ∀ c ∈ Ico (0:ℝ) 1, 0 < 1/(n:ℝ)-exitH (n-1) c^2+
      ((n-1:ℝ)/n)*c*exitH (n-1) c := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hm : 0 < n-1 := by omega
  apply positive_of_scaled_deriv
  · intro c hc
    have hh := exitH_bounds hm hc
    have hh' := hc.1.trans_lt hh.1
    have hc' := hc.1
    linarith only [one_div_pos.mpr hn0, pow_le_pow_left₀ hh'.le hh.2 2,
      show 0 ≤ ((n-1:ℝ)/n)*c*exitH (n-1) c by positivity]
  intro c hc
  have hx := exitH_deriv hm hc
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hx
  have hi := hasDerivAt_id' c
  have hh := (exitH_bounds hm hc).1
  have hd := gap_pos hc
  refine ⟨_, ((hi.fun_pow 2).const_sub 1).fun_mul
    (((hx.fun_pow 2).const_sub (1/(n:ℝ))).fun_add
      ((hi.const_mul ((n-1:ℝ)/n)).fun_mul hx)), ?_⟩
  intro h
  have hfac : 0 ≤ ((n:ℝ)-1)*exitH (n-1) c - 2*c := by nlinarith [hc.1]
  have hneg := sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hfac h)
    (mul_pos (mul_pos hn1 (hc.1.trans_lt hh)) (sq_pos_of_pos (sub_pos.mpr hh))))
  norm_num
  unfold excess
  field_simp at hneg ⊢
  linarith only [hneg]

theorem kappaOne_pos (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    0 < kappaOne n c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := sub_pos.mpr (exitH_bounds (by omega : 0 < n-1) hc).1
  have hv := exit_variance hn c hc
  rw [kappaOne, excess, sub_pos, ← mul_div_assoc, div_lt_div_iff₀ (gap_pos hc) hn']
  field_simp at hv
  linarith only [hv, mul_nonneg hc.1 hh.le, mul_lt_mul_of_pos_right
    (adjacent_exit_order hn c hc) (mul_pos hh hn')]

theorem kappaTwo_pos (hn : 3 ≤ n) {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) :
    0 < kappaTwo n c := by
  have hH := hc.1.trans_lt (exitH_bounds (by omega : 0 < n) hc).1
  have hh := hc.1.trans_lt (exitH_bounds (by omega : 0 < n-1) hc).1
  have he : kappaTwo n c =
      1/(n:ℝ)-exitH (n-1) c*exitH n c+((n-1:ℝ)/n)*c*exitH (n-1) c := by
    unfold kappaTwo exitEll
    field_simp
    ring
  rw [he]
  linarith only [exit_variance hn c hc, mul_lt_mul_of_pos_left (adjacent_exit_order hn c hc) hh]

/-- The reference need not be a root. This realizes the normalized constants
from an actual exit, leaving only the numerical reference test. -/
def referenceAt (hn : 3 ≤ n) {c k : ℝ} (hc : c ∈ Ico (0:ℝ) 1)
    (hk : 0 ≤ k)
    (htest : multiplier n c * ((n+1:ℝ)/(n:ℝ)^2) ≤
      2*exitH (n-1) c * (1/(exitH (n-1) c-c) + 2*k*exitH (n-1) c)) : Reference n := by
  have hh := (exitH_bounds (by omega : 0 < n-1) hc).1
  have hH := (exitH_bounds (by omega : 0 < n) hc).1
  have hh' := hc.1.trans_lt hh
  have hH' := hc.1.trans_lt hH
  have hg := sub_pos.mpr hh
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < exitEll n c := by
    apply mul_pos hh'
    apply sub_pos.mpr
    apply (div_lt_one hH').mpr
    apply lt_of_le_of_lt _ hH
    exact mul_le_of_le_one_left hc.1 ((div_le_one hn').mpr (by linarith))
  have hb : 0 < exitSlope n c := div_pos (kappaTwo_pos hn hc) (mul_pos hH' hg)
  have he := add_pos hl (mul_pos hh' hb)
  have hC : 0 < multiplier n c := one_div_pos.mpr (mul_pos hg he)
  refine ⟨exitH (n-1) c, exitEll n c, exitSlope n c, multiplier n c, exitPsi n c, k,
    hh', hl, hb, hC, div_pos (exitI_pos _ (by norm_num)) (exitI_pos _ hc.2), hk, ?_⟩
  have hs : multiplier n c * (exitEll n c + exitH (n-1) c*exitSlope n c) =
      1 / (exitH (n-1) c-c) := by
    unfold multiplier
    rw [← div_div, div_mul_cancel₀ _ he.ne']
  rw [hs]
  exact htest

theorem kappaOne_no_left_deficit (hn : 3 ≤ n) {c c₀ : ℝ}
    (hc : 0 ≤ c) (hle : c ≤ c₀) (h₀ : c₀ < 1) :
    max (kappaOne n c₀ - kappaOne n c) 0 = 0 := by
  exact max_eq_right (sub_nonpos.mpr ((kappaOne_strictAnti hn).antitoneOn
    ⟨hc, hle.trans_lt h₀⟩ ⟨hc.trans hle, h₀⟩ hle))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {c : Fin n → Ω → ℝ}

/-- The mean identities from the spherical simplex law and Aquila's
one-coordinate moment inequality. The two tangents below are pointwise
conditions on the actual exits, not bounds on their averages. -/
structure ExitLaw (μ : Measure Ω) (c : Fin n → Ω → ℝ) (b : Basis (Fin n) ℝ E)
    (r : Reference n) (a p : Fin n → ℝ) : Prop where
  integrable_h : ∀ i, Integrable (fun ω => exitH (n-1) (c i ω)) μ
  integrable_l : ∀ i, Integrable (fun ω => exitEll n (c i ω)) μ
  integrable_p : ∀ i, Integrable (fun ω => exitPsi n (c i ω)) μ
  mean_h : ∀ i, (∫ ω, exitH (n-1) (c i ω) ∂μ) = ⟪b i, b.equivFun.symm a⟫
  mean_l : ∀ i, (∫ ω, exitEll n (c i ω) ∂μ) = a i
  mean_p : ∀ i, (∫ ω, exitPsi n (c i ω) ∂μ) = p i
  price_eq : ∑ i, p i = price (basisForm b)
  moment : ∀ i, ⟪b i, b.equivFun.symm a⟫ * a i ≤ (n + 1 : ℝ)/(n : ℝ)^2
  lower : ∀ i, ∀ᵐ ω ∂μ, (n:ℝ)⁻¹ ≤ exitEll n (c i ω)
  tangent_l : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ r.B (exitH (n-1) (c i ω)-r.h) (exitEll n (c i ω))
  tangent_p : ∀ i, ∀ᵐ ω ∂μ, r.k*(exitH (n-1) (c i ω)-r.h)^2 ≤
    r.U (exitH (n-1) (c i ω)-r.h) (exitPsi n (c i ω))

theorem ExitLaw.means (m : ExitLaw μ c b r a p) : ExitMeans b r a p := by
  refine ⟨m.price_eq, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have h := integral_mono_ae (integrable_const _) (m.integrable_l i) (m.lower i)
    simpa [m.mean_l] using h
  · simpa [zMean] using m.moment i
  · let z := zMean b r a i
    have hi : Integrable (fun ω => exitH (n-1) (c i ω)-r.h) μ :=
      (m.integrable_h i).sub (integrable_const r.h)
    have hj : Integrable (fun ω => exitPsi n (c i ω)/r.ψ-1) μ :=
      ((m.integrable_p i).div_const r.ψ).sub (integrable_const 1)
    have hl := (hi.const_mul (2*r.k*z)).sub (integrable_const (r.k*z^2))
    have hr := hj.sub (hi.const_mul (r.C*(r.l+r.h*r.b)))
    have hle : (∫ ω, 2*r.k*z*(exitH (n-1) (c i ω)-r.h)-r.k*z^2 ∂μ) ≤
        ∫ ω, r.U (exitH (n-1) (c i ω)-r.h) (exitPsi n (c i ω)) ∂μ := by
      apply integral_mono_ae hl hr
      filter_upwards [m.tangent_p i] with ω hω
      apply le_trans _ hω
      simp only [Pi.sub_apply]
      linarith only [mul_nonneg r.knonneg (sq_nonneg (exitH (n-1) (c i ω)-r.h-z))]
    unfold Reference.U at hle ⊢
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_sub hj (hi.const_mul _), integral_const_mul (r.C*(r.l+r.h*r.b)),
      integral_sub (m.integrable_h i) (integrable_const _),
      integral_sub ((m.integrable_p i).div_const _) (integrable_const _), integral_div,
      m.mean_h, m.mean_p] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    unfold z zMean at hle
    unfold zMean
    linarith only [hle]
  · have hi : Integrable (fun ω => exitH (n-1) (c i ω)-r.h) μ :=
      (m.integrable_h i).sub (integrable_const r.h)
    have hj : Integrable (fun ω => exitEll n (c i ω)-r.l) μ :=
      (m.integrable_l i).sub (integrable_const r.l)
    have hb : 0 ≤ ∫ ω, r.B (exitH (n-1) (c i ω)-r.h) (exitEll n (c i ω)) ∂μ :=
      integral_nonneg_of_ae (m.tangent_l i)
    unfold Reference.B at hb
    rw [integral_add hj (hi.const_mul _), integral_const_mul,
      integral_sub (m.integrable_h i) (integrable_const _),
      integral_sub (m.integrable_l i) (integrable_const _), m.mean_h, m.mean_l] at hb
    simpa [Reference.B, zMean] using hb

theorem ExitLaw.mean_P (m : ExitLaw μ c b r a p) (i : Fin n) :
    Integrable (fun ω => exitP r (c i ω)) μ ∧
    (∫ ω, exitP r (c i ω) ∂μ) = r.P (zMean b r a i) (a i) (p i) := by
  have hi : Integrable (fun ω => exitPsi n (c i ω)/r.ψ-1) μ :=
    ((m.integrable_p i).div_const r.ψ).sub (integrable_const 1)
  have hj : Integrable (fun ω => r.h*exitEll n (c i ω)-r.l*exitH (n-1) (c i ω)) μ :=
    ((m.integrable_l i).const_mul r.h).sub ((m.integrable_h i).const_mul r.l)
  refine ⟨hi.add (hj.const_mul _), ?_⟩
  unfold exitP
  rw [integral_add hi (hj.const_mul _), integral_const_mul,
    integral_sub ((m.integrable_p i).div_const _) (integrable_const _),
    integral_sub ((m.integrable_l i).const_mul _) ((m.integrable_h i).const_mul _),
    integral_div, integral_const_mul, integral_const_mul, m.mean_p, m.mean_h, m.mean_l]
  simp only [integral_const, probReal_univ, one_smul]
  unfold Reference.P Reference.U Reference.B zMean
  ring

/-- Integrated exit comparison. `F` can be the signed error or just the
positive part of the deficit. For `κ₁` the latter vanishes to the left of
a nonnegative reference on `[0,1)` by `kappaOne_strictAnti`. -/
theorem ExitLaw.error (m : ExitLaw μ c b r a p)
    (hn : 0 < (n : ℝ)) (hlam : 0 < lam) (ax : Axis b t lam)
    (hprice : price (basisForm b) ≤ regularPrice n (n*lam))
    (hΔ : r.budget (n*lam) ≤ Δ) (he : r.eta Δ < 1)
    {F : ℝ → ℝ} {B : ℝ}
    (hint : ∀ i, Integrable (fun ω => F (c i ω)^2) μ)
    (herr : ∀ i, ∀ᵐ ω ∂μ, |F (c i ω)| ≤ B * √(exitP r (c i ω))) :
    (∑ i, ∫ ω, F (c i ω)^2 ∂μ) ≤ B^2*r.fSq Δ := by
  have M := m.means
  obtain ⟨_, hJ, _⟩ := M.concentration hn hlam ax hprice hΔ
  have hf := (r.small_exits M.price_tangent M.l_tangent M.moment hJ he).2.1
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (sq_nonneg B))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← (m.mean_P i).2, ← integral_const_mul]
  apply integral_mono_ae (hint i) ((m.mean_P i).1.const_mul _)
  filter_upwards [herr i, m.tangent_l i, m.tangent_p i] with ω hω hl hp
  have hu := (mul_nonneg r.knonneg (sq_nonneg _)).trans hp
  have hP : 0 ≤ exitP r (c i ω) := by
    have h := add_nonneg hu (mul_nonneg (mul_pos r.Cpos r.hpos).le hl)
    unfold Reference.U Reference.B at h
    unfold exitP
    linarith only [h]
  have h := pow_le_pow_left₀ (abs_nonneg _) hω 2
  rwa [sq_abs, mul_pow, sq_sqrt hP] at h

/-- The unsharpened mean bound used when the `f²/Q + η` test is unavailable. -/
theorem ExitLaw.ell_error (m : ExitLaw μ c b r a p)
    (hn : 0 < (n : ℝ)) (hlam : 0 < lam) (ax : Axis b t lam)
    (hprice : price (basisForm b) ≤ regularPrice n (n*lam))
    (hΔ : r.budget (n*lam) ≤ Δ) (he : r.eta Δ < 1) {B : ℝ}
    (hint : ∀ i, Integrable (fun ω => (exitEll n (c i ω)-r.l)^2) μ)
    (herr : ∀ i, ∀ᵐ ω ∂μ, |exitEll n (c i ω)-r.l| ≤ B * √(exitP r (c i ω))) :
    (∑ i, (a i-r.l)^2) ≤ B^2*r.fSq Δ := by
  apply le_trans _ (m.error hn hlam ax hprice hΔ he (F := fun t => exitEll n t-r.l) hint herr)
  refine sum_le_sum fun i _ => ?_
  have hi : Integrable (fun ω => exitEll n (c i ω)-r.l) μ :=
    (m.integrable_l i).sub (integrable_const _)
  have hle : (∫ ω, 2*(a i-r.l)*(exitEll n (c i ω)-r.l)-(a i-r.l)^2 ∂μ) ≤
      ∫ ω, (exitEll n (c i ω)-r.l)^2 ∂μ := by
    apply integral_mono ((hi.const_mul _).sub (integrable_const _)) (hint i)
    intro ω
    simp only [Pi.sub_apply]
    linarith only [sq_nonneg (exitEll n (c i ω)-a i)]
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_sub (m.integrable_l i) (integrable_const _), m.mean_l] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith only [hle]

/-- The small-budget mean estimate and resulting displacement in a single
statement, with no tangent remainder, `J`, or moment bound on the errors
required as an input. -/
theorem ExitMeans.small_displacement (m : ExitMeans b r a p) (hn : 0 < (n : ℝ))
    (hlam : 0 < lam) (ax : Axis b t lam)
    (hprice : price (basisForm b) ≤ regularPrice n (n*lam))
    (hΔ : r.budget (n*lam) ≤ Δ) (he : r.eta Δ < 1) (hf : r.fSq Δ/r.Q+r.eta Δ ≤ 1)
    {D u : ℝ} (hD : 0 ≤ D) (hG : ∀ x, basisForm b x ≤ D * ∑ i, x i ^ 2)
    (hu : Δ/(2*r.C*r.h) ≤ u ∨ (t = (fun _ => 1) ∧ u = 0)) :
    let δ := ChartConcentration.displacement r Δ D (√(r.b*Δ/r.C)) lam u
    (∑ i, (a i-r.l)^2) ≤ r.b*Δ/r.C ∧
    centroidSq b - lam ∈ Icc 0 δ ∧ meanParameter b ∈ Icc (n*lam) (n*lam+n*δ) := by
  obtain ⟨hd, hj, _⟩ := m.concentration hn hlam ax hprice hΔ
  have h := (r.small_exits m.price_tangent m.l_tangent m.moment hj he).2.2 hf
  refine ⟨h, m.displacement hn hlam ax hprice hΔ hD hG (sqrt_nonneg _) ?_ hu⟩
  rwa [sq_sqrt (div_nonneg (mul_nonneg r.bpos.le hd) r.Cpos.le)]

/-- The price really is strictly larger than the positive-orthant multiplicity:
the open orthant around a point with exactly one negative entry has positive mass. -/
theorem regularPrice_gt (hn : 1 < n) {K : ℝ} (hK : 0 < K) (hKn : K < n) :
    (n : ℝ) < regularPrice n K := by
  have hi := regular_integrable hn hK hKn
  have hs : 0 < ∫ x in singleCone n, density (regularForm n K) x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (f := density (regularForm n K))
      (Eventually.of_forall (fun _ => (exp_pos _).le)) hi.integrableOn).mpr
    have he : Function.support (density (regularForm n K)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (exp_pos _).ne'
    rw [he, Set.univ_inter]
    let i : Fin n := ⟨0, by omega⟩
    let s := {x : Fin n → ℝ | x i < 0} ∩ freedCone i
    have hop : IsOpen s := (isOpen_lt (continuous_apply i) continuous_const).inter (open_freedCone i)
    have hne : s.Nonempty := ⟨fun j => if j = i then -1 else 1, by simp,
      fun j hj => by simp [hj]⟩
    exact (hop.measure_pos volume hne).trans_le (measure_mono fun x hx =>
      ⟨i, le_of_lt hx.1, fun j hj => by_contra fun hji => hj.not_gt (hx.2 j hji)⟩)
  exact lt_add_of_pos_right _ (div_pos hs (density_mass_pos hi))

end
end SphericalCovering.ChartConcentration

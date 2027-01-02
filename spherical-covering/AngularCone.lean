module

public import AngularPartition
public import AngularCenter

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss
open MeasureTheory Real Finset Module
open scoped RealInnerProductSpace

variable {n : ℕ} {K x T c t shift : ℝ} {D : Operator (Fin n)}
  {H C b : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}

/-- Expectation on the scalar ray with the positive-coordinate restriction. -/
def rayAverage (n : ℕ) (x : ℝ) (U : ℝ → ℝ) : ℝ :=
  (∫ y in Set.Ioi (0 : ℝ), U y * angularKernel n x y) / angularM n x

def rayY (n : ℕ) (K x y : ℝ) := √K * y * angularZ n x y

def rayS (n : ℕ) (K T x y : ℝ) := T * angularZ n x y + rayY n K x y / n

def rayV (n : ℕ) (K T x : ℝ) := √K * (x - (n * regularA n K / √K) * T)

def rayExcess (n : ℕ) (K c t x : ℝ) :=
  tangentValue n c x - tangentValue n c t + tangentBeta n K c t *
    (K * (√K * SignedTangent.L n x) - √K * SignedTangent.H n x)

namespace DiagonalFields
variable (φ : DiagonalFields n K shift)

def rayP (c : ℝ) (H C : ℝ → ℝ) (T x : ℝ) :=
  tangentValue n c x - rayAverage n x fun y =>
    let S := rayS n K T x y
    let V := rayV n K T x * angularZ n x y
    (S - rayY n K x y) * H S + V * C S + φ.f T + φ.g T * V + (1-eps)

def rayJ (C b : ℝ → ℝ) (T x : ℝ) :=
  rayAverage n x fun y =>
    let S := rayS n K T x y
    let V := rayV n K T x * angularZ n x y
    rayY n K x y * C S - b S + theta * (V * C S) - (φ.j T + shift)

/-- Only the two free scalar arguments remain. The two projection bounds
are consequences of the signed chamber condition, not certificate inputs. -/
def ConeTests (R : Band) (c t : ℝ) (H C b : ℝ → ℝ) : Prop :=
  ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, x^2 < n →
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → T ≤ 1-(√K-x)^2/(2*n) →
    let P := φ.rayP c H C T x
    let p := rayExcess n K c t x
    0 ≤ P ∧ (rayV n K T x * (angularN n x / angularM n x))^2 ≤ R.row.av * (1+2*p) * P ∧
      (φ.rayJ C b T x)^2 ≤ R.row.aj * (1+2*p) * P

end DiagonalFields

namespace ConeTransfer

local notation "d" => regularD n K
local notation "a" => regularA n K
local notation "gauss" => SphericalCovering.density

structure Geometry (D : Operator (Fin n)) (K : ℝ) : Prop where
  dim : 3 < (n : ℝ)
  pos : 0 < K
  signed : Signed (gram D (regularD n K) (regularA n K)) K
  symm : SymmetricDeformation D
  diag : ZeroDiagonal D
  pd : ∀ v ≠ 0, 0 < gramQuadratic D (regularD n K) (regularA n K) v
  finite : Integrable (gauss (gramQuadratic D (regularD n K) (regularA n K)))

variable (g : Geometry D K) (i : Fin n)

theorem Geometry.da (g : Geometry D K) : d + a = 1 := by
  have h : 0 < (n : ℝ)-1 := by linarith [g.dim]
  unfold regularD regularA
  field_simp
  ring

def along (D : Operator (Fin n)) (K : ℝ) (i : Fin n) (w : Fin n → ℝ) (y : ℝ) :=
  Function.update w i (rayScale D (regularD n K) (regularA n K) K w * y)

structure Deleted (i : Fin n) (w : Fin n → ℝ) : Prop where
  nonneg : 0 ≤ w
  zero : w i = 0
  ne : w ≠ 0

variable {i} {w : Fin n → ℝ}

theorem Deleted.along_nonneg (hw : Deleted i w) {y : ℝ} (hy : 0 < y) :
    0 ≤ along D K i w y := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [along, Function.update_self, Pi.zero_apply, rayScale]
    positivity
  rw [along, Function.update_of_ne he]
  exact hw.nonneg j

include g

theorem band (hw : Deleted i w) : exitX D d a K i w ∈ SignedTangent.band n :=
  abs_lt.mp (exitX_strict g.signed g.symm g.diag g.da g.pos g.pd hw.nonneg i)

theorem ray_coords (hw : Deleted i w) {y : ℝ} (hy : 0 < y) :
    let u := along D K i w y
    let W := angularW D d a K u
    let z := exitX D d a K i w
    let T := exitT D d a K i w
    exitT D d a K i u = T ∧ W i = rayY n K z y ∧
    gram D d a W i = √K * (z+y) * angularZ n z y ∧
    angularS D d a K u = rayS n K T z y ∧ D W i = rayV n K T z * angularZ n z y := by
  intro u W z T
  let Z := angularZ n z y
  let Y := rayY n K z y
  let W₀ := angularW D d a K w
  let b := rayScale D d a K w
  have hk := g.pos
  have hn : 0 < (n : ℝ) := by linarith [g.dim]
  have hq := g.pd w hw.ne
  have hb : 0 < b := by unfold b rayScale; positivity
  have hdel : deleteCoord i w = w := by simp [deleteCoord, hw.zero]
  have hu : u = w + (b*y) • Pi.single i 1 := by
    funext j
    by_cases h : j = i <;> simp [u,along,h,hw.zero,b]
  have hd : deleteCoord i u = w := by
    rw [deleteCoord,hu]
    simp [hw.zero]
  obtain ⟨h₁,h₂⟩ := ray_angular_coordinates g.symm g.diag g.da hk i hw.zero hq y
  have hW : W = Z • W₀ + Y • Pi.single i 1 := by
    let s := √(n*K) / √(gramQuadratic D d a u)
    have hsy : s * (b*y) = Y := by
      have hui : u i = b*y := Function.update_self _ _ _
      rw [← hui]
      exact h₁
    have hs : s = Z * (√(n*K) / √(gramQuadratic D d a w)) := by
      apply mul_right_cancel₀ (mul_pos hb hy).ne'
      rw [hsy]
      unfold b rayScale Y rayY Z
      field_simp
    change s • u = Z • ((√(n*K) / √(gramQuadratic D d a w)) • w) + _
    rw [hu, smul_add, smul_smul, smul_smul, hsy, hs]
  refine ⟨?_,h₁,h₂,?_,?_⟩
  · unfold T exitT
    rw [hd,hdel]
  · change (∑ j, W j)/n = _
    have ht : T = (∑ j, W₀ j)/n := by unfold T exitT; rw [hdel]
    rw [hW,rayS,ht]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum]
    simp [Pi.single_apply]
    unfold Z Y
    ring
  · have hv := exit_residual D d a hk i w
    rw [hdel] at hv
    rw [hW,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,g.diag i,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_comm]
    exact congrArg (fun z' => z' * Z) hv

omit g

abbrev Stat (n : ℕ) := (Fin n → ℝ) → ℝ

/-- The functions to which the disintegration is applied are bounded on
the orthant and homogeneous of degree zero. -/
structure Good (F : Stat n) : Prop where
  meas : Measurable F
  scale : ∀ r : ℝ, 0 < r → ∀ w, F (r • w) = F w
  bound : ∃ M : ℝ, ∀ w, 0 ≤ w → |F w| ≤ M

variable {F G : Stat n}

theorem Good.const (b : ℝ) : Good (fun _ : Fin n → ℝ => b) :=
  ⟨measurable_const, fun _ _ _ => rfl, ⟨|b|, fun _ _ => le_rfl⟩⟩

theorem Good.add (hf : Good F) (hg : Good G) : Good (fun w => F w + G w) := by
  obtain ⟨u,hu⟩ := hf.bound
  obtain ⟨v,hv⟩ := hg.bound
  exact ⟨hf.meas.fun_add hg.meas, fun r hr w => by rw [hf.scale r hr,hg.scale r hr],
    u+v, fun w hw => (abs_add_le _ _).trans (add_le_add (hu w hw) (hv w hw))⟩

theorem Good.mul (hf : Good F) (hg : Good G) : Good (fun w => F w * G w) := by
  obtain ⟨u,hu⟩ := hf.bound
  obtain ⟨v,hv⟩ := hg.bound
  refine ⟨hf.meas.fun_mul hg.meas, fun r hr w => by rw [hf.scale r hr,hg.scale r hr],
    u*v, fun w hw => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hu w hw) (hv w hw) (abs_nonneg _) ((abs_nonneg _).trans (hu w hw))

theorem Good.sub (hf : Good F) (hg : Good G) : Good (fun w => F w - G w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((Good.const (-1)).mul hg)

def mean (D : Operator (Fin n)) (K : ℝ) (F : Stat n) :=
  ∫ w, F w * density (gram D (regularD n K) (regularA n K)) K w ∂orthant (Fin n)

def cond (D : Operator (Fin n)) (K : ℝ) (i : Fin n) (w : Fin n → ℝ) (F : Stat n) :=
  rayAverage n (exitX D (regularD n K) (regularA n K) K i w)
    (fun y => F (along D K i w y))

include g

theorem Geometry.hn : 0 < (n : ℝ) := by linarith [g.dim]

theorem angular_good {f : Stat n} (hf : Continuous f) : Good (fun w => f (angularW D d a K w)) := by
  have hm : Measurable (angularW D d a K) :=
    (measurable_const.div (gramQuadratic_continuous D d a).sqrt.measurable).smul measurable_id
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (n : ℝ)).bddAbove_image hf.abs.continuousOn
  refine ⟨hf.measurable.comp hm, fun r hr w => by rw [angularW_smul D d a K hr],
    M, fun w hw => hM ⟨_, Metric.mem_closedBall.mpr ?_, rfl⟩⟩
  rw [dist_zero_right]
  exact angularW_norm_le g.signed g.hn g.pos hw

theorem exit_good {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hb : ∀ z ∈ Set.Icc (0 : ℝ) 1, |f z| ≤ M) (i : Fin n) :
    Good (fun w => exitField D d a K f w i) :=
  ⟨exitField_measurable D d a K hf i, fun r hr w => congrFun (exitField_smul D d a K f r hr w) i,
    M, fun _ hw => hb _ (exitT_bounds g.signed g.pos hw i)⟩

theorem mean_int (hf : Good F) :
    Integrable (fun w => F w * density (gram D d a) K w) (orthant (Fin n)) := by
  obtain ⟨M,hM⟩ := hf.bound
  have h := density_law g.signed (gram_continuous D d a) g.pos (by simpa using g.hn) D
  refine (h.finite.const_mul M).mono' (hf.meas.mul h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ici (0 : Fin n → ℝ)) from measurableSet_Ici)] with w hw
  rw [Real.norm_eq_abs, abs_mul,abs_of_pos (h.pos w)]
  exact mul_le_mul_of_nonneg_right (hM w hw) (h.pos w).le

theorem mean_const (v : ℝ) : mean D K (fun _ => v) = v := by
  have h := density_law g.signed (gram_continuous D d a) g.pos (by simpa using g.hn) D
  rw [mean, integral_const_mul, h.prob, mul_one]

theorem mean_add (hf : Good F) (hg : Good G) :
    mean D K (fun w => F w + G w) = mean D K F + mean D K G := by
  simp only [mean, add_mul, integral_add (mean_int g hf) (mean_int g hg)]

omit g in
theorem mean_mul (v : ℝ) (F : Stat n) :
    mean D K (fun w => v * F w) = v * mean D K F := by
  simp only [mean,mul_assoc,integral_const_mul]

omit g in
theorem mass_pos_ray (hn : 3 < (n : ℝ)) (hx : x ∈ SignedTangent.band n) :
    0 < angularM n x := by
  have hp : 0 < (n : ℝ) := by linarith
  have hq := SignedTangent.q_pos hp (by linarith : 2 < (n : ℝ)-1) hx
  rw [← angular_tail_mass hn hx] at hq
  exact pos_of_mul_pos_right hq
    (mul_pos (div_pos (SignedTangent.rad_pos hp hx) hp) (SignedTangent.f_pos hp hx)).le

theorem cond_int (hw : Deleted i w) (hf : Good F) :
    let x := exitX D d a K i w
    IntegrableOn (fun y => F (along D K i w y) * angularKernel n x y) (Set.Ioi 0) := by
  intro x
  obtain ⟨M,hM⟩ := hf.bound
  have hi : IntegrableOn (angularKernel n x) (Set.Ioi 0) := by
    by_contra h
    exact (mass_pos_ray g.dim (band g hw)).ne' (integral_undef h)
  have ha : Measurable (along D K i w) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases he : j = i
    · subst j
      simp only [along, Function.update_self]
      fun_prop
    · simp only [along, Function.update_of_ne he]
      exact measurable_const
  refine (hi.norm.const_mul M).mono'
    ((hf.meas.comp ha).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)] with y hy
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM _ (hw.along_nonneg hy)) (norm_nonneg _)

theorem cond_const (hw : Deleted i w) (v : ℝ) : cond D K i w (fun _ => v) = v := by
  rw [cond,rayAverage,integral_const_mul]
  exact mul_div_cancel_right₀ _ (mass_pos_ray g.dim (band g hw)).ne'

theorem cond_add (hw : Deleted i w) (hf : Good F) (hg : Good G) :
    cond D K i w (fun z => F z + G z) = cond D K i w F + cond D K i w G := by
  simp only [cond,rayAverage,add_mul,integral_add (cond_int g hw hf) (cond_int g hw hg),add_div]

omit g in
theorem cond_mul (v : ℝ) (F : Stat n) :
    cond D K i w (fun z => v * F z) = v * cond D K i w F := by
  simp only [cond,rayAverage,mul_assoc,integral_const_mul,mul_div_assoc]

/-- Transfer any linear support inequality. The same coefficient multiplies
the freed-ray price on the deleted section and on the full orthant. -/
theorem transfer (i : Fin n) (hf : Good F) (c : ℝ)
    (h : ∀ w, Deleted i w → cond D K i w F ≤ tangentValue n c (exitX D d a K i w)) :
    mean D K F ≤ c * rayMean (gramQuadratic D d a) i := by
  have hn : 1 < n := by exact_mod_cast (show 1 < (n : ℝ) by linarith [g.dim])
  obtain ⟨hi,he⟩ := homogeneous_gaussian_integral g.signed g.hn g.pos hf.scale (mean_int g hf)
  have ht := conditional_ray_le hn g.symm g.diag g.da g.pos g.pd g.finite i hf.meas hf.scale hi
    (c := c) (by
      intro w hw hz hne
      have hw' : Deleted i w := ⟨fun j => by
        by_cases hj : j = i
        · simp [hj,hz]
        exact (hw j hj).le, hz, hne⟩
      have hx := band g hw'
      have hxx : exitX D d a K i w ^ 2 < n := sub_pos.mp (SignedTangent.rad_pos g.hn hx)
      have hle := h w hw'
      rw [tangentValue_eq g.dim hx,cond,rayAverage] at hle
      rw [angularKernel_whole hn hxx, ← mul_assoc]
      exact (div_le_div_iff_of_pos_right (mass_pos_ray g.dim hx)).mp hle)
  have hl := density_law g.signed (gram_continuous D d a) g.pos (by simpa using g.hn) D
  have hmass : (∫ w in positiveCone n, gauss (gramQuadratic D d a) w) =
      mass (gram D d a) K / √K ^ n := by
    simpa only [one_mul, hl.prob, mul_one] using (homogeneous_gaussian_integral g.signed g.hn g.pos
      (H := fun _ => 1) (fun _ _ _ => rfl) (by simpa only [one_mul] using hl.finite)).2
  have hp : 0 < mass (gram D d a) K / √K ^ n :=
    div_pos (mass_pos g.signed (gram_continuous D d a) g.pos (by simpa using g.hn))
      (pow_pos (sqrt_pos.mpr g.pos) _)
  rw [rayMean,(rayRatio_integral (gramQuadratic_continuous D d a) g.finite i).2,hmass,
    ← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  rw [he] at ht
  exact ht

theorem transfer_eq (i : Fin n) (hf : Good F) (c : ℝ)
    (h : ∀ w, Deleted i w → cond D K i w F = tangentValue n c (exitX D d a K i w)) :
    mean D K F = c * rayMean (gramQuadratic D d a) i := by
  refine le_antisymm (transfer g i hf c (fun w hw => (h w hw).le)) ?_
  have hh := transfer g i ((Good.const (-1)).mul hf) (-c) (by
    intro w hw
    rw [cond_mul, h w hw,tangentValue,tangentValue,neg_one_mul,neg_mul,neg_div])
  rw [mean_mul,neg_one_mul,neg_mul] at hh
  exact neg_le_neg_iff.mp hh

/-- The two cone constraints have the same quadratic perspective. Apply a
linear supporting inequality separately for each exit, avoiding division
by any possibly zero price residual. -/
theorem weighted (i : Fin n) {Y : Stat n} (hF : Good F) (hG : Good G) (hY : Good Y)
    (c α : ℝ)
    (hc : ∀ w, Deleted i w →
      let price := tangentValue n c (exitX D d a K i w)
      let p := price - cond D K i w G
      0 ≤ p ∧ cond D K i w Y ^ 2 ≤ α * (1 + 2*p) * (price - cond D K i w F)) :
    let price := c * rayMean (gramQuadratic D d a) i
    mean D K Y ^ 2 ≤ α * (1 + 2 * (price - mean D K G)) * (price - mean D K F) := by
  intro price
  let u := mean D K Y
  let v := 1 + 2 * (price - mean D K G)
  have hp : mean D K G ≤ price :=
    transfer g i hG c (fun w hw => sub_nonneg.mp (hc w hw).1)
  have hv : 0 < v := by unfold v; linarith only [hp]
  let A := 2*u*v
  let L := v^2*α
  let M := 2*u^2
  have h₁ := (Good.const A).mul hY
  have h₂ := (Good.const L).mul hF
  have h₃ := (Good.const M).mul hG
  have h₄ := Good.const (n := n) (-u^2)
  have hh := transfer g i (((h₁.add h₂).add h₃).add h₄) ((L+M)*c) (by
    intro w hw
    rw [cond_add g hw ((h₁.add h₂).add h₃) h₄, cond_add g hw (h₁.add h₂) h₃,
      cond_add g hw h₁ h₂, cond_const g hw, cond_mul, cond_mul, cond_mul]
    let q := tangentValue n c (exitX D d a K i w)
    let z := 1 + 2 * (q - cond D K i w G)
    have he : tangentValue n ((L+M)*c) (exitX D d a K i w) = (L+M)*q := by
      unfold q tangentValue
      ring
    rw [he]
    have hz : 0 < z := by
      have hq : 0 ≤ q - cond D K i w G := (hc w hw).1
      unfold z
      linarith only [hq]
    have hy : cond D K i w Y ^ 2 ≤ α*z*(q-cond D K i w F) := (hc w hw).2
    have hle : 2*u*v * cond D K i w Y ≤ u^2*z + v^2*α*(q-cond D K i w F) := by
      apply le_of_mul_le_mul_left _ hz
      linarith only [sq_nonneg (u*z-v*cond D K i w Y),
        mul_le_mul_of_nonneg_left hy (sq_nonneg v)]
    unfold A L M
    unfold z at hle
    linarith only [hle])
  rw [mean_add g ((h₁.add h₂).add h₃) h₄, mean_add g (h₁.add h₂) h₃, mean_add g h₁ h₂,
    mean_const g,mean_mul,mean_mul,mean_mul,mul_assoc (L+M)] at hh
  change A*u + L*mean D K F + M*mean D K G + -u^2 ≤ (L+M)*price at hh
  change u^2 ≤ α*v*(price - mean D K F)
  apply le_of_mul_le_mul_left _ hv
  unfold A L M at hh
  linarith only [hh, congrArg (fun z => u^2*z)
    (show v = 1 + 2 * (price - mean D K G) from rfl)]

variable (φ : DiagonalFields n K shift)

theorem good_price (hh : Continuous H) (hc : Continuous C) (i : Fin n) :
    Good (φ.priceCorrection D d a H C i) := by
  have hd := D.continuous_of_finiteDimensional
  have h₁ := angular_good g (f := fun z =>
    ((∑ j, z j)/n - z i) * H ((∑ j, z j)/n) + D z i * C ((∑ j, z j)/n)) (by fun_prop)
  have hf := exit_good g φ.mf (M := 2*eps) (fun z hz => by
    rw [abs_of_nonneg (φ.bf z hz).1]; exact (φ.bf z hz).2) i
  have hg := exit_good g φ.mg φ.bg i
  have h₂ := angular_good g (f := fun z => D z i) (by fun_prop)
  exact ((h₁.add hf).add (hg.mul h₂)).add (Good.const _)

theorem good_j (hc : Continuous C) (hb : Continuous b) (i : Fin n) :
    Good (φ.jResidual D d a C b i) := by
  have hd := D.continuous_of_finiteDimensional
  have h₁ := angular_good g (f := fun z => z i * C ((∑ j, z j)/n) - b ((∑ j, z j)/n) +
    theta * (D z i * C ((∑ j, z j)/n))) (by fun_prop)
  have hj := exit_good g (φ.mj.fun_add measurable_const) φ.bj i
  exact h₁.sub hj

theorem ray_price (hw : Deleted i w) (c : ℝ) (H C : ℝ → ℝ) :
    tangentValue n c (exitX D d a K i w) - cond D K i w (φ.priceCorrection D d a H C i) =
      φ.rayP c H C (exitT D d a K i w) (exitX D d a K i w) := by
  unfold DiagonalFields.rayP cond rayAverage
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)] with y hy
  obtain ⟨hT,hY,_,hS,hV⟩ := ray_coords g hw hy
  dsimp only [DiagonalFields.priceCorrection,exitField]
  rw [hT,hY,hS,hV]

theorem ray_j (hw : Deleted i w) (C b : ℝ → ℝ) :
    cond D K i w (φ.jResidual D d a C b i) =
      φ.rayJ C b (exitT D d a K i w) (exitX D d a K i w) := by
  unfold DiagonalFields.rayJ cond rayAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)] with y hy
  obtain ⟨hT,hY,_,hS,hV⟩ := ray_coords g hw hy
  dsimp only [DiagonalFields.jResidual,exitField]
  rw [hT,hY,hS,hV]

theorem ray_abs (hw : Deleted i w) :
    let x := exitX D d a K i w
    let T := exitT D d a K i w
    cond D K i w (fun z => |D (angularW D d a K z) i|)^2 =
      (rayV n K T x * (angularN n x / angularM n x))^2 := by
  intro x T
  have he : cond D K i w (fun z => |D (angularW D d a K z) i|) =
      |rayV n K T x| * (angularN n x / angularM n x) := by
    rw [cond,rayAverage,← mul_div_assoc,angularN,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)] with y hy
    have hV := (ray_coords g hw hy).2.2.2.2
    have hz : 0 ≤ angularZ n x y := inv_nonneg.mpr (sqrt_nonneg _)
    unfold x T at *
    rw [hV,abs_mul,abs_of_nonneg hz,mul_assoc]
  rw [he,mul_pow,sq_abs,mul_pow]

def adjustment (D : Operator (Fin n)) (K c t : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  let W := angularW D (regularD n K) (regularA n K) K w
  (-(tangentBeta n K c t)*K) * W i +
    tangentBeta n K c t * gram D (regularD n K) (regularA n K) W i + tangentValue n c t

theorem adjustment_good (c t : ℝ) (i : Fin n) : Good (adjustment D K c t i) := by
  have hg := gram_continuous D d a
  exact angular_good g (f := fun z => (-(tangentBeta n K c t)*K) * z i +
    tangentBeta n K c t * gram D d a z i + tangentValue n c t) (by fun_prop)

theorem adjustment_mean (i : Fin n) (c t : ℝ) (Q : Stat n) :
    c * rayMean Q i - mean D K (adjustment D K c t i) =
      tangentExcess (gram D d a) K (tangentBeta n K c t) (angularMean D d a K)
        (fun j => c * rayMean Q j - tangentValue n c t) i := by
  let W := angularW D d a K
  let m := angularMean D d a K
  let ρ := density (gram D d a) K
  let β := tangentBeta n K c t
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => (-β*K)*z i + β * gram D d a z i
      map_add' := by
        intro u v
        simp only [gram, map_add, Pi.add_apply, sum_add_distrib]
        ring
      map_smul' := by
        intro r z
        simp only [gram,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← Finset.mul_sum]
        ring }
  let A := LinearMap.toContinuousLinearMap L
  let V := fun z => ρ z • W z
  have hv : Integrable V (orthant (Fin n)) := by
    apply integrable_pi_iff.mpr
    intro j
    apply (angular_stat_integrable g.signed g.hn g.pos (continuous_apply j)).congr
    exact Filter.Eventually.of_forall fun z => mul_comm (W z j) (ρ z)
  have hm : (∫ z, V z ∂orthant (Fin n)) = m := by
    funext j
    rw [eval_integral (f := V) hv.eval]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm (ρ z) (W z j))
  have he : mean D K (fun z => A (W z)) = A m := by
    rw [mean, ← hm, ← A.integral_comp_comm hv]
    apply integral_congr_ae
    filter_upwards with z
    rw [show V z = ρ z • W z from rfl,map_smul,smul_eq_mul,mul_comm]
  have ha : Good (fun z => A (W z)) := angular_good g A.continuous
  change c * rayMean Q i - mean D K (fun z => A (W z) + tangentValue n c t) = _
  rw [mean_add g ha (Good.const _),he,mean_const g]
  change c * rayMean Q i - ((-β*K)*m i + β*gram D d a m i + tangentValue n c t) =
    c * rayMean Q i - tangentValue n c t + β*(K*m i - gram D d a m i)
  ring

theorem adjustment_cond (hw : Deleted i w) (c t : ℝ) :
    let x := exitX D d a K i w
    tangentValue n c x - cond D K i w (adjustment D K c t i) = rayExcess n K c t x := by
  intro x
  let β := tangentBeta n K c t
  let p := tangentValue n c t
  let A := fun y => (-β*K) * rayY n K x y + β * (√K * (x+y) * angularZ n x y) + p
  have he : cond D K i w (adjustment D K c t i) = rayAverage n x A := by
    unfold cond rayAverage
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)] with y hy
    obtain ⟨_,hY,hG,_,_⟩ := ray_coords g hw hy
    dsimp only [adjustment]
    rw [hY,hG]
  have hx := band g hw
  have hM : 0 < angularM n x := mass_pos_ray g.dim hx
  have hW : 0 < angularTailWeight n x :=
    mul_pos (div_pos (SignedTangent.rad_pos g.hn hx) g.hn) (SignedTangent.f_pos g.hn hx)
  have h : rayAverage n x A =
      (-β*K) * (√K * SignedTangent.L n x) + β * (√K * SignedTangent.H n x) + p := by
    rw [rayAverage,div_eq_iff hM.ne',mul_comm _ (angularM n x)]
    apply mul_left_cancel₀ hW.ne'
    rw [← mul_assoc, angular_tail_mass g.dim hx]
    exact angular_tail_affine g.dim hx K (-β*K) β p
  rw [he,h]
  unfold p β rayExcess
  ring

omit g in
theorem rayExcess_nonneg (hn : 3 < (n : ℝ)) (hk : 0 < K)
    (ht : t ∈ SignedTangent.band n) (hroot : SignedTangent.H n t = K * SignedTangent.L n t)
    (hc : 0 < c) (hx : x ∈ SignedTangent.band n) : 0 ≤ rayExcess n K c t x := by
  have hp : 0 < (n : ℝ) := by linarith
  have hm : 2 < (n : ℝ)-1 := by linarith
  have h₀ : (0 : ℝ) ∈ SignedTangent.band n := by
    rw [SignedTangent.band,Set.mem_Ioo]; constructor <;> simp [hp]
  have hv : 0 < tangentValue n c t :=
    div_pos (mul_pos hc (mul_pos two_pos (SignedTangent.q_pos hp hm h₀))) (SignedTangent.q_pos hp hm ht)
  have hβ : 0 < tangentBeta n K c t :=
    div_pos (mul_pos (mul_pos hv (SignedTangent.C_pos hn ht)) (SignedTangent.L_pos hn ht))
      (sqrt_pos.mpr hk)
  obtain ⟨h₁,h₂⟩ := spherical_scalar_tangents hn hk ht hroot hc hx
  unfold rayExcess
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_pos hβ hk).le]

theorem cones (ht : t ∈ SignedTangent.band n) (hroot : SignedTangent.H n t = K * SignedTangent.L n t)
    (hh : Continuous H) (hc : Continuous C) (hb : Continuous b) (hc₀ : 0 < c)
    (tests : φ.ConeTests R c t H C b) (i : Fin n) :
    let price := c * rayMean (gramQuadratic D d a) i
    let P := price - mean D K (φ.priceCorrection D d a H C i)
    let p := price - mean D K (adjustment D K c t i)
    0 ≤ P ∧ angularAbsMean D d a K D i ^ 2 ≤ R.row.av * (1+2*p)*P ∧
      mean D K (φ.jResidual D d a C b i)^2 ≤ R.row.aj * (1+2*p)*P := by
  intro price P p
  let U := φ.priceCorrection D d a H C i
  let G := adjustment D K c t i
  let V := fun z => |D (angularW D d a K z) i|
  let J := φ.jResidual D d a C b i
  have hs (w) (hw : Deleted i w) :
      let q := tangentValue n c (exitX D d a K i w)
      let p := q - cond D K i w G
      let P := q - cond D K i w U
      0 ≤ p ∧ 0 ≤ P ∧ cond D K i w V ^ 2 ≤ R.row.av * (1 + 2*p)*P ∧
        cond D K i w J ^ 2 ≤ R.row.aj * (1+2*p)*P := by
    have hT := exitT_bounds g.signed g.pos hw.nonneg i
    have hX := band g hw
    have hproj := exit_projection g.signed g.symm g.diag g.da g.pos hw.nonneg i
    have htest := tests _ hT _ (sub_pos.mp (SignedTangent.rad_pos g.hn hX)) hproj.2.1
      (hproj.2.1.trans hproj.2.2)
    dsimp only [U,G,V,J]
    rw [ray_price g φ hw,ray_j g φ hw,ray_abs g hw,adjustment_cond g hw]
    exact ⟨rayExcess_nonneg g.dim g.pos ht hroot hc₀ hX,htest⟩
  have hU := good_price g φ hh hc i
  have hG := adjustment_good g c t i
  have hd := D.continuous_of_finiteDimensional
  have hV : Good V := angular_good g (f := fun z => |D z i|) (by fun_prop)
  exact ⟨sub_nonneg.mpr (transfer g i hU c (fun w hw => sub_nonneg.mp (hs w hw).2.1)),
    weighted g i hU hG hV c _ (fun w hw => ⟨(hs w hw).1,(hs w hw).2.2.1⟩),
    weighted g i hU hG (good_j g φ hc hb i) c _ (fun w hw => ⟨(hs w hw).1,(hs w hw).2.2.2⟩)⟩

end ConeTransfer

namespace DiagonalFields
open ConeTransfer
variable (φ : DiagonalFields n K shift)

/-- Scalar tests suffice for the genuine chamber expectation, with precisely
the excess, residuals and displacement used by the partition theorem. -/
theorem cone_means (hr : R.Covers n K) (hs : SignedCondition B r) (he : K = n * Real.cos r ^ 2)
    (hu : ∀ i, ‖B i‖ = 1) (ht : t ∈ SignedTangent.band n)
    (hroot : SignedTangent.H n t = K * SignedTangent.L n t)
    (hH : Continuous H) (hC : Continuous C) (hb : Continuous b) (hc : 0 < c)
    (tests : φ.ConeTests R c t H C b) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let p := tangentExcess (gram D d a) K (tangentBeta n K c t) (angularMean D d a K)
      (fun i => c * rayMean (basisForm B) i - tangentValue n c t)
    ConeMeans R p (φ.P B c H C) (angularAbsMean D d a K D) (φ.J B C b) := by
  intro d a D p
  obtain ⟨hn,hk,_⟩ := hr.bounds
  have hda : d+a = 1 := by
    have h : 0 < (n : ℝ)-1 := by linarith
    unfold d a regularD regularA
    field_simp
    ring
  have hQ : gramQuadratic D d a = basisForm B := by
    funext w
    simp only [D,gramQuadratic,chamber_gram,basisForm,← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  have g : Geometry D K :=
    ⟨by linarith,by linarith,chamber_signed hs he d a,chamber_symmetric B d a,
      chamber_zero_diagonal hu hda,chamber_quadratic_pos B d a,by
        change Integrable (SphericalCovering.density (gramQuadratic D d a))
        rw [hQ]
        exact basis_integrable B⟩
  have h (i : Fin n) : 0 ≤ φ.P B c H C i ∧
      angularAbsMean D d a K D i ^ 2 ≤ R.row.av * (1+2*p i) * φ.P B c H C i ∧
      φ.J B C b i ^ 2 ≤ R.row.aj * (1+2*p i) * φ.P B c H C i := by
    have h := cones g φ ht hroot hH hC hb hc tests i
    dsimp only at h
    unfold d a at hQ
    rw [hQ,adjustment_mean g] at h
    exact h
  exact ⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

private theorem regular_geometry (hr : R.Covers n K) :
    Geometry (0 : Operator (Fin n)) K ∧
      gramQuadratic (0 : Operator (Fin n)) (regularD n K) (regularA n K) = regularForm n K := by
  obtain ⟨hn,hk,hkn,hd,_,_,he⟩ := hr.bounds
  have h : 0 < (n : ℝ)-1 := by linarith
  let d := regularD n K
  let a := regularA n K
  have hd' : 0 < d := by unfold d; linarith
  have ha : 0 < a := div_pos (by linarith) h
  have hda : d+a = 1 := by
    unfold d a regularD regularA
    field_simp
    ring
  have hQ : gramQuadratic 0 d a = regularForm n K := by
    funext w
    rw [regular_quadratic,show d = 1-a by linarith]
    rfl
  have hp : ∀ w ≠ 0, 0 < gramQuadratic 0 d a (w : Fin n → ℝ) := by
    intro w hw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    have hsum : 0 < ∑ i, w i ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    rw [regular_quadratic]
    positivity
  have hi : Integrable (SphericalCovering.density (gramQuadratic (0 : Operator (Fin n)) d a)) := by
    rw [hQ]
    exact regular_integrable (by exact_mod_cast (show 1 < (n : ℝ) by linarith))
      (by linarith) (by linarith)
  exact ⟨⟨by linarith,by linarith,regular_signed hd'.le (by rwa [Fintype.card_fin]),
    by intro u v; simp,by intro i; simp,hp,hi⟩,hQ⟩

/-- Pointwise diagonal identity `F(T) = R₁(T,r)` in the scalar variables. -/
def DiagonalTest (c : ℝ) (H C : ℝ → ℝ) : Prop :=
  ∀ T ∈ Set.Icc (0 : ℝ) 1, φ.rayP c H C T ((n * regularA n K / √K) * T) = 0

theorem regular_diagonal (hr : R.Covers n K) (hH : Continuous H) (hC : Continuous C)
    (c : ℝ) (hdiag : φ.DiagonalTest c H C) (i : Fin n) :
    let d := regularD n K
    let a := regularA n K
    mean 0 K (φ.priceCorrection 0 d a H C i) = c * rayMean (regularForm n K) i := by
  intro d a
  obtain ⟨g,hQ⟩ := regular_geometry hr
  rw [← hQ]
  refine transfer_eq g i (good_price g φ hH hC i) c ?_
  intro w hw
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [ray_price g φ hw,regular_exitX _ _ g.pos]
  exact hdiag _ (exitT_bounds g.signed g.pos hw.nonneg i)

/-- Recovery of the regular price is exact: the `H` correction cancels
pointwise in the sum, and the deformation corrections vanish identically. -/
theorem regularF_eq (hr : R.Covers n K) (hH : Continuous H) (hC : Continuous C)
    (c : ℝ) (hdiag : φ.DiagonalTest c H C) :
    φ.regularF = c * regularPrice n K / n := by
  obtain ⟨g,_⟩ := regular_geometry hr
  obtain ⟨hn,hk,hkn,_⟩ := hr.bounds
  let d := regularD n K
  let a := regularA n K
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let W := angularW (0 : Operator (Fin n)) d a K
  let S := angularS (0 : Operator (Fin n)) d a K
  let U := φ.priceCorrection 0 d a H C
  let F := exitField (0 : Operator (Fin n)) d a K φ.f
  have h := density_law g.signed (gram_continuous 0 d a) g.pos (by simpa using g.hn) 0
  have hi (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun w => U i w * τ w) (orthant (Fin n)) :=
    mean_int g (good_price g φ hH hC i)
  have hf : Integrable (fun w => (∑ i, F w i) * τ w) (orthant (Fin n)) := by
    have hb (z) (hz : z ∈ Set.Icc (0 : ℝ) 1) : |φ.f z| ≤ 2*eps := by
      rw [abs_of_nonneg (φ.bf z hz).1]
      exact (φ.bf z hz).2
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => exit_stat_integrable g.signed g.hn g.pos φ.mf hb i)
  have he (w) : (∑ i, U i w * τ w) =
      (∑ i, F w i) * τ w + (n*(1-eps)) * τ w := by
    have hu (i : Fin n) : U i w = (S w - W w i) * H (S w) + F w i + (1-eps) := by
      simp [U,priceCorrection,S,W,F]
    simp only [← Finset.sum_mul,hu,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.sum_mul,sum_sub_distrib]
    have hS : n*S w = ∑ i, W w i := mul_div_cancel₀ _ g.hn.ne'
    rw [hS]
    ring
  have hp : (n : ℝ) * φ.regularF = ∑ i, mean 0 K (U i) := by
    change (n : ℝ)*(1-eps + (∫ w, (∑ i, F w i)*τ w ∂orthant (Fin n))/n) =
      ∑ i, ∫ w, U i w * τ w ∂orthant (Fin n)
    rw [mul_add,mul_div_cancel₀ _ g.hn.ne',← integral_finsetSum _ hi]
    simp only [he]
    have hτ : Integrable τ (orthant (Fin n)) := h.finite
    have hval : (∫ w, τ w ∂orthant (Fin n)) = 1 := h.prob
    rw [integral_add hf (hτ.const_mul _),integral_const_mul,hval,mul_one,add_comm]
  apply mul_left_cancel₀ g.hn.ne'
  rw [hp]
  have hu (i : Fin n) : mean 0 K (U i) = c * rayMean (regularForm n K) i :=
    φ.regular_diagonal hr hH hC c hdiag i
  simp only [hu]
  simpa only [sub_zero] using regularPriceSum g.dim g.pos (by linarith) c 0

end DiagonalFields
end SphericalCovering.AngularLoss

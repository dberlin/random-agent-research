module

public import SignedAssembly
public import SignedCoupling

@[expose] public section

/-! # Centered losses on an actual chamber

The same reference center is used in every row. The row budget is first
proved on the restricted Gaussian, then divided by the chamber mass and
summed. The resulting expressions reduce definitionally to the normalized
chamber law and the loss in the exit identity. -/

noncomputable section
namespace SphericalCovering.SignedConditional
open MeasureTheory Module ProbabilityTheory Real SignedTangent SignedCutoff SignedLoss SignedScore
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {t a K A D : ℝ} {p : Band}

/-- The common center cancels identically in pair differences. -/
def Y (B : Basis (Fin n) ℝ E) (t a : ℝ) (i : Fin n) (w : E) :=
  scale n t * ((√(n:ℝ)/‖w‖)*⟪B i,w⟫ - (1-a)*((√(n:ℝ)/‖w‖)*B.equivFun w i) - t) -
    SignedCoupling.center n t a/n

lemma Y_sub (B : Basis (Fin n) ℝ E) (t a : ℝ) (i j : Fin n) (w : E) :
    Y B t a i w - Y B t a j w = scale n t * (√(n:ℝ)/‖w‖) *
      (⟪B i,w⟫-⟪B j,w⟫-(1-a)*(B.equivFun w i-B.equivFun w j)) := by
  unfold Y
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

abbrev law (B : Basis (Fin n) ℝ E) : Measure E :=
  (stdGaussian E (basisInterior B))⁻¹ • (stdGaussian E).restrict (basisInterior B)

abbrev rowMass (B : Basis (Fin n) ℝ E) (t : ℝ) (i : Fin n) :=
  ∫ w in basisInterior B, b n t (cutoff B i w) ∂stdGaussian E

variable (B : Basis (Fin n) ℝ E)

private lemma b_cont {N : ℝ} (hn : 3 < N) (t : ℝ) : ContinuousOn (b N t) (band N) := by
  have hp : 0 < N := by linarith
  have hm : 2 < N-1 := by linarith
  have he : ContinuousOn (e N t) (band N) :=
    (continuousOn_const.div (q_cont N hm).continuousOn fun _ hx => (q_pos hp hm hx).ne').sub
      continuousOn_const
  have hh : ContinuousOn (H N) (band N) := fun _ hx =>
    (H_deriv hn hx).continuousAt.continuousWithinAt
  have hl : ContinuousOn (L N) (band N) := fun _ hx =>
    (L_deriv hn hx).continuousAt.continuousWithinAt
  exact he.add (continuousOn_const.mul ((continuousOn_const.mul hl).sub (continuousOn_const.mul hh)))

lemma b_integrable (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (i : Fin n) (hi : ‖B i‖ = 1) :
    IntegrableOn (fun w => b n t (cutoff B i w)) (basisInterior B) (stdGaussian E) := by
  apply (SignedRow.row_compare B i hn hi (fun _ _ => 0) continuous_const
    (b n t) (b_cont hn t) ?_).2.1
  intro x hx
  simp only [zero_mul,intervalIntegral.integral_zero,zero_div]
  have hl := SignedTangent.loss hn ht ht0 hx
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hl)
    (by have := le_max_right (e n t x) 0; positivity)

/-- Conditional bound before normalization, for one fixed chamber row. -/
theorem row_raw (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (i : Fin n) (hi : ‖B i‖ = 1)
    (hslice : ∀ x ∈ band (n:ℝ), SignedCoupling.cost p.ν n t a x ≤ p.Z A D (b n t x)) :
    IntegrableOn (fun w => SignedScore.loss p.ν (Y B t a i w)) (basisInterior B) (stdGaussian E) ∧
    (∫ w in basisInterior B, SignedScore.loss p.ν (Y B t a i w) ∂stdGaussian E) ≤
      (1+A*p.r/p.t₂)/(p.α^2*p.γ)*rowMass B t i +
        (stdGaussian E).real (basisInterior B)*(D*p.r^2) := by
  let g := fun z v : ℝ => SignedScore.loss p.ν
    (scale n t*(z-(1-a)*v-t)-SignedCoupling.center n t a/n)
  have hg : Continuous (Function.uncurry g) := by
    have hv := p.hν
    unfold Function.uncurry g SignedScore.loss
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)
  let k := (1+A*p.r/p.t₂)/(p.α^2*p.γ)
  let h := fun x => k*b n t x+D*p.r^2
  have hh : ContinuousOn h (band n) := (continuousOn_const.mul (b_cont hn t)).add continuousOn_const
  have htest (x : ℝ) (hx : x ∈ band n) : SignedCoupling.cost p.ν n t a x ≤ h x := by
    apply (hslice x hx).trans
    unfold h k Band.Z
    exact le_of_eq (by ring)
  obtain ⟨hgi,_,he⟩ := SignedRow.row_compare B i hn hi g hg h hh htest
  refine ⟨hgi,he.trans ?_⟩
  have hb := b_integrable B hn ht ht0 i hi
  unfold h
  rw [integral_add (Integrable.const_mul hb k) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul]

/-- Integrability and the conditional estimate under the probability law
of the chamber itself. -/
theorem row (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (hB : 0 < (stdGaussian E).real (basisInterior B)) (i : Fin n) (hi : ‖B i‖ = 1)
    (hslice : ∀ x ∈ band (n:ℝ), SignedCoupling.cost p.ν n t a x ≤ p.Z A D (b n t x)) :
    Integrable (fun w => SignedScore.loss p.ν (Y B t a i w)) (law B) ∧
    (∫ w, SignedScore.loss p.ν (Y B t a i w) ∂law B) ≤
      p.Z A D (rowMass B t i / (stdGaussian E).real (basisInterior B)) := by
  obtain ⟨hi',h⟩ := row_raw B hn ht ht0 i hi hslice
  have hμ : stdGaussian E (basisInterior B) ≠ 0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hB
    exact lt_irrefl _ hB
  refine ⟨Integrable.smul_measure hi' (ENNReal.inv_ne_top.mpr hμ),?_⟩
  rw [law,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← Measure.real_def,inv_mul_le_iff₀ hB]
  apply h.trans
  unfold Band.Z
  have := p.α_pos
  have := p.hγ
  have := p.t₂_pos
  field_simp
  ring_nf
  exact le_rfl

/-- The first two fields of `RowLaw`, with the true loss divided by the
chamber mass and the number of rows. -/
theorem rows (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (hs : AngularLoss.Signed (SignedSurvival.matrix B) 1) (hu : ∀ i, ‖B i‖ = 1)
    (hslice : ∀ x ∈ band (n:ℝ), SignedCoupling.cost p.ν n t a x ≤ p.Z A D (b n t x)) :
    (∀ i, Integrable (fun w => SignedScore.loss p.ν (Y B t a i w)) (law B)) ∧
    (∑ i, ∫ w, SignedScore.loss p.ν (Y B t a i w) ∂law B) ≤
      n*p.Z A D ((∑ i, rowMass B t i) / ((stdGaussian E).real (basisInterior B)*n)) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hB := (SignedCentroid.chamber_integral hs hn').1
  have H (i) := row B hn ht ht0 hB i (hu i) hslice
  refine ⟨fun i => (H i).1,(Finset.sum_le_sum fun i _ => (H i).2).trans ?_⟩
  unfold Band.Z
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_of_eq
  have := p.α_pos
  have := p.hγ
  have := p.t₂_pos
  field_simp

variable (w : SignedCoupling.Data p n t K a)
include w

theorem rows_finite (hs : AngularLoss.Signed (SignedSurvival.matrix B) 1) (hu : ∀ i, ‖B i‖ = 1)
    (gate : SignedCoupling.Data.NegativeGate p n t K) (hr : p.r ≤ 1/200) (ht : 4.49 ≤ p.t₂)
    (hv : ∀ y ∈ band (n:ℝ), 0 ≤ y → SignedCoupling.Moment n t a 1 1.95 y) :
    (∀ i, Integrable (fun x => SignedScore.loss p.ν (Y B t a i x)) (law B)) ∧
    (∑ i, ∫ x, SignedScore.loss p.ν (Y B t a i x) ∂law B) ≤
      n*p.Z 11 2.3 ((∑ i, rowMass B t i) / ((stdGaussian E).real (basisInterior B)*n)) :=
  rows B w.dim_pos w.threshold w.t_pos.le hs hu (fun _ hx => w.finite gate hr ht hv hx)

theorem rows_large (hs : AngularLoss.Signed (SignedSurvival.matrix B) 1) (hu : ∀ i, ‖B i‖ = 1)
    (gate : SignedCoupling.Data.NegativeGate p n t K) (hr : p.r ≤ 1/400) (ht : 1.88^2 ≤ p.t₂)
    (hv : ∀ y ∈ band (n:ℝ), 0 ≤ y → SignedCoupling.Moment n t a 0 4.8 y ∧
      -0.41 ≤ SignedCoupling.avg n y (SignedCoupling.ref n t a)) :
    (∀ i, Integrable (fun x => SignedScore.loss p.ν (Y B t a i x)) (law B)) ∧
    (∑ i, ∫ x, SignedScore.loss p.ν (Y B t a i x) ∂law B) ≤
      n*p.Z 16 5.6 ((∑ i, rowMass B t i) / ((stdGaussian E).real (basisInterior B)*n)) :=
  rows B w.dim_pos w.threshold w.t_pos.le hs hu (fun _ hx => w.large gate hr ht hv hx)

end SphericalCovering.SignedConditional

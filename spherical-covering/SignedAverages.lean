module

public import SignedSmoothing
public import SignedDensity
public import SignedMeanPrice
public import SignedTilt
public import SignedNegative

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedAverages
open FrameBudget FrameProbability SignedScore Module MeasureTheory ProbabilityTheory Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {l n : ℕ} [NeZero n]

section Gaussian
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- This is the conditional loss used by the exit identity, not a free
upper bound for the individual chambers. -/
def cone (B : Fin l → Basis (Fin n) ℝ E) (t : ℝ) (c : Fin l) : ℝ :=
  (∑ i, rawRow (stdGaussian E) B
    (fun j k x => SignedTangent.b n t (SignedCutoff.cutoff (B j) k x)) c i) /
      (weights (stdGaussian E) B c * n)

end Gaussian

abbrev Scores (l n : ℕ) := Fin l × Fin n × Fin n → ℝ

def avg (f : Scores l n) (c : Fin l) : ℝ :=
  ∑ i : Fin n × Fin n, ((n:ℝ)^2)⁻¹ * f (c,i)

omit [NeZero n] in
private theorem flatten (w : Fin l → ℝ) (f : Scores l n) :
    ∑ i, pairWeight w i * f i = ∑ c, w c * avg f c := by
  rw [Fintype.sum_prod_type]
  simp only [avg, pairWeight, Fintype.card_fin, Finset.mul_sum, div_eq_mul_inv, mul_assoc]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def frameScore (F : Fin l → Chamber (Fin n) E) (B : Fin l → Basis (Fin n) ℝ E)
    (t : ℝ) : Scores l n :=
  fun i => SignedCross.ξ (F i.1) (B i.1) t i.2.1 i.2.2

def frameExcess (F : Fin l → Chamber (Fin n) E) (B : Fin l → Basis (Fin n) ℝ E)
    (t base : ℝ) : Scores l n :=
  fun i => max 0 (frameScore F B t i ^ 2 - base)


/-- Absolute third moment of an arbitrary real log-concave probability law. -/
theorem absolute_third : SignedThird.ScalarBound :=
  SignedSmoothing.scalar SignedLocalization.density

/-- Two choices of the diagonal baseline. Only the finite one charges
for the positive spectral excess in the error term. -/
structure Test (n : ℕ) (t K budget : ℝ) (p : Envelope) where
  q : Band
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 < b
  mean : budget ≤ q.μ
  small : q.M 0.15 + 1.335*q.ν*√(24*q.M 0.15) ≤ 36
  large : 4 ≤ 36*q.Z a b 0.15
  α : ℝ
  calibration : SignedCoupling.Data q n t K α
  gate : SignedNegative.Test calibration
  moments : SignedTilt.Test calibration a b
  mode : (a = 16 ∧ b = 5.6 ∧ p = q.large) ∨
    ∃ (u : ℝ) (hu : 1 ≤ u), a = 11 ∧ b = 2.3 ∧ p = q.finite u hu ∧ 3 ≤ K ∧ K ≤ u

variable {F : Fin l → Chamber (Fin n) E} {w : Fin l → ℝ} {budget t K : ℝ}
  {p : Envelope} {B : Fin l → Basis (Fin n) ℝ E}

def Test.ψ (h : Test n t K budget p) (B : Fin l → Basis (Fin n) ℝ E) : Scores l n :=
  fun i => SignedConditional.pairLoss (B i.1) t h.α h.q.ν i.2

def Test.σ (h : Test n t K budget p) (B : Fin l → Basis (Fin n) ℝ E) : Scores l n :=
  fun i => SignedConditional.deviation (B i.1) t h.α i.2

theorem Test.rows (h : Test n t K budget p) (B : Fin l → Basis (Fin n) ℝ E) (c : Fin l)
    (hs : AngularLoss.Signed (SignedSurvival.matrix (B c)) 1) (hu : ∀ i, ‖B c i‖ = 1) :
    RowLaw (SignedConditional.law (B c)) (SignedConditional.Y (B c) t h.α)
      h.q.ν (h.q.Z h.a h.b (cone B t c)) (fun i => h.ψ B (c,i)) (fun i => h.σ B (c,i)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := SignedConditional.pairLaw (B c) t h.α h.q.hν
    (SignedCentroid.chamber_integral hs hn).1 (SignedThird.third hs absolute_third t h.α)
  rcases h.moments.moments with ⟨ha,hb,hr,ht,hv⟩ | ⟨ha,hb,hr,ht,hv⟩ <;> rw [ha,hb]
  · obtain ⟨hi,hz⟩ := SignedConditional.rows_large (B c) h.calibration hs hu h.gate.gate hr ht hv
    exact ⟨hp,hi,hz⟩
  · obtain ⟨hi,hz⟩ := SignedConditional.rows_finite (B c) h.calibration hs hu h.gate.gate hr ht hv
    exact ⟨hp,hi,hz⟩

omit [NeZero n] [BorelSpace E] in
lemma site_avg (B : Fin l → Basis (Fin n) ℝ E) (t : ℝ) (c : Fin l) :
    (∑ i, SignedMeanPrice.z (B c) t i)/n ≤ cone B t c := by
  unfold SignedMeanPrice.z
  rw [← Finset.sum_div,div_div]
  exact le_rfl

private theorem Test.excess (h : Test n t K budget p)
    (hs : ∀ c, AngularLoss.Signed (SignedSurvival.matrix (B c)) 1)
    (hu : ∀ c i, ‖B c i‖ = 1)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hz : ∀ i, 0 ≤ cone B t i)
    (hμ : ∑ i, w i * cone B t i ≤ h.q.μ) (hx : signed F w ≤ h.q.x)
    (hv : ∀ c, (F c).v = ⇑(B c)) (hd : ∀ c, (F c).d = 1-h.α) :
    (∑ i, w i * avg (frameExcess F B t p.base) i) ≤ p.E (nuclear F w) := by
  rcases h.mode with ⟨_,_,hp⟩ | ⟨u,hU,_,_,hp,hk,hku⟩ <;> rw [hp]
  · refine h.q.avg_large_error w (cone B t) (avg (frameExcess F B t (h.q.M 0))) hw hw₁ hz hμ ?_
    intro c
    have h₀ := SignedTrace.large (C := F c) (hs c) (hv c) h.calibration (hd c)
      (SignedMeanPrice.z_nonneg h.calibration (hu c)) (site_avg B t c)
      (SignedMeanPrice.mi h.calibration (hs c) (hu c))
    simpa only [avg,frameExcess,frameScore,SignedTrace.avg] using h₀
  · refine h.q.avg_finite_error w (cone B t) (fun c => (F c).x) (fun c => (F c).t)
      (avg (frameExcess F B t (h.q.M 0 + h.q.factor/h.q.t₂))) hU hw hw₁ hz
      (fun c => (F c).x_nonneg) hμ hx rfl ?_
    intro c
    have h₀ := SignedTrace.finite (C := F c) (hs c) (hv c) h.calibration (hd c)
      (SignedMeanPrice.z_nonneg h.calibration (hu c)) (site_avg B t c)
      (SignedMeanPrice.mi h.calibration (hs c) (hu c)) hk hku
    simpa only [avg,frameExcess,frameScore,SignedTrace.avg] using h₀

theorem Test.bounds (h : Test n t K budget p)
    (hs : ∀ c, AngularLoss.Signed (SignedSurvival.matrix (B c)) 1)
    (hu : ∀ c i, ‖B c i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hz : ∀ i, 0 ≤ cone B t i) (hm : ∑ i, w i * cone B t i ≤ budget) (hx : signed F w ≤ p.x)
    (hv : ∀ c, (F c).v = ⇑(B c)) (hd : ∀ c, (F c).d = 1-h.α)
    (hcross : ∀ i, pair F i ≤ h.σ B i * frameScore F B t i) :
    let ξ := frameScore F B t
    let e := frameExcess F B t p.base
    let ψ := h.ψ B
    let σ := h.σ B
    (∀ i, 0 ≤ ψ i) ∧ (∀ i, σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i)) ∧
    (∑ i, w i * (F i).t ^ 2 ≤ 36*p.Z) ∧
    (∑ i, pairWeight w i * ψ i ≤ 2*p.Z) ∧
    (∑ i, pairWeight w i * ξ i ^ 2 ≤ p.M) ∧
    (∑ i, pairWeight w i * e i ≤ p.E (nuclear F w)) := by
  intro ξ e ψ σ
  let z := cone B t
  have hξ (i) : 0 ≤ ξ i := SignedCross.ξ_nonneg _ _ _ _ _
  have hsecond (c) : avg (fun i => ξ i ^ 2) c ≤ h.q.M (z c) := by
    have h₀ := SignedTrace.second (C := F c) (hs c) (hv c) h.calibration (hd c)
      (SignedMeanPrice.z_nonneg h.calibration (hu c)) (site_avg B t c)
      (SignedMeanPrice.mi h.calibration (hs c) (hu c))
    simpa only [avg,ξ,z,frameScore,SignedTrace.avg] using h₀
  have hμ := hm.trans h.mean
  have hν : p.ν = h.q.ν := by
    rcases h.mode with ⟨_,_,hp⟩ | ⟨_,_,_,_,hp,_⟩ <;> exact congrArg Envelope.ν hp
  have hp (c) : avg ψ c ≤ 2*h.q.Z h.a h.b (z c) ∧
      (∀ i, 0 ≤ ψ (c,i)) ∧ (∀ i, σ (c,i)^2 ≤ ψ (c,i)*(2+2.67*p.ν*σ (c,i))) := by
    rw [hν]
    exact (h.rows B c (hs c) (hu c)).bounds h.q.hν (NeZero.pos n)
  have hψ (i) : 0 ≤ ψ i := (hp i.1).2.1 i.2
  have hσ (i) : σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i) := (hp i.1).2.2 i.2
  refine ⟨hψ,hσ,?_⟩
  have id : p.x = h.q.x ∧ p.Z = h.q.Z h.a h.b h.q.μ ∧ p.M = h.q.M h.q.μ := by
    rcases h.mode with ⟨ha,hb,hp⟩ | ⟨u,hu,ha,hb,hp,_⟩ <;> rw [ha,hb] <;>
      exact ⟨congrArg Envelope.x hp, congrArg Envelope.Z hp, congrArg Envelope.M hp⟩
  rw [hν] at hσ
  rw [id.1] at hx
  have hZ := h.q.avg_Z w z (b := h.b) h.ha hw₁ hμ
  have bound (f : Fin l → ℝ) (k : ℝ) (hk : 0 ≤ k) (hf : ∀ i, f i ≤ k*h.q.Z h.a h.b (z i)) :
      ∑ i, w i * f i ≤ k*p.Z := by
    rw [id.2.1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ hk)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hf i) (hw i)).trans_eq
      (mul_left_comm _ _ _)
  refine ⟨bound _ 36 (by norm_num) ?_, ?_, ?_, ?_⟩
  · intro c
    apply chamber_test (F c) h.q (fun i => ξ (c,i)) (fun i => ψ (c,i)) (fun i => σ (c,i))
      h.ha h.hb (hz c) (fun i => hξ (c,i)) (fun i => hψ (c,i)) (fun i => hcross (c,i))
      (fun i => hσ (c,i)) _ _ h.small h.large
    · simpa only [avg, Fintype.card_fin] using (hp c).1
    · simpa only [avg, Fintype.card_fin] using hsecond c
  · rw [flatten]
    exact bound _ 2 (by norm_num) (fun i => (hp i).1)
  · rw [flatten w (fun i => ξ i ^ 2),id.2.2]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsecond i) (hw i)).trans
      (h.q.avg_M w z hw hw₁ hz hμ)
  · rw [flatten]
    exact h.excess hs hu hw hw₁ hz hμ hx hv hd

end SphericalCovering.SignedAverages

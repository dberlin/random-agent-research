module

public import AngularAverage
public import AngularExit

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)}

private theorem tilt_identity (hm : 0 < mass (gram D d a) K)
    (hm₀ : 0 < mass (gram (0 : Operator (Fin n)) d a) K) (x : Fin n → ℝ) :
    Real.log (density (gram D d a) K x / density (gram 0 d a) K x) =
      (Real.log (mass (gram (0 : Operator (Fin n)) d a) K) - Real.log (mass (gram D d a) K)) -
      deformationForm D x / (2*K) := by
  change Real.log ((Real.exp (-gramQuadratic D d a x / (2*K)) / _) /
    (Real.exp (-gramQuadratic 0 d a x / (2*K)) / _)) = _
  rw [Real.log_div (div_pos (Real.exp_pos _) hm).ne' (div_pos (Real.exp_pos _) hm₀).ne',
    Real.log_div (Real.exp_pos _).ne' hm.ne', Real.log_div (Real.exp_pos _).ne' hm₀.ne',
    Real.log_exp, Real.log_exp, gramQuadratic_split, regular_quadratic]
  ring

private theorem bounded_weight {ρ : (Fin n → ℝ) → ℝ} {E C : ℝ} (h : Law ρ D E)
    {L : (Fin n → ℝ) → ℝ} (hm : Measurable L) (hb : ∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ C) :
    Integrable (fun x => L x * ρ x) (orthant (Fin n)) ∧
    0 ≤ (∫ x, L x * ρ x ∂orthant (Fin n)) ∧ (∫ x, L x * ρ x ∂orthant (Fin n)) ≤ C := by
  have hw : ∀ᵐ x ∂orthant (Fin n), 0 ≤ L x * ρ x ∧ L x * ρ x ≤ C * ρ x := by
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    exact ⟨mul_nonneg (hb x hx).1 (h.pos x).le, mul_le_mul_of_nonneg_right (hb x hx).2 (h.pos x).le⟩
  have hi : Integrable (fun x => L x * ρ x) (orthant (Fin n)) := by
    refine (h.finite.const_mul C).mono' (hm.mul h.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [hw] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨hi, integral_nonneg_of_ae (hw.mono fun _ hx => hx.1), ?_⟩
  have hle : (∫ x, L x * ρ x ∂orthant (Fin n)) ≤ ∫ x, C * ρ x ∂orthant (Fin n) :=
    integral_mono_ae hi (h.finite.const_mul C) (hw.mono fun _ hx => hx.2)
  rwa [integral_const_mul, h.prob, mul_one] at hle

/-- The constant part of the log likelihood can be estimated before
multiplying by the reference observable. Its quadratic part then uses only
permutation averaging, not a spectral-gap or Poincaré assumption. -/
theorem weighted_log_lower (hM : Signed (gram D d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hk : d + n*a = K) (hdiag : ZeroDiagonal D)
    {L : (Fin n → ℝ) → ℝ} (hm : Measurable L)
    (hL : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → L (fun j => x (σ j)) = L x)
    (hb : ∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ 2*n*eps) :
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let E := energy (gram D d a) K D
    (∫ x, τ x * Real.log (τ x / ρ x) ∂orthant (Fin n)) ≤ E →
    Integrable (fun x => L x * (τ x * Real.log (ρ x / τ x))) (orthant (Fin n)) ∧
    -(2*n*eps*E) - n*eps*(∑ i, D 1 i)/d ≤
      ∫ x, L x * (τ x * Real.log (ρ x / τ x)) ∂orthant (Fin n) := by
  intro ρ τ E hrev
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have he : d + (Fintype.card (Fin n) : ℝ)*a = K := by rwa [Fintype.card_fin]
  have hU : 0 ≤ ∑ i, D 1 i := by
    simpa using signed_shift hM hd.le he hn' 1 1
  have hr := regular_signed hd.le he
  have h₀ := density_law hr (gram_continuous 0 d a) hK hn' D
  have hepos : 0 ≤ E := (density_law hM (gram_continuous D d a) hK hn' D).nonneg
  let c := Real.log (mass (gram (0 : Operator (Fin n)) d a) K) - Real.log (mass (gram D d a) K)
  let H := fun x => deformationForm D x / (2*K)
  have hi₁ := regular_weighted_quadratic hr hn hK hd ha hdiag hU
    (L := fun _ => 1) (C := 1) measurable_const (fun _ _ _ => rfl) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  have hi : Integrable (fun x => H x * τ x) (orthant (Fin n)) := by
    simpa only [one_mul, H, τ, deformationForm] using hi₁.1
  obtain ⟨hpos, hcost⟩ := regular_tilt_bounds hr hn hK hd ha hdiag hU hm hL hb
  have heq (x) : Real.log (ρ x / τ x) = c - H x :=
    tilt_identity (mass_pos hM (gram_continuous D d a) hK hn')
      (mass_pos hr (gram_continuous 0 d a) hK hn') x
  have er (x) : τ x * Real.log (τ x / ρ x) = H x * τ x - c * τ x := by
    rw [← inv_div, Real.log_inv, heq]; ring
  simp only [er] at hrev
  have ht : Integrable τ (orthant (Fin n)) := h₀.finite
  have hp : (∫ x, τ x ∂orthant (Fin n)) = 1 := h₀.prob
  rw [integral_sub hi (ht.const_mul c), integral_const_mul, hp, mul_one] at hrev
  change 0 ≤ ∫ x, H x * τ x ∂orthant (Fin n) at hpos
  have hc : -E ≤ c := by linarith only [hrev, hpos]
  have hv : Integrable (fun x => L x * H x * τ x) (orthant (Fin n)) :=
    (regular_weighted_quadratic hr hn hK hd ha hdiag hU hm hL hb).1
  obtain ⟨hiL, hnL, huL⟩ := bounded_weight h₀ hm hb
  have es (x) : L x * (τ x * Real.log (ρ x / τ x)) = c * (L x * τ x) - L x * H x * τ x := by
    rw [heq]; ring
  simp only [es]
  refine ⟨(hiL.const_mul c).sub hv, ?_⟩
  change (∫ x, L x * H x * τ x ∂orthant (Fin n)) ≤ n*eps*(∑ i, D 1 i)/d at hcost
  have hil : Integrable (fun x => L x * τ x) (orthant (Fin n)) := hiL
  rw [integral_sub (hil.const_mul c) hv, integral_const_mul]
  change 0 ≤ ∫ x, L x * τ x ∂orthant (Fin n) at hnL
  change (∫ x, L x * τ x ∂orthant (Fin n)) ≤ 2*n*eps at huL
  linarith only [hcost, mul_le_mul_of_nonneg_right hc hnL, mul_le_mul_of_nonneg_left huL hepos]

/-- Integrated transfer for nonnegative bounded fields, with only a
regular-law L² argument error. The reference field must be invariant. -/
theorem field_transfer (hM : Signed (gram D d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hk : d + n*a = K) (hdiag : ZeroDiagonal D)
    {L V : (Fin n → ℝ) → ℝ} (hm : Measurable L) (hv : Measurable V)
    (hV : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → V (fun j => x (σ j)) = V x)
    (hl : ∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ 2*n*eps)
    (hb : ∀ x, 0 ≤ x → 0 ≤ V x ∧ V x ≤ 2*n*eps) :
    let ρ := density (gram D d a) K
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let E := energy (gram D d a) K D
    (∫ x, τ x * Real.log (τ x / ρ x) ∂orthant (Fin n)) ≤ E →
    2*K*d * hellingerSq ρ τ ≤ E →
    (∫ x, (L x - V x)^2 * τ x ∂orthant (Fin n)) ≤ 4*n*eps^2*E →
    (∫ x, L x * τ x ∂orthant (Fin n)) - (2*n + 4*Real.sqrt n/Real.sqrt (K*d))*eps*E -
      n*eps*(∑ i, D 1 i)/d ≤ ∫ x, L x * ρ x ∂orthant (Fin n) := by
  intro ρ τ E hrev hh herr
  have hn' : 0 < (Fintype.card (Fin n) : ℝ) := by rw [Fintype.card_fin]; linarith
  have he : d + (Fintype.card (Fin n) : ℝ)*a = K := by rwa [Fintype.card_fin]
  have h := density_law hM (gram_continuous D d a) hK hn' D
  have h₀ := density_law (regular_signed hd.le he) (gram_continuous 0 d a) hK hn' D
  obtain ⟨hi, hw⟩ := weighted_log_lower hM hn hK hd ha hk hdiag hv hV hb hrev
  have hsq := bounded_weight h₀ (L := fun x => (L x - V x)^2) (C := (2*n*eps)^2)
    ((hm.sub hv).pow_const 2) (by
      intro x hx
      refine ⟨sq_nonneg _, ?_⟩
      obtain ⟨h₁, h₂⟩ := hl x hx
      obtain ⟨h₃, h₄⟩ := hb x hx
      exact sq_le_sq' (by linarith) (by linarith))
  have hp := angular_transfer h h₀ (n := n) (by linarith) (mul_pos hK hd)
    (U := L) (V := V)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using (hl x hx).1)
    (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using (hb x hx).1)
    (bounded_weight h hm hl).1 (bounded_weight h₀ hm hl).1 hi hsq.1 herr hh
  unfold τ ρ E
  linarith only [hp, hw]

end SphericalCovering.AngularLoss

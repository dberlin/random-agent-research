module

public import PowerAlignCoordinate
public import PowerTensorMarginals
public import PowerDualTaylor

/-! The dual proof of one coordinate deletion. The lifted competitor need only
cover the positive remaining masses, not all the original coefficients. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {a : ℝ} {ρ : I → ℝ} {b : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w v : ∀ i, X i → ℝ}

theorem Optimum.dual_fibre_loss (opt : Optimum (PowerDual.s a) ρ T b w)
    (ha : 1 ≤ a) (hr : ∀ k, 1 ≤ ρ k) (hv : 0 ≤ v) (i : I) (x : X i)
    (survive : ∀ r e, coeff b (T r) e ≠ 0 → e i ≠ x → 1 ≤ ∑ k, v k (e k)) :
    pathEnergy (PowerDual.s a) ρ w - pathEnergy (PowerDual.s a) ρ v ≤
      (a + 1) / 2 * (Fintype.card I : ℝ) ^ (1 / a) * (ρ i * (w i x)^(PowerDual.s a - 1))^2 := by
  have hp (k : I) := zero_lt_one.trans_le (hr k)
  obtain ⟨μ, h⟩ := opt.marginals ha hp
  let ν : FamilySupported b T → ℝ := fun e => if e.val i = x then μ e else 0
  have nn : 0 ≤ ν := by
    intro e
    change 0 ≤ if e.val i = x then μ e else 0
    split
    exacts [h.optimal.nonneg e, le_rfl]
  have le : ν ≤ μ := by
    intro e
    unfold ν
    split
    exacts [le_rfl, h.optimal.nonneg e]
  have mass : ∑ e, ν e = ρ i * (w i x)^(PowerDual.s a - 1) := by
    rw [← h.fibre i x, sum_filter]
  have hc := dualMultiplier_pos (J := X) a hp
  have h1 (j : Σ k, X k) : dualMultiplier a ρ j ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr (hp j.1).le) (inv_le_one_of_one_le₀ (hr j.1))
      (zero_le_one.trans ha)
  have loss := h.optimal.deletion_bound ha hc h1 nn le (fun e => (card_edge e.val).le)
  have lower := PowerDual.weak_duality_on (edge := fun e : FamilySupported b T => edge e.val)
    ha hc (sub_nonneg.mpr le) (w := fun j => v j.1 j.2) (fun j => hv j.1 j.2) (by
      intro e pos
      obtain ⟨r, he⟩ := e.property
      rw [sum_edge]
      apply survive r e.val he
      intro hx
      simp [ν, hx] at pos)
  rw [h.cost_eq_mass, pathEnergy_eq_dual_cost ha hp v, ← mass]
  exact (sub_le_sub_left lower _).trans loss

/-- The same original coordinate works before the competitor and its basis are chosen. -/
theorem Optimum.dual_coordinate_deletion (opt : Optimum (PowerDual.s a) ρ T b w)
    (ha : 1 ≤ a) (hr : ∀ k, 1 ≤ ρ k) (i : I) [Nonempty (X i)] :
    let M := pathEnergy (PowerDual.s a) ρ w
    ∃ x : X i, ∀ (d : ∀ k, Basis (Retained i x k) F (Retained i x k → F)) u,
      Simultaneous d (fun r => deleteTable (T r) i x) u →
      M - pathEnergy (PowerDual.s a) ρ u ≤
        (a + 1) / 2 * (Fintype.card I : ℝ) ^ (1 / a) * (M / Fintype.card (X i))^2 := by
  have hp (k : I) := zero_lt_one.trans_le (hr k)
  obtain ⟨x, lift⟩ := opt.coordinate_lift (PowerDual.one_lt_s ha) hp i
  refine ⟨x, fun d u hu => ?_⟩
  obtain ⟨c, z, y, hz, nn, _, hle, avoid, cost⟩ := lift d u hu
  have aligned := opt.changeBasis (PowerDual.s_pos ha) hz
  have loss := aligned.dual_fibre_loss ha hr nn i x avoid
  rw [change_energy (PowerDual.s_pos ha) ρ opt.cover.1 hz] at loss
  have h0 := mul_nonneg (hp i).le (Real.rpow_nonneg (aligned.cover.1 i x) (PowerDual.s a - 1))
  exact (sub_le_sub_left cost _).trans (loss.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h0 hle 2) (by have := zero_lt_one.trans_le ha; positivity)))

#print axioms Optimum.dual_fibre_loss
#print axioms Optimum.dual_coordinate_deletion
end SliceCore.TensorTransport.Power

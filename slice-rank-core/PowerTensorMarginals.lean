module

public import PowerDual
public import PowerListPackEnergy

/-! Dual certificates in the supplied product basis. The edges are actual nonzero
coefficients (the union of their supports for simultaneous covers). In particular,
a packed list has a priced basis axis, whereas a family index is not a vertex. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags
open CoverEnergy (marginal marginal_nonneg)

variable {I : Type*} {J : I → Type*} {a : ℝ} {ρ : I → ℝ}

/-- The multiplier of the dual power energy for a primal price `ρ i`. -/
def dualMultiplier (a : ℝ) (ρ : I → ℝ) (x : Σ i, J i) := (ρ x.1)⁻¹ ^ a

theorem dualMultiplier_pos (a : ℝ) (hr : ∀ i, 0 < ρ i) (x : Σ i, J i) :
    0 < dualMultiplier a ρ x := Real.rpow_pos_of_pos (inv_pos.mpr (hr x.1)) _

theorem dualMultiplier_price (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i) (x : Σ i, J i) :
    dualMultiplier a ρ x ^ (-1 / a) = ρ x.1 := by
  rw [dualMultiplier, PowerDual.list_price ha (inv_pos.mpr (hr x.1)), inv_inv]

theorem dualMultiplier_list {K : Option I → Type*} (α a : ℝ) (x : Σ i, K i) :
    dualMultiplier a (ListPack.multiplier α) x = if x.1 = none then α ^ a else 1 := by
  unfold dualMultiplier ListPack.multiplier
  split <;> simp

variable [Fintype I] [∀ i, Fintype (J i)]

theorem pathEnergy_eq_dual_cost (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i) (w : ∀ i, J i → ℝ) :
    pathEnergy (PowerDual.s a) ρ w =
      PowerDual.cost a (dualMultiplier a ρ) (fun x : Σ i, J i => w x.1 x.2) := by
  simp only [pathEnergy, PowerDual.cost, dualMultiplier_price ha hr, Fintype.sum_sigma]

section Tuples
variable {E : Type*} [Fintype E] {tuple : E → ∀ i, J i} {w : ∀ i, J i → ℝ} {μ : E → ℝ}

/-- A joint mass certificate, with both normalizations of the marginal level.
The single-tensor instance uses `Supported` and `incidence` definitionally. -/
structure TupleMarginals (a : ℝ) (ρ : I → ℝ) (tuple : E → ∀ i, J i)
    (w : ∀ i, J i → ℝ) (μ : E → ℝ) : Prop where
  optimal : PowerDual.Optimal (fun e => edge (tuple e)) a (dualMultiplier a ρ) μ
  weight : ∀ i j, w i j = dualMultiplier a ρ ⟨i, j⟩ *
    marginal (fun e => edge (tuple e)) μ ⟨i, j⟩ ^ a
  inverse : ∀ i j, marginal (fun e => edge (tuple e)) μ ⟨i, j⟩ =
    (w i j / dualMultiplier a ρ ⟨i, j⟩) ^ (1 / a)
  level : ∀ i j, marginal (fun e => edge (tuple e)) μ ⟨i, j⟩ =
    ρ i * (w i j) ^ (PowerDual.s a - 1)
  tight : ∀ e, 0 < μ e → ∑ i, w i (tuple e i) = 1
  cost_eq_mass : pathEnergy (PowerDual.s a) ρ w = ∑ e, μ e

/-- The level is the sum of the masses of just those tuples using this vector. -/
theorem TupleMarginals.fibre (h : TupleMarginals a ρ tuple w μ) (i : I) (j : J i) :
    (∑ e with tuple e i = j, μ e) = ρ i * (w i j) ^ (PowerDual.s a - 1) := by
  rw [← h.level, sum_filter, marginal]
  simp only [mem_edge]

theorem TupleMarginals.axis (h : TupleMarginals a ρ tuple w μ) (i : I) :
    ∑ j, marginal (fun e => edge (tuple e)) μ ⟨i, j⟩ = pathEnergy (PowerDual.s a) ρ w := by
  rw [h.cost_eq_mass]
  unfold marginal
  rw [sum_comm]
  simp only [mem_edge, Fintype.sum_ite_eq]

/-- Changing from weights to marginals reparametrizes each flag, including
on the list axis where the multiplier need not be one. -/
theorem TupleMarginals.flag {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (h : TupleMarginals a ρ tuple w μ) (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (i : I) (b : J i → V) {t : ℝ} (ht : 0 < t) :
    levelSpan F b (fun j => marginal (fun e => edge (tuple e)) μ ⟨i, j⟩) t =
      levelSpan F b (w i) ((ρ i)⁻¹ ^ a * t ^ a) := by
  have eq : {j | t ≤ marginal (fun e => edge (tuple e)) μ ⟨i, j⟩} =
      {j | (ρ i)⁻¹ ^ a * t ^ a ≤ w i j} := by
    ext j
    simp only [Set.mem_ofPred_eq, h.weight i j, dualMultiplier]
    rw [mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (inv_pos.mpr (hr i)) a),
      Real.rpow_le_rpow_iff ht.le (marginal_nonneg _ h.optimal.nonneg _) (zero_lt_one.trans_le ha)]
  rw [levelSpan, levelSpan, eq]

/-- At exponent two the certificate is also a weighted quadratic certificate
in the original `CoverEnergy` convention. -/
theorem TupleMarginals.quadratic (h : TupleMarginals 1 ρ tuple w μ) :
    CoverEnergy.Optimal (fun e => edge (tuple e)) (fun x => (ρ x.1)⁻¹) μ := by
  have eq : PowerDual.weight (fun e => edge (tuple e)) 1 (dualMultiplier 1 ρ) μ =
      CoverEnergy.weight (fun e => edge (tuple e)) (fun x => (ρ x.1)⁻¹) μ := by
    funext x
    simp only [PowerDual.weight, CoverEnergy.weight, dualMultiplier, Real.rpow_one]
  exact ⟨h.optimal.nonneg, eq ▸ h.optimal.cover, eq ▸ h.optimal.tight⟩

private theorem realize (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (hw : CoverEnergy.Covers (fun e => edge (tuple e)) (fun x => w x.1 x.2))
    (hm : ∀ v : ∀ i, J i → ℝ,
      CoverEnergy.Covers (fun e => edge (tuple e)) (fun x => v x.1 x.2) →
      pathEnergy (PowerDual.s a) ρ w ≤ pathEnergy (PowerDual.s a) ρ v) :
    ∃ μ, TupleMarginals a ρ tuple w μ := by
  let H := fun e => edge (tuple e)
  have ne (e : E) : (H e).Nonempty := by
    by_contra hn
    have bad : 1 ≤ ∑ j ∈ H e, w j.1 j.2 := hw.2 e
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at bad
    exact zero_lt_one.not_ge bad
  have hc := dualMultiplier_pos (J := J) a hr
  have minCost (v : (Σ i, J i) → ℝ) (hv : CoverEnergy.Covers H v) :
      PowerDual.cost a (dualMultiplier a ρ) (fun x : Σ i, J i => w x.1 x.2) ≤
        PowerDual.cost a (dualMultiplier a ρ) v := by
    have le := hm (fun i j => v ⟨i, j⟩) hv
    rw [pathEnergy_eq_dual_cost ha hr, pathEnergy_eq_dual_cost ha hr] at le
    exact le
  obtain ⟨μ, opt, eq, inv⟩ := PowerDual.exists_realizing ne ha hc hw minCost
  refine ⟨μ, opt, fun i j => congrFun eq ⟨i, j⟩, fun i j => inv ⟨i, j⟩, ?_, ?_, ?_⟩
  · intro i j
    rw [inv, Real.div_rpow (hw.1 ⟨i, j⟩) (hc ⟨i, j⟩).le, PowerDual.s,
      add_sub_cancel_left, one_div, dualMultiplier,
      Real.rpow_rpow_inv (inv_pos.mpr (hr i)).le (zero_lt_one.trans_le ha).ne',
      div_inv_eq_mul, mul_comm]
  · intro e he
    have tight := opt.tight e he
    rw [← eq, show H e = edge (tuple e) from rfl, sum_edge] at tight
    exact tight
  · rw [pathEnergy_eq_dual_cost ha hr, eq, opt.cost_eq_mass ha hc]

end Tuples

variable {F R : Type*} [Field F] {X : I → Type*} [∀ i, Fintype (X i)]

/-- Fixed-basis version, allowing basis labels unrelated to the alphabets.
No nonempty-axis hypothesis is needed once a feasible cover is given. -/
theorem minimum_marginals (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    {b : ∀ i, Basis (J i) F (X i → F)} {U : (∀ i, X i) → F} {w : ∀ i, J i → ℝ}
    (hw : Covers b U w 1) (hm : ∀ v, Covers b U v 1 →
      pathEnergy (PowerDual.s a) ρ w ≤ pathEnergy (PowerDual.s a) ρ v) :
    ∃ μ : Supported b U → ℝ, TupleMarginals a ρ Subtype.val w μ :=
  realize ha hr ((covers_iff b U w).mp hw) (fun v hv => hm v ((covers_iff b U v).mpr hv))

/-- On every fixed product basis, the minimum is the attained dual maximum.
The hypothesis on axes rules out an uncoverable nonzero scalar. -/
theorem tensor_duality [Nonempty I] (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (b : ∀ i, Basis (J i) F (X i → F)) (U : (∀ i, X i) → F) :
    ∃ (w : ∀ i, J i → ℝ) (μ : Supported b U → ℝ), Covers b U w 1 ∧
      TupleMarginals a ρ Subtype.val w μ ∧
      PowerDual.objective (incidence b U) a (dualMultiplier a ρ) μ = pathEnergy (PowerDual.s a) ρ w ∧
      (∀ ν, 0 ≤ ν → PowerDual.objective (incidence b U) a (dualMultiplier a ρ) ν ≤
        PowerDual.objective (incidence b U) a (dualMultiplier a ρ) μ) ∧
      (∀ v, Covers b U v 1 → pathEnergy (PowerDual.s a) ρ w ≤ pathEnergy (PowerDual.s a) ρ v) ∧
      ∀ v, Covers b U v 1 → pathEnergy (PowerDual.s a) ρ v = pathEnergy (PowerDual.s a) ρ w →
        v = w := by
  have hc := dualMultiplier_pos (J := J) a hr
  have ne (e : Supported b U) : (incidence b U e).Nonempty := by
    rw [incidence, ← card_pos, card_edge]
    exact Fintype.card_pos
  obtain ⟨ν, hν⟩ := PowerDual.exists_optimal (incidence b U) ne ha hc
  let w := fun i j => PowerDual.weight (incidence b U) a (dualMultiplier a ρ) ν ⟨i, j⟩
  have hw : Covers b U w 1 := (covers_iff b U w).mpr hν.cover
  have minW (v) (hv : Covers b U v 1) :
      pathEnergy (PowerDual.s a) ρ w ≤ pathEnergy (PowerDual.s a) ρ v := by
    rw [pathEnergy_eq_dual_cost ha hr, pathEnergy_eq_dual_cost ha hr]
    exact hν.isMin ha hc ((covers_iff b U v).mp hv)
  obtain ⟨μ, cert⟩ := minimum_marginals ha hr hw minW
  refine ⟨w, μ, hw, cert, (cert.optimal.objective_eq_mass ha).trans cert.cost_eq_mass.symm,
    fun _ => cert.optimal.isMax ha hc, minW, fun v hv eq => ?_⟩
  rw [pathEnergy_eq_dual_cost ha hr, pathEnergy_eq_dual_cost ha hr] at eq
  have he := hν.unique_cover ha hc ((covers_iff b U v).mp hv) eq
  exact funext fun i => funext fun j => congrFun he ⟨i, j⟩

variable {b d : ∀ i, Basis (X i) F (X i → F)} {w : ∀ i, X i → ℝ}
  {T : R → (∀ i, X i) → F} {U : (∀ i, X i) → F}

/-- A repeated tuple is a single constraint even for an infinite family. -/
abbrev FamilySupported (b : ∀ i, Basis (X i) F (X i → F)) (T : R → (∀ i, X i) → F) :=
  {e // ∃ r, coeff b (T r) e ≠ 0}

theorem simultaneous_iff_incidence : Simultaneous b T w ↔
    CoverEnergy.Covers (fun e : FamilySupported b T => edge e.val) (fun x => w x.1 x.2) := by
  constructor
  · rintro ⟨hw, cov⟩
    refine ⟨fun x => hw x.1 x.2, fun e => ?_⟩
    obtain ⟨r, hr⟩ := e.property
    rw [sum_edge]
    exact cov r e.val hr
  rintro ⟨hw, cov⟩
  refine ⟨fun i j => hw ⟨i, j⟩, fun r e he => ?_⟩
  simpa only [sum_edge] using cov ⟨e, r, he⟩

theorem Optimum.marginals (opt : Optimum (PowerDual.s a) ρ T b w)
    (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i) :
    ∃ μ : FamilySupported b T → ℝ, TupleMarginals a ρ Subtype.val w μ :=
  realize ha hr (simultaneous_iff_incidence.mp opt.cover)
    (fun v hv => opt.minimal b v (simultaneous_iff_incidence.mpr hv))

/-- For a single tensor (including `ListPack.pack`) use exactly its original
`Supported` type, not a support tagged with an artificial family index. -/
theorem Optimum.tensor_marginals (opt : Optimum (PowerDual.s a) ρ (fun _ : Unit => U) b w)
    (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i) :
    ∃ μ : Supported b U → ℝ, TupleMarginals a ρ Subtype.val w μ :=
  minimum_marginals ha hr (opt.cover.covers ())
    (fun v hv => opt.minimal b v ⟨hv.1, fun _ => hv.2⟩)

omit [Fintype I] in
/-- The original flags need only be adapted at positive thresholds. -/
private theorem adapted_weights
    (hd : ∀ i, Adapted (d i) (fun t : {t : ℝ // 0 < t} => levelSpan F (b i) (w i) t)) :
    ∃ v : ∀ i, X i → ℝ, ∀ i, Transport (b i) (w i) (d i) (v i) := by
  choose v nn level using fun i j => exists_level F (b i) (w i) ((d i).ne_zero j)
  refine ⟨v, fun i => ⟨nn i, fun t ht => ?_⟩⟩
  have eq : {j | t ≤ v i j} = {j | d i j ∈ levelSpan F (b i) (w i) t} :=
    Set.ext fun j => (level i j t ht).symm
  rw [levelSpan, eq]
  exact hd i ⟨t, ht⟩

/-- Reoptimize the masses in the new basis. No inclusion between the old and
new supports, or matching between individual tuples, is assumed. -/
theorem Optimum.adapted_marginals (opt : Optimum (PowerDual.s a) ρ T b w)
    (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (hd : ∀ i, Adapted (d i) (fun t : {t : ℝ // 0 < t} => levelSpan F (b i) (w i) t)) :
    ∃ (v : ∀ i, X i → ℝ) (μ : FamilySupported d T → ℝ), (∀ i, Transport (b i) (w i) (d i) (v i)) ∧
      TupleMarginals a ρ Subtype.val v μ ∧ pathEnergy (PowerDual.s a) ρ w = ∑ e, μ e := by
  obtain ⟨v, tr⟩ := adapted_weights hd
  obtain ⟨μ, cert⟩ := (opt.changeBasis (PowerDual.s_pos ha) tr).marginals ha hr
  exact ⟨v, μ, tr, cert, (change_energy (PowerDual.s_pos ha) ρ opt.cover.1 tr).symm.trans
    cert.cost_eq_mass⟩

theorem Optimum.adapted_tensor_marginals
    (opt : Optimum (PowerDual.s a) ρ (fun _ : Unit => U) b w)
    (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (hd : ∀ i, Adapted (d i) (fun t : {t : ℝ // 0 < t} => levelSpan F (b i) (w i) t)) :
    ∃ (v : ∀ i, X i → ℝ) (μ : Supported d U → ℝ), (∀ i, Transport (b i) (w i) (d i) (v i)) ∧
      TupleMarginals a ρ Subtype.val v μ ∧ pathEnergy (PowerDual.s a) ρ w = ∑ e, μ e := by
  obtain ⟨v, tr⟩ := adapted_weights hd
  obtain ⟨μ, cert⟩ := (opt.changeBasis (PowerDual.s_pos ha) tr).tensor_marginals ha hr
  exact ⟨v, μ, tr, cert, (change_energy (PowerDual.s_pos ha) ρ opt.cover.1 tr).symm.trans
    cert.cost_eq_mass⟩

#print axioms dualMultiplier
#print axioms dualMultiplier_pos
#print axioms dualMultiplier_price
#print axioms dualMultiplier_list
#print axioms pathEnergy_eq_dual_cost
#print axioms TupleMarginals
#print axioms TupleMarginals.optimal
#print axioms TupleMarginals.weight
#print axioms TupleMarginals.inverse
#print axioms TupleMarginals.level
#print axioms TupleMarginals.tight
#print axioms TupleMarginals.cost_eq_mass
#print axioms TupleMarginals.fibre
#print axioms TupleMarginals.axis
#print axioms TupleMarginals.flag
#print axioms TupleMarginals.quadratic
#check minimum_marginals
#print axioms minimum_marginals
#check tensor_duality
#print axioms tensor_duality
#print axioms FamilySupported
#print axioms simultaneous_iff_incidence
#check Optimum.marginals
#print axioms Optimum.marginals
#check Optimum.tensor_marginals
#print axioms Optimum.tensor_marginals
#check Optimum.adapted_marginals
#print axioms Optimum.adapted_marginals
#check Optimum.adapted_tensor_marginals
#print axioms Optimum.adapted_tensor_marginals
end SliceCore.TensorTransport.Power

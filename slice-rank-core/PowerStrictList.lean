module

public import PowerListPackEnergy

/-! On one letter in one active direction, a one-member list already
separates the packed quadratic minimum from the simultaneous one. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Module

variable {F : Type*} [Field F] {α : ℝ}

/-- In the coordinate basis, split the unit demand between the list and
active axes in the ratio `α : 1`. -/
private theorem singleton_upper (hα : 0 < α) (T : Unit → (Unit → Unit) → F) :
    weighted 2 α T ≤ 1 / (1 + α) := by
  let b := fun _ : Unit => Pi.basisFun F Unit
  let u := weights (fun _ : Unit => α / (1 + α)) (fun _ _ : Unit => 1 / (1 + α))
  have hc : Simultaneous (basis (Pi.basisFun F Unit) b) (fun _ : Unit => pack T) u := by
    refine ⟨?_, fun _ e _ => ?_⟩
    · intro j x
      cases j with
      | none => exact div_nonneg hα.le (by positivity)
      | some => exact div_nonneg zero_le_one (by positivity)
    · rw [Fintype.sum_option, Fintype.sum_unique]
      change 1 ≤ α / (1 + α) + 1 / (1 + α)
      rw [← add_div, add_comm α, div_self (by positivity)]
  refine (hc.energy_le (by norm_num : (1 : ℝ) < 2) (multiplier_pos hα)).trans_eq ?_
  rw [cost_split]
  simp [u, weights, pathEnergy]
  field_simp
  ring

/-- Exact minima for every nonzero one-member, one-letter table. For the
packed lower bound a supported tuple exists in every product basis, and
at an optimum each of its two weights is fixed by the axis identity. -/
theorem singleton_minima (hα : 0 < α) (T : Unit → (Unit → Unit) → F) (hne : T ≠ 0) :
    energy 2 (fun _ : Unit => 1) T = 1 ∧ weighted 2 α T = 1 / (1 + α) := by
  have hs : (1 : ℝ) < 2 := by norm_num
  constructor
  · have hc : Simultaneous (fun _ : Unit => Pi.basisFun F Unit) T 1 :=
      ⟨fun _ _ => zero_le_one, fun _ _ _ => by simp⟩
    refine le_antisymm ?_ ?_
    · simpa [pathEnergy] using hc.energy_le hs (fun _ => zero_lt_one)
    · simpa using energy_floor hs (fun _ => le_refl (1 : ℝ)) T hne
  refine le_antisymm (singleton_upper hα T) ?_
  obtain ⟨B,u,opt,_⟩ := exists_optimum hs (fun j => (multiplier_pos hα j).le)
    (fun _ : Unit => pack T)
  let b := fun i : Unit => B (some i)
  have supp : ∃ p e, coeff b (T p) e ≠ 0 := by
    by_contra! bad
    apply hne
    funext p
    rw [← expand b (T p)]
    simp [bad]
  obtain ⟨p,e,he⟩ := supp
  obtain ⟨q,hq⟩ := (support_pack T B e).mpr ⟨p,he⟩
  have demand := opt.cover.2 () _ hq
  rw [Fintype.sum_option, Fintype.sum_unique] at demand
  change 1 ≤ u none q + u (some ()) (e ()) at demand
  have list := opt.axis_sum hs none
  have active := opt.axis_sum hs (some ())
  rw [← opt.energy_eq] at list active
  change (∑ x : Unit, α⁻¹ * (u none x)^((2 : ℝ)-1)) = weighted 2 α T at list
  change (∑ x : Unit, 1 * (u (some ()) x)^((2 : ℝ)-1)) = weighted 2 α T at active
  rw [Fintype.sum_unique, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at list active
  rw [one_mul] at active
  have list_eq : u none () = α * weighted 2 α T := by
    rw [← list, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [div_le_iff₀ (by positivity : 0 < 1 + α)]
  refine demand.trans_eq ?_
  change u none () + u (some ()) () = _
  rw [list_eq, active]
  ring

/-- The constant-one tensor over any field witnesses strictness for every
positive list parameter, with no upper bound on the parameter. -/
theorem weighted_lt_active_singleton (F : Type*) [Field F] (hα : 0 < α) :
    let T : Unit → (Unit → Unit) → F := fun _ _ => 1
    T ≠ 0 ∧ energy 2 (fun _ : Unit => 1) T = 1 ∧ weighted 2 α T = 1 / (1 + α) ∧
      weighted 2 α T < energy 2 (fun _ : Unit => 1) T := by
  intro T
  have hne : T ≠ 0 := fun h => one_ne_zero (congrFun (congrFun h ()) id)
  obtain ⟨ha,hw⟩ := singleton_minima hα T hne
  refine ⟨hne,ha,hw,?_⟩
  rw [ha,hw,div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ hα

#check singleton_minima
#print axioms singleton_minima
#check weighted_lt_active_singleton
#print axioms weighted_lt_active_singleton
end SliceCore.TensorTransport.Power.ListPack

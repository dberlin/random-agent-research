module

public import PowerListPack

/-! Comparison of the weighted minimum on a packed list with the active
simultaneous minimum. The comparison need not be an equality. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.ListPack
open Classical Module Finset

universe u
variable {I F : Type*} [Field F] {P : Type u} {X : I → Type u} {s α R : ℝ}

def multiplier (α : ℝ) (j : Option I) : ℝ := if j = none then α⁻¹ else 1

theorem multiplier_pos (hα : 0 < α) (j : Option I) : 0 < multiplier α j := by
  cases j <;> simp [multiplier,hα]

variable [Fintype I] [Fintype P] [∀ i, Fintype (X i)]
  {T : P → (∀ i, X i) → F} {u : ∀ j, Axes P X j → ℝ}

def weighted (s α : ℝ) (T : P → (∀ i, X i) → F) :=
  energy s (multiplier α) (fun _ : Unit => pack T)

theorem cost_split (s α : ℝ) (u : ∀ j, Axes P X j → ℝ) :
    pathEnergy s (multiplier α) u =
      α⁻¹ * (∑ p, (u none p)^s) + pathEnergy s (fun _ : I => 1) (fun i => u (some i)) := by
  rw [pathEnergy, Fintype.sum_option, Finset.mul_sum]
  rfl

theorem cost_zero_list (hs : 0 < s) (α : ℝ) (w : ∀ i, X i → ℝ) :
    pathEnergy s (multiplier α) (weights (0 : P → ℝ) w) = pathEnergy s (fun _ : I => 1) w := by
  rw [cost_split]
  simp [weights, Real.zero_rpow hs.ne']

theorem weighted_le_active [Nonempty I] (hs : 1 < s) (hα : 0 < α) (T : P → (∀ i, X i) → F) :
    weighted s α T ≤ energy s (fun _ : I => 1) T := by
  obtain ⟨b,w,opt,_⟩ := exists_optimum hs (fun _ : I => zero_le_one) T
  have h := (zero_list_simultaneous_iff (basis (Pi.basisFun F P) b) T w).mpr opt.cover
  exact (h.energy_le hs (multiplier_pos hα)).trans_eq
    ((cost_zero_list (P := P) (zero_lt_one.trans hs) α w).trans opt.energy_eq.symm)

theorem active_cost_le (hα : 0 < α) (hu : 0 ≤ u) (s : ℝ) :
    pathEnergy s (fun _ : I => 1) (fun i => u (some i)) ≤ pathEnergy s (multiplier α) u := by
  rw [cost_split]
  exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hα.le)
    (sum_nonneg fun p _ => Real.rpow_nonneg (hu none p) s))

/-- Each list weight separately is controlled by the entire budget. -/
theorem list_weight_le (hs : 0 < s) (hα : 0 < α) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (budget : pathEnergy s (multiplier α) u ≤ R) (p : P) :
    u none p ≤ (α*R)^(1/s) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos (hu none p) (mul_nonneg hα.le hR) hs]
  apply (inv_mul_le_iff₀ hα).mp
  rw [cost_split] at budget
  refine le_trans ?_ budget
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hα.le)
    exact single_le_sum (f := fun q => (u none q)^s)
      (fun q _ => Real.rpow_nonneg (hu none q) s) (mem_univ p)
  · exact sum_nonneg fun i _ => sum_nonneg fun q _ =>
      mul_nonneg zero_le_one (Real.rpow_nonneg (hu (some i) q) s)

theorem quarter_bound (hs : 1 < s) (hs' : s ≤ 2) (hR : 0 ≤ R) :
    (1/(16*(1+R))*R)^(1/s) < (1:ℝ)/4 := by
  rw [one_div_mul_eq_div, one_div s,
    Real.rpow_inv_lt_iff_of_pos (by positivity) (by norm_num) (zero_lt_one.trans hs)]
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs')
  rw [Real.rpow_two, div_lt_iff₀ (by positivity)]
  linarith

theorem list_weight_lt_quarter (hs : 1 < s) (hs' : s ≤ 2) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (budget : pathEnergy s (multiplier (1/(16*(1+R)))) u ≤ R) (p : P) :
    u none p < 1/4 :=
  (list_weight_le (zero_lt_one.trans hs) (by positivity) hR hu budget p).trans_lt
    (quarter_bound hs hs' hR)

/-- Partial demand yields a reverse comparison only after rescaling. -/
theorem active_le_weighted [Nonempty I] (hs : 1 < s) (hα : 0 < α) (hR : 0 ≤ R)
    (budget : weighted s α T ≤ R) (small : (α*R)^(1/s) < 1) :
    energy s (fun _ : I => 1) T ≤ weighted s α T / (1-(α*R)^(1/s))^s := by
  obtain ⟨B,u,opt,_⟩ := exists_optimum hs (fun j => (multiplier_pos hα j).le)
    (fun _ : Unit => pack T)
  have eq : weighted s α T = pathEnergy s (multiplier α) u := opt.energy_eq
  have hv := list_weight_le (zero_lt_one.trans hs) hα hR opt.cover.1 (eq.symm.trans_le budget)
  obtain ⟨nn,hc⟩ := partial_demand (opt.cover.covers ()) hv
  obtain ⟨_,_,act,_⟩ := exists_optimum hs (fun _ : I => zero_le_one) T
  have hd := sub_pos.mpr small
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hd s),act.energy_eq,eq]
  exact (act.demand hd (fun i => B (some i)) _ nn (fun p => (hc p).2)).trans
    (active_cost_le hα opt.cover.1 s)

#check multiplier_pos
#print axioms multiplier_pos
#check active_cost_le
#print axioms active_cost_le
#check cost_split
#print axioms cost_split
#check cost_zero_list
#print axioms cost_zero_list
#check weighted_le_active
#print axioms weighted_le_active
#check list_weight_le
#print axioms list_weight_le
#check quarter_bound
#print axioms quarter_bound
#check list_weight_lt_quarter
#print axioms list_weight_lt_quarter
#check active_le_weighted
#print axioms active_le_weighted
end SliceCore.TensorTransport.Power.ListPack

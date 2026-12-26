module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.CoverEnergy
open Classical Finset

/-! The edge index retains multiplicities. Neither index type needs to be inhabited. -/
variable {E V : Type*} [Fintype E] [Fintype V]

def marginal (edge : E → Finset V) (μ : E → ℝ) (j : V) : ℝ :=
  ∑ e, if j ∈ edge e then μ e else 0

def weight (edge : E → Finset V) (α : V → ℝ) (μ : E → ℝ) (j : V) : ℝ :=
  α j * marginal edge μ j

def energy (α p : V → ℝ) : ℝ := ∑ j, α j * p j ^ 2

def objective (edge : E → Finset V) (α : V → ℝ) (μ : E → ℝ) : ℝ :=
  2 * ∑ e, μ e - energy α (marginal edge μ)

def cost (α w : V → ℝ) : ℝ := ∑ j, w j ^ 2 / α j

def Covers (edge : E → Finset V) (w : V → ℝ) : Prop :=
  0 ≤ w ∧ ∀ e, 1 ≤ ∑ j ∈ edge e, w j

/-- A certificate with no quantification over competitors. -/
structure Optimal (edge : E → Finset V) (α : V → ℝ) (μ : E → ℝ) : Prop where
  nonneg : 0 ≤ μ
  cover : Covers edge (weight edge α μ)
  tight : ∀ e, 0 < μ e → ∑ j ∈ edge e, weight edge α μ j = 1

variable {edge : E → Finset V} {α w : V → ℝ} {μ ν : E → ℝ}

omit [Fintype V] in
theorem marginal_mono (edge : E → Finset V) (h : μ ≤ ν) :
    marginal edge μ ≤ marginal edge ν := by
  intro j
  apply sum_le_sum
  intro e _
  split
  · exact h e
  · exact le_rfl

omit [Fintype V] in
theorem marginal_nonneg (edge : E → Finset V) (h : 0 ≤ μ) : 0 ≤ marginal edge μ := by
  intro j
  apply sum_nonneg
  intro e _
  split
  · exact h e
  · exact le_rfl

omit [Fintype V] in
theorem le_marginal (h : 0 ≤ μ) {e : E} {j : V} (hj : j ∈ edge e) :
    μ e ≤ marginal edge μ j := by
  unfold marginal
  have h0 (i : E) (_ : i ∈ univ) : 0 ≤ (if j ∈ edge i then μ i else 0) := by
    split
    · exact h i
    · exact le_rfl
  simpa only [hj, ↓reduceIte] using single_le_sum h0 (mem_univ e)

omit [Fintype V] in
theorem marginal_add (edge : E → Finset V) (μ ν : E → ℝ) :
    marginal edge (μ + ν) = marginal edge μ + marginal edge ν := by
  ext j
  simp only [marginal, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split <;> simp

omit [Fintype V] in
theorem marginal_sub (edge : E → Finset V) (μ ν : E → ℝ) :
    marginal edge (μ - ν) = marginal edge μ - marginal edge ν := by
  rw [eq_sub_iff_add_eq, ← marginal_add, sub_add_cancel]

theorem sum_marginal_mul (edge : E → Finset V) (μ : E → ℝ) (w : V → ℝ) :
    ∑ j, marginal edge μ j * w j = ∑ e, μ e * ∑ j ∈ edge e, w j := by
  simp only [marginal, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_ite_mem, univ_inter, mul_sum]

omit [Fintype V] in
theorem marginal_le_mass (edge : E → Finset V) (hμ : 0 ≤ μ) (j : V) :
    marginal edge μ j ≤ ∑ e, μ e := by
  apply sum_le_sum
  intro e _
  split
  · exact le_rfl
  · exact hμ e

/-- No partition into axes is needed for the quadratic loss bound. -/
theorem energy_le_sq_mass (hα : ∀ j, α j ≤ 1) (hμ : 0 ≤ μ)
    {d : ℕ} (hd : ∀ e, (edge e).card ≤ d) :
    energy α (marginal edge μ) ≤ (d : ℝ) * (∑ e, μ e) ^ 2 := by
  let M := ∑ e, μ e
  have hM : 0 ≤ M := sum_nonneg fun e _ => hμ e
  have hw (j : V) : weight edge α μ j ≤ M :=
    (mul_le_of_le_one_left (marginal_nonneg edge hμ j) (hα j)).trans (marginal_le_mass edge hμ j)
  calc
    _ = ∑ j, marginal edge μ j * weight edge α μ j :=
      sum_congr rfl fun j _ => by unfold weight; ring
    _ = ∑ e, μ e * ∑ j ∈ edge e, weight edge α μ j := sum_marginal_mul _ _ _
    _ ≤ ∑ e, μ e * ((d : ℝ) * M) := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (hμ e)
      calc
        _ ≤ ∑ _j ∈ edge e, M := sum_le_sum fun j _ => hw j
        _ = ((edge e).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd e)) hM
    _ = _ := by rw [← sum_mul]; unfold M; ring

/-- Exact second-order variation, including signed perturbations. -/
theorem objective_add (edge : E → Finset V) (α : V → ℝ) (μ ν : E → ℝ) :
    objective edge α (μ + ν) = objective edge α μ +
      2 * (∑ e, ν e * (1 - ∑ j ∈ edge e, weight edge α μ j)) -
      energy α (marginal edge ν) := by
  have expand : energy α (marginal edge (μ + ν)) = energy α (marginal edge μ) +
      2 * (∑ j, marginal edge ν j * weight edge α μ j) + energy α (marginal edge ν) := by
    rw [marginal_add]
    simp only [energy, mul_sum, ← sum_add_distrib, Pi.add_apply, weight]
    exact sum_congr rfl fun j _ => by ring
  unfold objective
  rw [expand, sum_marginal_mul]
  simp only [Pi.add_apply, sum_add_distrib, mul_sub, mul_one, sum_sub_distrib]
  ring

/-- The duality gap splits into a squared distance and the edge slacks. -/
theorem gap (edge : E → Finset V) (hα : ∀ j, 0 < α j) (μ : E → ℝ) (w : V → ℝ) :
    cost α w - objective edge α μ = cost α (w - weight edge α μ) +
      2 * ∑ e, μ e * ((∑ j ∈ edge e, w j) - 1) := by
  have expand : cost α (w - weight edge α μ) = cost α w + energy α (marginal edge μ) -
      2 * ∑ j, marginal edge μ j * w j := by
    simp only [cost, energy, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Pi.sub_apply, weight]
    apply sum_congr rfl
    intro j _
    have h := hα j
    field_simp
    ring
  rw [expand, sum_marginal_mul, objective]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

omit [Fintype V] in
private theorem slack_nonneg (hμ : 0 ≤ μ) (hw : ∀ e, 0 < μ e → 1 ≤ ∑ j ∈ edge e, w j) :
    0 ≤ ∑ e, μ e * ((∑ j ∈ edge e, w j) - 1) := by
  apply sum_nonneg
  intro e _
  rcases (show 0 ≤ μ e from hμ e).eq_or_lt with he | he
  · rw [← he, zero_mul]
  · exact mul_nonneg he.le (sub_nonneg.mpr (hw e he))

theorem cost_nonneg (hα : ∀ j, 0 < α j) (w : V → ℝ) : 0 ≤ cost α w :=
  sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hα j).le

/-- The test cover only needs to work on edges with positive mass. -/
theorem weak_duality_on (hα : ∀ j, 0 < α j) (hμ : 0 ≤ μ)
    (hw : ∀ e, 0 < μ e → 1 ≤ ∑ j ∈ edge e, w j) : objective edge α μ ≤ cost α w := by
  rw [← sub_nonneg, gap edge hα]
  exact add_nonneg (cost_nonneg hα _) (mul_nonneg zero_le_two (slack_nonneg hμ hw))

theorem weak_duality (hα : ∀ j, 0 < α j) (hμ : 0 ≤ μ) (hw : Covers edge w) :
    objective edge α μ ≤ cost α w :=
  weak_duality_on hα hμ fun e _ => hw.2 e

private theorem eq_weight_of_gap_zero (hα : ∀ j, 0 < α j) (hμ : 0 ≤ μ) (hw : Covers edge w)
    (heq : cost α w = objective edge α μ) : w = weight edge α μ := by
  have hcost : cost α (w - weight edge α μ) = 0 := by
    have hs := slack_nonneg (edge := edge) (w := w) hμ (fun e _ => hw.2 e)
    have hc := cost_nonneg hα (w - weight edge α μ)
    linarith only [hs, hc, gap edge hα μ w, heq]
  have hp (j : V) (_ : j ∈ univ) : 0 ≤ (w - weight edge α μ) j ^ 2 / α j :=
    div_nonneg (sq_nonneg _) (hα j).le
  ext j
  have hz := (sum_eq_zero_iff_of_nonneg hp).mp hcost j (mem_univ j)
  simpa [div_eq_zero_iff, (hα j).ne', sub_eq_zero] using hz

namespace Optimal

theorem energy_eq_mass (h : Optimal edge α μ) : energy α (marginal edge μ) = ∑ e, μ e := by
  calc
    _ = ∑ j, marginal edge μ j * weight edge α μ j :=
      sum_congr rfl fun j _ => by unfold weight; ring
    _ = _ := by
      rw [sum_marginal_mul]
      apply sum_congr rfl
      intro e _
      rcases (show 0 ≤ μ e from h.nonneg e).eq_or_lt with he | he
      · rw [← he, zero_mul]
      · rw [h.tight e he, mul_one]

theorem objective_eq_mass (h : Optimal edge α μ) : objective edge α μ = ∑ e, μ e := by
  rw [objective, h.energy_eq_mass]
  ring

theorem cost_eq_mass (h : Optimal edge α μ) (hα : ∀ j, 0 < α j) :
    cost α (weight edge α μ) = ∑ e, μ e := by
  rw [← h.energy_eq_mass]
  apply sum_congr rfl
  intro j _
  unfold weight
  have hj := hα j
  field_simp

theorem isMax (h : Optimal edge α μ) (hα : ∀ j, 0 < α j) (hν : 0 ≤ ν) :
    objective edge α ν ≤ objective edge α μ := by
  rw [h.objective_eq_mass, ← h.cost_eq_mass hα]
  exact weak_duality hα hν h.cover

theorem isMin (h : Optimal edge α μ) (hα : ∀ j, 0 < α j) (hw : Covers edge w) :
    cost α (weight edge α μ) ≤ cost α w := by
  rw [h.cost_eq_mass hα, ← h.objective_eq_mass]
  exact weak_duality hα h.nonneg hw

theorem unique_cover (h : Optimal edge α μ) (hα : ∀ j, 0 < α j) (hw : Covers edge w)
    (heq : cost α w = cost α (weight edge α μ)) : w = weight edge α μ := by
  apply eq_weight_of_gap_zero hα h.nonneg hw
  rw [heq, h.cost_eq_mass hα, h.objective_eq_mass]

/-- Any submass may be removed. Tightness cancels the entire linear term. -/
theorem objective_sub (h : Optimal edge α μ) (hν : 0 ≤ ν) (hle : ν ≤ μ) :
    objective edge α (μ - ν) = (∑ e, μ e) - energy α (marginal edge ν) := by
  have hz : (∑ e, (-ν) e * (1 - ∑ j ∈ edge e, weight edge α μ j)) = 0 := by
    apply sum_eq_zero
    intro e _
    rcases (show 0 ≤ ν e from hν e).eq_or_lt with he | he
    · simp [← he]
    · rw [h.tight e (he.trans_le (hle e)), sub_self, mul_zero]
  have hn : marginal edge (-ν) = -marginal edge ν := by
    ext j
    simp only [marginal, Pi.neg_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun e _ => by split <;> simp
  rw [sub_eq_add_neg, objective_add, hz, h.objective_eq_mass, hn]
  simp [energy]

/-- When factors are at most one the loss is bounded by the unweighted sum of squares. -/
theorem deletion_bound (h : Optimal edge α μ) (hα : ∀ j, α j ≤ 1) (hν : 0 ≤ ν) (hle : ν ≤ μ) :
    (∑ e, μ e) - objective edge α (μ - ν) ≤ ∑ j, marginal edge ν j ^ 2 := by
  rw [h.objective_sub hν hle, sub_sub_cancel]
  exact sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hα j)

/-- Compare with any cover downstairs, extended by zero on the deleted vertices. -/
theorem deletion_le_cost (h : Optimal edge α μ) (hα : ∀ j, 0 < α j)
    (hν : 0 ≤ ν) (hle : ν ≤ μ) (hw : ∀ e, ν e < μ e → 1 ≤ ∑ j ∈ edge e, w j) :
    (∑ e, μ e) - energy α (marginal edge ν) ≤ cost α w := by
  rw [← h.objective_sub hν hle]
  exact weak_duality_on hα (fun e => sub_nonneg.mpr (hle e)) fun e he => hw e (sub_pos.mp he)

/-- Deleting `x` costs at most `d` times its squared marginal, even for
nonuniform edges. It suffices to cover the edges avoiding `x`. -/
theorem deletion_vertex (h : Optimal edge α μ) (hα : ∀ j, 0 < α j) (h1 : ∀ j, α j ≤ 1)
    {d : ℕ} (hd : ∀ e, (edge e).card ≤ d) (x : V)
    (hw : ∀ e, x ∉ edge e → 1 ≤ ∑ j ∈ edge e, w j) :
    (∑ e, μ e) - cost α w ≤ (d : ℝ) * marginal edge μ x ^ 2 := by
  let ν (e : E) := if x ∈ edge e then μ e else 0
  have hn : 0 ≤ ν := by
    intro e
    unfold ν
    split
    · exact h.nonneg e
    · exact le_rfl
  have hl : ν ≤ μ := by
    intro e
    unfold ν
    split
    · exact le_rfl
    · exact h.nonneg e
  have hr : ∀ e, ν e < μ e → 1 ≤ ∑ j ∈ edge e, w j := by
    intro e he
    apply hw e
    intro hx
    exact he.ne (by simp [ν, hx])
  have hc := h.deletion_le_cost hα hn hl hr
  exact le_trans (sub_le_comm.mp hc) (energy_le_sq_mass h1 hn hd)

end Optimal

private def spike (e : E) (t : ℝ) (i : E) := if e = i then t else 0

private theorem objective_spike (edge : E → Finset V) (α : V → ℝ) (μ : E → ℝ) (e : E) (t : ℝ) :
    objective edge α (μ + spike e t) = objective edge α μ +
      t * (2 * (1 - ∑ j ∈ edge e, weight edge α μ j) - t * ∑ j ∈ edge e, α j) := by
  have hm (j : V) : marginal edge (spike e t) j = if j ∈ edge e then t else 0 := by
    simp only [marginal, spike]
    rw [sum_congr (g := fun i => if e = i then (if j ∈ edge i then t else 0) else 0)
      rfl (fun i _ => by by_cases he : e = i <;> simp [he]), Fintype.sum_ite_eq]
  have hd : energy α (marginal edge (spike e t)) = (∑ j ∈ edge e, α j) * t ^ 2 := by
    simp only [energy, hm, apply_ite (fun x : ℝ => x ^ 2), zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_zero, sum_ite_mem, univ_inter, sum_mul]
  rw [objective_add, hd]
  simp only [spike, ite_mul, zero_mul, Fintype.sum_ite_eq]
  ring

private theorem continuous_objective (edge : E → Finset V) (α : V → ℝ) :
    Continuous (objective edge α) := by
  have hm (j : V) : Continuous (fun μ => marginal edge μ j) := by
    apply continuous_finsetSum
    intro e _
    by_cases hj : j ∈ edge e
    · simp only [hj, ↓reduceIte]; exact continuous_apply e
    · simp only [hj, ↓reduceIte]; exact continuous_const
  exact (continuous_const.mul (continuous_finsetSum univ fun e _ => continuous_apply e)).sub
    (continuous_finsetSum univ fun j _ => continuous_const.mul ((hm j).pow 2))

/-- At the cap `1 / ∑ j ∈ edge e, α j`, the edge already covers itself.
Thus the box maximum satisfies the unrestricted optimality conditions. -/
theorem exists_optimal (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty)
    (hα : ∀ j, 0 < α j) : ∃ μ, Optimal edge α μ := by
  let A (e : E) := ∑ j ∈ edge e, α j
  have ha (e : E) : 0 < A e := sum_pos (fun j _ => hα j) (hne e)
  let cap (e : E) := 1 / A e
  have hc : 0 ≤ cap := fun e => (div_pos zero_lt_one (ha e)).le
  obtain ⟨μ, hμ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc 0 cap).Nonempty from ⟨0, le_rfl, hc⟩) (continuous_objective edge α).continuousOn
  let q (e : E) := ∑ j ∈ edge e, weight edge α μ j
  have step (e : E) (t : ℝ) (hl : 0 ≤ μ e + t) (hu : μ e + t ≤ cap e) :
      t * (2 * (1 - q e) - t * A e) ≤ 0 := by
    have hb : μ + spike e t ∈ Set.Icc 0 cap := by
      constructor
      · intro i
        by_cases hi : e = i
        · subst i; exact (show 0 ≤ μ e + spike e t e by simpa [spike] using hl)
        · simpa [spike, hi] using (show 0 ≤ μ i from hμ.1 i)
      · intro i
        by_cases hi : e = i
        · subst i; simpa [spike] using hu
        · simpa [spike, hi] using hμ.2 i
    have hi : objective edge α (μ + spike e t) ≤ objective edge α μ := hmax hb
    rw [objective_spike] at hi
    exact (add_le_iff_nonpos_right _).mp hi
  have hcover (e : E) : 1 ≤ q e := by
    by_contra! hq
    have hself : μ e * A e ≤ q e := by
      unfold A q
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_marginal hμ.1 hj) (hα j).le
    let t := (1 - q e) / A e
    have ht : 0 < t := div_pos (sub_pos.mpr hq) (ha e)
    have heq : t * A e = 1 - q e := div_mul_cancel₀ _ (ha e).ne'
    have hu : μ e + t ≤ cap e := by
      apply (le_div_iff₀ (ha e)).mpr
      rw [add_mul, heq]
      linarith
    exact (step e t (add_nonneg (hμ.1 e) ht.le) hu).not_gt
      (mul_pos ht (by rw [heq]; linarith))
  refine ⟨μ, hμ.1, ⟨fun j => mul_nonneg (hα j).le (marginal_nonneg edge hμ.1 j), hcover⟩, ?_⟩
  intro e hp
  apply le_antisymm _ (hcover e)
  change q e ≤ 1
  by_contra! hq
  let t := min (μ e) ((q e - 1) / A e)
  have ht : 0 < t := lt_min hp (div_pos (sub_pos.mpr hq) (ha e))
  have hl : t ≤ μ e := min_le_left _ _
  have hr : t * A e ≤ q e - 1 := (le_div_iff₀ (ha e)).mp (min_le_right _ _)
  have hu : μ e ≤ cap e := hμ.2 e
  exact (step e (-t) (by linarith) (by linarith)).not_gt
    (mul_pos_of_neg_of_neg (neg_neg_of_pos ht) (by rw [neg_mul]; linarith))

/-- Every unrestricted maximizer has the certificate, not just the one
selected by compactness. In particular all maximizers have the same weights. -/
theorem optimal_of_isMax (hne : ∀ e, (edge e).Nonempty) (hα : ∀ j, 0 < α j)
    (hμ : 0 ≤ μ) (hm : ∀ ν, 0 ≤ ν → objective edge α ν ≤ objective edge α μ) :
    Optimal edge α μ := by
  obtain ⟨ν, hν⟩ := exists_optimal edge hne hα
  have heq : cost α (weight edge α ν) = objective edge α μ := by
    apply le_antisymm _ (weak_duality hα hμ hν.cover)
    rw [hν.cost_eq_mass hα, ← hν.objective_eq_mass]
    exact hm ν hν.nonneg
  have hw := eq_weight_of_gap_zero hα hμ hν.cover heq
  have hcov := hν.cover
  rw [hw] at hcov heq
  refine ⟨hμ, hcov, ?_⟩
  have hs (e : E) (_ : e ∈ univ) :
      0 ≤ μ e * ((∑ j ∈ edge e, weight edge α μ j) - 1) :=
    mul_nonneg (hμ e) (sub_nonneg.mpr (hcov.2 e))
  have hz : ∑ e, μ e * ((∑ j ∈ edge e, weight edge α μ j) - 1) = 0 := by
    have hg := gap edge hα μ (weight edge α μ)
    rw [sub_self, heq, sub_self] at hg
    simp [cost] at hg
    exact hg
  intro e he
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg hs).mp hz e (mem_univ e))).resolve_left he.ne')

/-- Strong duality with both extrema attained, including the empty edge family. -/
theorem exists_duality (edge : E → Finset V) (hne : ∀ e, (edge e).Nonempty)
    (hα : ∀ j, 0 < α j) :
    ∃ μ : E → ℝ, 0 ≤ μ ∧ Covers edge (weight edge α μ) ∧
      (∀ e, 0 < μ e → ∑ j ∈ edge e, weight edge α μ j = 1) ∧
      objective edge α μ = ∑ e, μ e ∧ cost α (weight edge α μ) = ∑ e, μ e ∧
      (∀ ν, 0 ≤ ν → objective edge α ν ≤ objective edge α μ) ∧
      ∀ w, Covers edge w → cost α (weight edge α μ) ≤ cost α w := by
  obtain ⟨μ, h⟩ := exists_optimal edge hne hα
  exact ⟨μ, h.nonneg, h.cover, h.tight, h.objective_eq_mass, h.cost_eq_mass hα,
    fun _ => h.isMax hα, fun _ => h.isMin hα⟩

/-- On an empty support the zero masses already give a zero-cost cover. -/
theorem empty_optimal [IsEmpty E] (edge : E → Finset V) (α : V → ℝ) :
    Optimal edge α 0 ∧ objective edge α 0 = 0 ∧ cost α (weight edge α 0) = 0 := by
  have hw : weight edge α 0 = 0 := by ext j; simp [weight, marginal]
  refine ⟨⟨le_rfl, ⟨hw.ge, fun e => isEmptyElim e⟩, fun e => isEmptyElim e⟩, ?_, ?_⟩
  · simp [objective, energy, marginal]
  · simp [hw, cost]

end SliceCore.CoverEnergy

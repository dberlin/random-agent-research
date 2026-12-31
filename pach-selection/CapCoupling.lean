module

public import CapCells
public import PachCoupledVolume

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset WithLp OrthantWitness ProbabilityTheory
variable {k n : ℕ} {α : Type} [Fintype α]
local notation "E" => PachPoint k
local notation "F" => PachPoint (k+1)

def empiricalWeight (n : ℕ) (_ : Fin n) : ℝ := (n:ℝ)⁻¹

def rows (x : Fin n → E) (i : Fin n) : Fin (k+1) → ℝ := (direction (x i)).val.ofLp

lemma empirical_total (hn : 0 < n) : ∑ i, empiricalWeight n i = 1 := by
  rw [show empiricalWeight n = fun _ => (n:ℝ)⁻¹ from rfl,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]

namespace Partition
variable (P : Partition k α) {μ : Measure (PachPoint k)} [IsProbabilityMeasure μ]

/-- A fiber can be used repeatedly; the sample allocation is what
    controls total charge to the underlying law. -/
def push (μ : Measure E) (a : α) : Measure (Sphere (k+1)) :=
  (ProbabilityTheory.cond μ (P.piece a)).map direction

omit [Fintype α] in
lemma push_prob {a : α} (h : 0 < P.weight μ a) : IsProbabilityMeasure (P.push μ a) :=
  (Measure.isProbabilityMeasure_map_iff continuous_direction.measurable.aemeasurable).mpr
    (cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp h).1.ne')

omit [Fintype α] [IsProbabilityMeasure μ] in
lemma push_le (a : α) {S : Set (Sphere (k+1))} (hs : MeasurableSet S) :
    P.weight μ a * (P.push μ a).real S ≤ μ.real (P.piece a ∩ direction ⁻¹' S) := by
  by_cases hz : P.weight μ a = 0
  · rw [hz,zero_mul]; exact measureReal_nonneg
  rw [push,Measure.real,Measure.map_apply continuous_direction.measurable hs,
    cond_apply (show MeasurableSet (P.piece a) from P.measurable a),ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  exact (mul_inv_cancel_left₀ hz _).le

omit [Fintype α] [IsProbabilityMeasure μ] in
lemma push_close {K : Set E} (hK : μ Kᶜ = 0) {x : E} (hx : x ∈ K) {η : ℝ}
    (near : ∀ y ∈ K, ∀ z ∈ K, P.tag y = P.tag z → dist (direction y).val (direction z).val ≤ η) :
    ∀ᵐ v ∂(P.push μ (P.tag x)), dist v.val (direction x).val ≤ η := by
  rw [push,ae_map_iff continuous_direction.measurable.aemeasurable
    (isClosed_le (by fun_prop) continuous_const).measurableSet]
  have a : ∀ᵐ y ∂μ, y ∈ K := ae_iff.mpr hK
  have b : ∀ᵐ y ∂(ProbabilityTheory.cond μ (P.piece (P.tag x))), y ∈ K :=
    Measure.ae_smul_measure (ae_restrict_of_ae a) ((μ (P.piece (P.tag x)))⁻¹)
  filter_upwards [b,ae_cond_mem (P.measurable (P.tag x))] with y hy ht
  exact near y hy x hx ht

end Partition

/-- Every occurrence gets its own conditional probability measure.
    The combined density is at most six even though the discrete
    empirical measure itself is singular. -/
theorem coupling (hk : 63 ≤ k) (P : Partition k α) (A : Allocation (P.weight (color hk).μ) n)
    {K : Set E} (hK : (color hk).μ Kᶜ = 0) {η : ℝ}
    (near : ∀ y ∈ K, ∀ z ∈ K, P.tag y = P.tag z → dist (direction y).val (direction z).val ≤ η)
    (x : Fin n → E) (hx : ∀ i, x i ∈ K ∧ P.tag (x i) = A.cell i)
    (hn : 0 < n) (hn' : Fintype.card α ≤ n) :
    Nonempty (Coupling (empiricalWeight n) (rows x) 6 η) := by
  let μ := (color hk).μ
  refine ⟨⟨fun i => P.push μ (A.cell i),fun i => P.push_prob (A.pos i),?_,?_⟩⟩
  · intro i
    rw [← (hx i).2]
    exact (P.push_close hK (hx i).1 near).mono fun _ h => Or.inl h
  intro S hs
  let f := fun a => (P.push μ a).real S
  have hsum : (∑ a, P.weight μ a*f a) ≤ 3*sphericalMass S := by
    refine (sum_le_sum (s:=univ) fun a _ => P.push_le (μ:=μ) a hs).trans ?_
    rw [P.aggregate μ (continuous_direction.measurable hs)]
    exact density hk S hs
  have hle : (Fintype.card α:ℝ) ≤ n := by exact_mod_cast hn'
  have pos : 0 < (n:ℝ) := by positivity
  change (∑ i, (n:ℝ)⁻¹ * f (A.cell i)) ≤ _
  rw [← mul_sum,inv_mul_le_iff₀ pos]
  refine (A.charge f (fun _ => measureReal_nonneg)).trans ?_
  have h := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ n + (Fintype.card α:ℝ) by positivity)
  have nn : 0 ≤ sphericalMass S := div_nonneg measureReal_nonneg measureReal_nonneg
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hle nn])

end PachSelection.LiftBound.Cap

module

public import PachScaling

/-! The compact configuration domain and continuous determinant weights in §4.1. -/

@[expose] public section

open Matrix Finset

namespace PachSelection

variable {ι : Type*} [Fintype ι] {κ : ι → Type*}

private theorem frameRow_unit_of_image_ne_zero {T : Matrix ι ι ℝ} {v : ι → ℝ}
    (hv : v ᵥ* T ≠ 0) : frameRow T v ⬝ᵥ frameRow T v = 1 := by
  have hp : 0 < (v ᵥ* T) ⬝ᵥ (v ᵥ* T) :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun he => hv (dotProduct_self_eq_zero.mp he.symm))
  rw [frameRow, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

variable [DecidableEq ι] {V X : ∀ i, κ i → ι → ℝ}

theorem isCompact_closure_frameOrbit (V : ∀ i, κ i → ι → ℝ) :
    IsCompact (closure (frameOrbit V)) := by
  have hc : IsCompact {Y : ∀ i, κ i → ι → ℝ | ∀ i j k, Y i j k ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
      isCompact_pi_infinite fun k => isCompact_Icc
  apply hc.closure_of_subset
  rintro _ ⟨T, _, rfl⟩ i j k
  change frameRow T (V i j) k ∈ Set.Icc (-1 : ℝ) 1
  by_cases hz : V i j ᵥ* T = 0
  · simp [frameRow, hz]
  have h := frameRow_unit_of_image_ne_zero hz
  let y := frameRow T (V i j)
  have hk : y k * y k ≤ 1 := calc
    _ ≤ y ⬝ᵥ y := single_le_sum (f := fun l => y l * y l)
      (fun l _ => mul_self_nonneg _) (mem_univ k)
    _ = 1 := h
  change -1 ≤ y k ∧ y k ≤ 1
  constructor <;> nlinarith

theorem unit_of_mem_closure_frameOrbit (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hX : X ∈ closure (frameOrbit V)) : ∀ i j, X i j ⬝ᵥ X i j = 1 := by
  intro i j
  have hc : Continuous (fun Y : ∀ i, κ i → ι → ℝ => Y i j) := by fun_prop
  refine closure_minimal (s := frameOrbit V) ?_
    (isClosed_eq (hc.dotProduct hc) (continuous_const (y := (1 : ℝ)))) hX
  rintro _ ⟨T, hu, rfl⟩
  apply frameRow_unit_of_image_ne_zero
  intro hz
  have hv : V i j = 0 := vecMul_injective_of_isUnit hu (hz.trans (zero_vecMul T).symm)
  simpa [hv] using hV i j

theorem self_mem_frameOrbit (hV : ∀ i j, V i j ⬝ᵥ V i j = 1) : V ∈ frameOrbit V := by
  refine ⟨1, isUnit_one, ?_⟩
  funext i j
  simp [frameAction, frameRow, hV]

theorem continuous_frameWeight :
    Continuous (fun z : (∀ i, κ i → ι → ℝ) × (∀ i, κ i → ℝ) => frameWeight z.2 z.1) := by
  refine continuous_pi fun J => ?_
  have hc : Continuous (fun z : (∀ i, κ i → ι → ℝ) × (∀ i, κ i → ℝ) =>
      Matrix.of fun i => z.1 i (J i)) := by
    apply continuous_matrix
    intro i k
    simp only [Matrix.of_apply]
    fun_prop
  unfold frameWeight
  exact Continuous.mul (by fun_prop) (hc.matrix_det.pow 2)

end PachSelection

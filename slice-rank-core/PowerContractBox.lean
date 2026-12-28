module

public import PowerContractTest
public import PowerContractHalf

/-! Choose the core in a maximizing test and return it in the original
alphabets. The same maximum bounds every enlarged and reference test. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset PivotSchedule

variable {I L F : Type*} [Fintype I] [Nonempty I] [Field F] {X : I → Type*}
  [∀ i, Fintype (X i)] {s a χ : ℝ} {R : I → I → Prop} {label : ∀ i, X i → L}

theorem maximizing_core (ha : 1 ≤ a) (hc : 1 ≤ χ) (R : I → I → Prop) (label : ∀ i, X i → L)
    (T : (∀ i, X i) → F) :
    let s := 1+1/a
    let A := testMaximum s R label T
    let b := ⌊8*a^2*(2*Fintype.card I : ℝ)^s*χ*A⌋₊
    ∃ C : ∀ i, Finset (X i), Admissible R label C ∧ (∀ i, (C i).card ≤ b) ∧
      (1-colourTolerance s χ)*A ≤ boxEnergy s T C := by
  let S := (maximizing_test (1+1/a) R label T).choose
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  obtain ⟨D,size,price⟩ := (colour_core ha hc (box T S)).finsets hs (fun _ => zero_lt_one)
  refine ⟨flatten D,admissible_subset (maximizing_test _ R label T).choose_spec.1 (flatten_sub D),
    fun i => ?_,?_⟩
  · rw [flatten_size,size]
    exact min_le_left _ _
  · rw [box_flatten hs]
    exact price

#check maximizing_core
#print axioms maximizing_core
end SliceCore.TensorTransport.Power

module

public import DepthBias

@[expose] public section
namespace Multi.DepthLadder
open Finset Multi.ParityEdges Classical

private theorem mismatch (a : Cube 4) (i : Fin 4) :
    Gate (switches 4) 8 0 (fun x => x i ≠ a i) := by
  cases h : a i
  · simp only [Bool.not_eq_false]
    exact Gate.pos (a := switches 4) (w := 8) (d := 0) i
  · exact .neg i

/-- One width-four clause for each of the eight odd strings. -/
theorem four_even : Gate (switches 4) 8 2 (fun x => parity x = false) := by
  have count : Fintype.card (side 4 true) = 8 := by
    rw [Fintype.card_coe,side_card (by decide : 0 < 4)]
    decide
  let e := (Fintype.equivFinOfCardEq count).symm
  let clause (j : Fin 8) (x : Cube 4) := ∃ i, x i ≠ (e j).val i
  have all (j : Fin 8) : Gate (switches 4) 8 1 (clause j) :=
    .disj (by decide : 4 ≤ 8) (f := fun i (x : Cube 4) => x i ≠ (e j).val i) (mismatch (e j).val)
  have eq : (fun x : Cube 4 => parity x = false) = (fun x => ∀ j, clause j x) := by
    funext x
    apply propext
    constructor
    · intro even j
      by_contra h
      have same : x = (e j).val := funext fun i => not_not.mp fun ne => h ⟨i,ne⟩
      have odd := (mem_filter.mp (e j).property).2
      rw [← same,even] at odd
      contradiction
    · intro h
      cases hx : parity x with
      | false => rfl
      | true =>
        obtain ⟨j,hj⟩ := e.surjective ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
        obtain ⟨i,bad⟩ := h j
        exact (bad (by rw [hj])).elim
  rw [eq]
  exact .conj le_rfl all

/-- No coefficient-one estimate strictly below one can hold for all b,
    even if only positive constant decay in the exponent is requested. -/
theorem prefactor_needed {δ : ℝ} (hδ : δ < 1) : ¬ ParityEstimate 4 8 2 δ := by
  intro bound
  have h := bound _ four_even
  have event (d : DecidablePred (fun x : Cube 4 => parity x = false)) :
      @Finset.filter _ (fun x : Cube 4 => parity x = false) d univ = side 4 false := by
    ext x; simp [side]
  rw [event] at h
  have disj : side 4 true ∩ side 4 false = ∅ := by
    ext x; cases hx : parity x <;> simp [side,hx]
  norm_num [prob,disj,side_card (by decide : 0 < 4)] at h
  exact hδ.not_ge h

end Multi.DepthLadder

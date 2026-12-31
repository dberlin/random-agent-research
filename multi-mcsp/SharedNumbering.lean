module

public import SharedFinite

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.TwistedLadder Multi.AdjacentReversal.Histogram
open Multi.AdjacentReversal (colour)
open Finset Classical

private theorem grid_count (r : ℕ) (η : Bool) (c : Fin 4) :
    #{v : AdjacentReversal.Vertex r η | colour v = c} =
      r + (if η then (if c = 0 ∨ c = 3 then 1 else 2) else 0) := by
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have base (i : Fin r) : (∑ j : Fin 4, if colour (r := r) (η := η) (.inl (i,j)) = c then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single c]
    · simp [colour]
    · intro j _ ne
      simp [colour,ne]
    · simp
  simp only [base,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  congr 1
  cases η
  · simp
  · fin_cases c <;> simp [Fin.sum_univ_succ,colour]

/-- The same label array works for every switch setting. The numbering
    preserves the four colours, including the exceptional six vertices. -/
theorem numbering_exists (P : Params) :
    ∃ e : Vertex P ≃ Named P.n, ∀ u, colour (e u) = color P u := by
  have extra : probeExtra P.n = decide (P.eta = 1) := by
    have := P.heta
    unfold probeExtra Params.n
    apply decide_eq_decide.mpr
    omega
  have rows : probeRows P.n = P.r := by
    have := P.heta
    unfold probeRows
    rw [extra]
    unfold Params.n
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  have fibers (c : Fin 4) : Fintype.card {u // color P u = c} =
      Fintype.card {w : Named P.n // colour w = c} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,
      (twistedLadder_proper_coloring P (fun _ => false)).2 c,grid_count,rows,extra]
    have := P.heta
    fin_cases c <;> simp [colorCount] <;> split <;> omega
  let e := fun c => Fintype.equivOfCardEq (fibers c)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

end Multi.OracleReplay

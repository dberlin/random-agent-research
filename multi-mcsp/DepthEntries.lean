module
public import ReductionRows

@[expose] public section
noncomputable section
namespace Multi.ReductionRows
open Classical Multi.TwistedLadder Multi.ParityEdges Multi.DepthLadder Multi.LadderConsequences

variable {m u v w d : ℕ} {P : Params}

/-- Pull an arbitrary circuit on ordered matrix entries back along the
actual labelled ladder. Neither the depth nor the fan-in cap increases. -/
theorem gate_matrix (order : Fin m → Vertex P × Vertex P) {f : Cube m → Prop}
    (h : Gate (switches m) w d f) :
    Gate (edges P) w d (fun x => f (matrix P order x)) := by
  induction h with
  | const p => exact .const p
  | pos i =>
    simp only [switches,matrix,decide_eq_true_eq]
    exact .pos (order i)
  | neg i =>
    simp only [switches,matrix,decide_eq_true_eq]
    exact .neg (order i)
  | conj cap _ ih => exact .conj cap ih
  | disj cap _ ih => exact .disj cap ih

/-- As for adaptive tests there is no circuit for an equality test among
the assumptions: only the individual scalar rows and budget outputs. -/
structure Entries (P : Params) (out : Cube P.b → Answer u v) (w d : ℕ) : Prop where
  table : ∀ g X, Gate (edges P) w d (fun x => (out x).1 g X)
  budget : ∀ i, Gate (edges P) w d (fun x => (out x).2 i = true)

theorem Entries.bit {out : Cube P.b → Answer u v} (h : Entries P out w d)
    (hu : 1 ≤ u) (i : Fin (2^u+v)) : Gate (edges P) w d (fun x => word hu v (out x) i = true) := by
  let e := Fintype.equivFinOfCardEq (α := (Bool × Finset (Fin (u-1))) ⊕ Fin v)
    (n := 2^u + v) (by rw [Fintype.card_sum,card_row_eq _ hu,Fintype.card_fin])
  change Gate _ _ _ (fun x => Sum.elim
    (fun z : Bool × Finset (Fin (u-1)) => decide ((out x).1 z.1 z.2))
    (out x).2 (e.symm i) = true)
  cases e.symm i with
  | inl a => simpa only [Sum.elim_inl,decide_eq_true_eq] using h.table a.1 a.2
  | inr j => exact h.budget j

end Multi.ReductionRows

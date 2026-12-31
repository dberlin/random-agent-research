module

public import SharedTrees
public import LadderFraction

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.QueryTail Multi.TwistedLadder Multi.LadderConsequences
open Multi.LadderRounding Multi.DepthLadder Classical Finset

variable {D : Type} [Fintype D] {P : Params} {u v a p s t : ℕ}
  (gen : Generator D (Fin (u-1)) a p) (labels : Vertex P → Finset D)
  (budgets : Fin v → EdgeORTree P p) (decode : (Fin v → Bool) → ℕ)

/-- The scalar rows all come from one circuit. As in the variable-budget
    extension, the budget rows need satisfy only the query bound. -/
def answers (x : Cube P.b) : Answer u v :=
  (gen.out (ladder P labels x),fun i => evalEdgeORTree P (budgets i) x)

theorem answer_trees (hu : 1 ≤ u) :
    ∃ ts : List (QueryTree P.b p), ∀ x,
      ts.map (fun q => evalTree q x) = encodeScalarOutput hu v (answers gen labels budgets x) := by
  choose tree eq using gen.tree labels
  let e := (Fintype.equivFinOfCardEq (card_row_eq u hu)).symm
  let table := List.ofFn (fun i => tree (e i).1 (e i).2)
  refine ⟨(table ++ List.ofFn budgets).map (compileEdgeORTree P),fun x => ?_⟩
  have scalar (g X) : evalEdgeORTree P (tree g X) x =
      decide ((answers gen labels budgets x).1 g X) :=
    (eq g X x).trans (decide_eq_decide.mpr Iff.rfl)
  have budget (i) : evalEdgeORTree P (budgets i) x = (answers gen labels budgets x).2 i := rfl
  simp only [Function.comp_def,evalTree_compileEdgeORTree,List.map_append,table,
    List.map_ofFn,scalar,budget,e,encodeScalarOutput]

/-- The scalar circuit has no row-tree premise: all of its queries are
    derived from the actual shared wiring, including masked calls. -/
theorem generator_mass (hp : 1 ≤ p) (pb : p ≤ P.b) (hu : 1 ≤ u)
    (ht : 2 ≤ t) (ut : u ≤ t) (vt : v ≤ t) (bt : P.b ≤ 2^t) (st : s < 2^t)
    (scale : 256*p*t*(s+1) ≤ P.b)
    (correct : ∀ x, Fits {gen.out (ladder P labels x)}
        (decode fun i => evalEdgeORTree P (budgets i) x) ↔
      ∃ S, IsVertexCover P x S ∧ S.card ≤ P.n/2+P.d) :
    0 < prob false (expensive (answers gen labels budgets) decode s) := by
  obtain ⟨ts,trees⟩ := answer_trees gen labels budgets hu
  exact (by norm_num : (0:ℝ) < 1/2).trans_le
    (positive_band hp pb hu (answers gen labels budgets) decode ts trees
      (fun x => (correct x).trans (twistedLadder_vertex_cover P x).2.2) ht ut vt bt st scale)

end Multi.OracleReplay

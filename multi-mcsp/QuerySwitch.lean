module

public import SharedGraph
public import QueryBlocks

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder Multi.QueryTail Classical Finset
open Multi.AdjacentReversal (colour edgeOr label label_sep2 edgeOr_pair_test ValidCells Grid)
open Multi.AdjacentReversal.Histogram (probeExp)

variable {P : Params} (e : Vertex P ≃ Named P.n)

private theorem crosses (i : Fin P.b) (x : Cube P.b) :
    twistedLadder P x (.rung i false) (.rung (nextRung P i) true) ↔ x i = true := by
  constructor
  · rintro (⟨k,s,⟨h,t⟩|⟨h,t⟩⟩ | ⟨k,s,_,h,t⟩ | path | ⟨_,h,_⟩)
    · obtain ⟨rfl,rfl⟩ := Vertex.rung.inj h
      simpa using (Vertex.rung.inj t).2.symm
    · have back : i = nextRung P (nextRung P i) := by
        rw [(Vertex.rung.inj h).1]; exact (Vertex.rung.inj t).1
      have eq := congrArg (prevRung P) back
      rw [prevRung_nextRung] at eq
      exact (nextRung_ne_prevRung P i eq.symm).elim
    · exact (nextRung_ne_self P i ((Vertex.rung.inj t).1.trans (Vertex.rung.inj h).1.symm)).elim
    · simp [pathAdj] at path
    · cases h
  · intro bit
    exact .inl ⟨i,false,.inl ⟨rfl,by simp [bit]⟩⟩

private theorem pair_iff (u v : Vertex P) (x : Cube P.b) :
    ({e u,e v} : Finset _) ∈ concrete e x ↔ twistedLadder P x u v := by
  rw [concrete_mem]
  refine ⟨?_,fun h => ⟨u,v,h,rfl⟩⟩
  rintro ⟨a,b,h,eq⟩
  have left : e a ∈ ({e u,e v} : Finset _) := eq ▸ (by simp : e a ∈ ({e a,e b} : Finset _))
  have right : e b ∈ ({e u,e v} : Finset _) := eq ▸ (by simp : e b ∈ ({e a,e b} : Finset _))
  simp only [mem_insert,mem_singleton,e.injective.eq_iff] at left right
  obtain ⟨irr,symm,_⟩ := twistedLadder_simple_cubic P x
  rcases left with rfl|rfl <;> rcases right with rfl|rfl
  · exact (irr _ h).elim
  · exact h
  · exact symm _ _ h
  · exact (irr _ h).elim

-- Keep the union and subset tests at the generic oracle alphabet, just
-- as in edgeOr_pair_test and concrete_oracle.
private def pair_row {D : Type} (A B : Finset D) := A ∪ B

private theorem read_row {D : Type} (S : Named P.n → Finset D) (R : Finset D)
    (i : Fin P.b) (read : ∀ x, edgeOr S (concrete e x) true R ↔ x i = true) :
    ∃ U, ∀ x, edgeOR P x true U = x i := by
  refine ⟨fun u => decide (S (e u) ⊆ R),fun x => Bool.eq_iff_iff.mpr ?_⟩
  have spec := read x
  rw [concrete_oracle] at spec
  exact spec

/-- Each positive literal in the block construction is one fixed pair test
    on the labelled graph. Its query row is independent of the switch input. -/
theorem switch_pair (colors : ∀ w, colour (e w) = color P w)
    {cell : Named P.n → Grid (probeExp P.n)} (valid : ValidCells cell) (i : Fin P.b) :
    ∃ R, ∀ x : Cube P.b, edgeOr (label cell) (concrete e x) true R ↔ x i = true := by
  let u : Vertex P := .rung i false
  let v : Vertex P := .rung (nextRung P i) true
  have ne : colour (e u) ≠ colour (e v) := by
    rw [colors,colors]
    exact (twistedLadder_proper_coloring P (fun _ => true)).1 _ _
      ((crosses i (fun _ => true)).mpr rfl)
  refine ⟨pair_row (label cell (e u)) (label cell (e v)),fun x => ?_⟩
  exact (edgeOr_pair_test (label_sep2 valid) (concrete_basic e x colors).1 ne).trans
    ((pair_iff e u v x).trans (crosses i x))

/-- The upper example is realizable using only edge-OR queries on the
    actual ladder labels. No dependence of the port assignment on x. -/
theorem single_realized (colors : ∀ w, colour (e w) = color P w)
    {cell : Named P.n → Grid (probeExp P.n)} (valid : ValidCells cell)
    {p : ℕ} {t : QueryTree P.b p} (one : Singles t) :
    ∃ r : EdgeORTree P p, ∀ x, evalEdgeORTree P r x = evalTree t x := by
  induction one with
  | leaf w => exact ⟨.leaf w,fun _ => rfl⟩
  | idle _ ih =>
    obtain ⟨r,eq⟩ := ih false
    exact ⟨.branch false (fun _ => false) (fun _ => r),eq⟩
  | ask i _ ih =>
    choose sub eq using ih
    obtain ⟨R,read⟩ := switch_pair e colors valid i
    obtain ⟨U,answer⟩ := read_row e (label cell) R i read
    refine ⟨.branch true U sub,fun x => ?_⟩
    rw [evalEdgeORTree,answer,eq,evalTree]
    simp [evalQuery]

end Multi.OracleReplay

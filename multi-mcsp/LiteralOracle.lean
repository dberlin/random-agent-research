module

public import LiteralRows
public import SharedDomain

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.TwistedLadder Multi.AdjacentReversal.Histogram Multi.ParityEdges Multi.QueryTail
open Multi.AdjacentReversal (colour label Grid edgeOr)
open Multi.DepthLadder Multi.LadderRounding Finset Classical

/-- Only one colour-compatible ladder restriction is needed. Budget rows
    are arbitrary adaptive ORs, not necessarily induced edge tests. No
    restriction is imposed on how the budget is determined off the ladder
    except for its total range and correctness. -/
structure LiteralReduction (P : Params) (cell : Named P.n → Grid (probeExp P.n))
    (u v a p span : ℕ) where
  gates : ℕ
  probes : ℕ
  gate_le : gates ≤ a
  probe_le : probes ≤ p
  gen : Generator (Data P.n) (Fin (u-1)) gates probes
  bits : Input P → Fin v → Bool
  decode : (Fin v → Bool) → ℕ
  numbering : Vertex P ≃ Named P.n
  colors : ∀ w, colour (numbering w) = color P w
  queries : ∀ i, ∃ t : QueryTree P.b p, ∀ x, evalTree t x = bits (concrete numbering x) i
  range : ∀ G H, Domain P G → Domain P H → decode (bits G) ≤ decode (bits H) + span
  exactness : ∀ G, Domain P G → (Fits {gen.out (edgeOr (label cell) G)} (decode (bits G)) ↔
    ∃ C, Cover G C ∧ C.card ≤ P.n/2+P.d)

variable {P : Params} {u v a p span t s : ℕ} {cell : Named P.n → Grid (probeExp P.n)}

/-- Existing induced-edge budgets are a subcase, including common budgets. -/
theorem Reduction.literal (r : Reduction P cell u v a p span) :
    Nonempty (LiteralReduction P cell u v a p span) := by
  obtain ⟨e,h⟩ := numbering_exists P
  refine ⟨⟨r.gates,r.probes,r.gate_le,r.probe_le,r.gen,r.bits,r.decode,e,h,?_,r.range,r.exactness⟩⟩
  intro i
  obtain ⟨t,eq⟩ := r.queries e h i
  exact ⟨compileEdgeORTree P t,fun x => (evalTree_compileEdgeORTree P t x).trans (eq x)⟩

namespace LiteralReduction
variable (r : LiteralReduction P cell u v a p span)

def output (x : Cube P.b) : Answer u v :=
  (r.gen.out (edgeOr (label cell) (concrete r.numbering x)),r.bits (concrete r.numbering x))

theorem domain (x : Cube P.b) : Domain P (concrete r.numbering x) := by
  obtain ⟨simple,connected,proper⟩ := concrete_basic r.numbering x r.colors
  exact ⟨simple,connected,proper,concrete_degree r.numbering x⟩

theorem mass (hp : 1 ≤ p) (pb : p ≤ P.b) (hu : 1 ≤ u) (ht : 2 ≤ t)
    (ut : u ≤ t) (vt : v ≤ t) (bt : P.b ≤ 2^t) (st : s < 2^t) (scale : 256*p*t*(s+1) ≤ P.b) :
    0 < prob false (expensive r.output r.decode s) := by
  obtain ⟨gen,eq⟩ := r.gen.pad r.gate_le r.probe_le
  have table (g X) : ∃ q : QueryTree P.b p, ∀ x, evalTree q x = decide ((r.output x).1 g X) := by
    obtain ⟨q,hq⟩ := gen.tree (label cell ∘ r.numbering) g X
    refine ⟨compileEdgeORTree P q,fun x => ?_⟩
    rw [evalTree_compileEdgeORTree,hq,row,eq,output,concrete_oracle]
  obtain ⟨ts,trees⟩ := Literal.encode hu r.output table r.queries
  have ok (x) : Fits {(r.output x).1} (r.decode (r.output x).2) ↔ parity x = false := by
    rw [output,r.exactness _ (r.domain x),concrete_cover]
    exact (twistedLadder_vertex_cover P x).2.2
  exact (by norm_num : (0:ℝ) < 1/2).trans_le
    (positive_band hp pb hu r.output r.decode ts trees ok ht ut vt bt st scale)

end LiteralReduction
end Multi.OracleReplay

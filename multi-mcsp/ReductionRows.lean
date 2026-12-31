module
public import LiteralRows
public import LadderUniversal

@[expose] public section
noncomputable section
namespace Multi.ReductionRows
open Classical Filter Multi.TwistedLadder Multi.ParityEdges Multi.DepthLadder
open Multi.LadderRounding Multi.LadderConsequences Multi.QueryTail

private theorem literal {b : ℕ} {f : Cube b → Prop} (h : Gate (switches b) 0 0 f) :
    ∃ a : Bool ⊕ (Fin b × Bool), ∀ x, Literal.holds x a = decide (f x) := by
  cases h with
  | const p => exact ⟨.inl (decide p),fun _ => rfl⟩
  | pos i =>
    refine ⟨.inr (i,true),fun x => ?_⟩
    cases e : x i <;> simp [Literal.holds,switches,e]
  | neg i =>
    refine ⟨.inr (i,false),fun x => ?_⟩
    cases e : x i <;> simp [Literal.holds,switches,e]

/-- Ordered adjacency entries, allowing both orientations, repetitions,
diagonal entries, and any fixed labelling independent of the switches. -/
def matrix (P : Params) {m : ℕ} (order : Fin m → Vertex P × Vertex P) (x : Cube P.b) : Cube m :=
  fun i => decide (edges P (order i) x)

/-- Restriction to the actual graphs consumes no additional queries.
The procedure need only be correct on the promised matrices. -/
theorem restrict (P : Params) {m p : ℕ} (order : Fin m → Vertex P × Vertex P)
    {f : Cube m → Bool} {y : Cube P.b → Bool} (h : Literal.Computes m p f)
    (ok : ∀ x, f (matrix P order x) = y x) : Literal.Computes P.b p y := by
  choose σ hs using fun i => literal (edge_gate P 0 (order i) 0)
  have eq : (fun x => f (fun i => Literal.holds x (σ i))) = y := by
    funext x
    exact (congrArg f (funext fun i => hs i x)).trans (ok x)
  exact eq ▸ h.restrict σ

/-- Independent scalar entries and budget bits; the order of witnesses
is never supplied by the reduction. A common budget uses `v = 0`. -/
structure Adaptive {b u v : ℕ} (out : Cube b → Answer u v) (p : ℕ) : Prop where
  arity : 1 ≤ u
  table : ∀ g X, Literal.Computes b p (fun x => decide ((out x).1 g X))
  budget : ∀ i, Literal.Computes b p (fun x => (out x).2 i)

theorem Adaptive.ordered {b u v p : ℕ} {out : Cube b → Answer u v} (h : Adaptive out p) :
    ∃ (hu : 1 ≤ u) (ts : List (QueryTree b p)), ∀ x,
      ts.map (fun q => evalTree q x) = encodeScalarOutput hu v (out x) :=
  ⟨h.arity,Literal.encode h.arity out (fun g X => (h.table g X).tree) (fun i => (h.budget i).tree)⟩

def Exact (P : Params) {u v : ℕ} (out : Cube P.b → Answer u v)
    (decode : (Fin v → Bool) → ℕ) : Prop := ∀ x,
  Fits {(out x).1} (decode (out x).2) ↔ ∃ S, IsVertexCover P x S ∧ S.card ≤ P.n / 2 + P.d

theorem Exact.parity_test {P : Params} {u v : ℕ} {out : Cube P.b → Answer u v}
    {decode : (Fin v → Bool) → ℕ} (h : Exact P out decode) (x : Cube P.b) :
    Fits {(out x).1} (decode (out x).2) ↔ parity x = false :=
  (h x).trans (twistedLadder_vertex_cover P x).2.2

end Multi.ReductionRows

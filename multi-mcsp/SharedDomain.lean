module

public import SharedPadding
public import SharedGraph

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.TwistedLadder Multi.AdjacentReversal.Histogram Classical Finset
open Multi.AdjacentReversal (colour Proper label Grid edgeOr)

abbrev Input (P : Params) := Finset (Finset (Named P.n))

def Domain (P : Params) (G : Input P) :=
  Graph G ∧ Prism.Connected G ∧ Proper G ∧ ∀ w, #{B ∈ G | w ∈ B} = 3

variable {P : Params} {u v a p span : ℕ} {cell : Named P.n → Grid (probeExp P.n)}

/-- One generator and one graph-dependent budget for the entire domain.
    Only the budget bits carry a query condition, and only on the ladders.
    The diameter is charged across all graphs, not merely the ladders. -/
structure Reduction (P : Params) (cell : Named P.n → Grid (probeExp P.n))
    (u v a p span : ℕ) where
  gates : ℕ
  probes : ℕ
  gate_le : gates ≤ a
  probe_le : probes ≤ p
  gen : Generator (Data P.n) (Fin (u-1)) gates probes
  bits : Input P → Fin v → Bool
  decode : (Fin v → Bool) → ℕ
  queries : ∀ e : Vertex P ≃ Named P.n, (∀ w, colour (e w) = color P w) →
    ∀ i, ∃ t : EdgeORTree P p, ∀ x, evalEdgeORTree P t x = bits (concrete e x) i
  range : ∀ G H, Domain P G → Domain P H → decode (bits G) ≤ decode (bits H) + span
  exactness : ∀ G, Domain P G → (Fits {gen.out (edgeOr (label cell) G)} (decode (bits G)) ↔
    ∃ C, Cover G C ∧ C.card ≤ P.n/2+P.d)

/-- Demand just an ordinary scalar generator and one natural number,
    without a decoder or query condition, in the common-budget case. -/
structure Common (P : Params) (cell : Named P.n → Grid (probeExp P.n)) (u a p : ℕ) where
  gates : ℕ
  probes : ℕ
  gate_le : gates ≤ a
  probe_le : probes ≤ p
  gen : Generator (Data P.n) (Fin (u-1)) gates probes
  budget : ℕ
  exactness : ∀ G, Domain P G → (Fits {gen.out (edgeOr (label cell) G)} budget ↔
    ∃ C, Cover G C ∧ C.card ≤ P.n/2+P.d)

def Common.reduction (h : Common P cell u a p) : Reduction P cell u 0 a p 0 where
  gates := h.gates
  probes := h.probes
  gate_le := h.gate_le
  probe_le := h.probe_le
  gen := h.gen
  bits := fun _ => Fin.elim0
  decode := fun _ => h.budget
  queries := fun _ _ i => Fin.elim0 i
  range := fun _ _ _ _ => le_rfl
  exactness := h.exactness

theorem Reduction.tests (h : Reduction P cell u v a p span) {G : Input P}
    (no : Rejected P G) : Nonempty (SeparatesAt P cell G u v a p span) := by
  obtain ⟨e,colors⟩ := numbering_exists P
  obtain ⟨gen,out⟩ := h.gen.pad h.gate_le h.probe_le
  choose ts eq using h.queries e colors
  have ladderOk (x) : Domain P (concrete e x) := by
    obtain ⟨simple,connected,proper⟩ := concrete_basic e x colors
    exact ⟨simple,connected,proper,concrete_degree e x⟩
  have value (x) : (fun i => evalEdgeORTree P (ts i) x) = h.bits (concrete e x) :=
    funext fun i => eq i x
  obtain ⟨simple,connected,proper,cubic,_,cover⟩ := no
  have ok : Domain P G := ⟨simple,connected,proper,cubic⟩
  refine ⟨⟨e,gen,ts,h.decode,h.decode (h.bits G),?_,?_,?_⟩⟩
  · intro x; rw [value]; exact h.range _ _ (ladderOk x) ok
  · intro x
    rw [value,out,← concrete_oracle e x,h.exactness _ (ladderOk x),concrete_cover]
  · rw [out,h.exactness _ ok]
    rintro ⟨C,hC,le⟩
    have := cover C hC
    omega

end Multi.OracleReplay

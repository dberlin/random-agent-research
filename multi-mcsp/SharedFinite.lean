module

public import SharedMass
public import OracleObstruction
public import AdjacentReversal.HistogramTransfer

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder Multi.AdjacentReversal Multi.AdjacentReversal.Histogram
open Classical Finset

abbrev Named (n : ℕ) := AdjacentReversal.Vertex (probeRows n) (probeExtra n)
abbrev Data (n : ℕ) := GridBit (probeExp n)

def charge (n : ℕ) :=
  3500000 * 4^(probeExp n) * (probeExp n+1)^2 + Fintype.card (Data n)

def Rejected (P : Params) (G : Finset (Finset (Named P.n))) : Prop :=
  Graph G ∧ Prism.Connected G ∧ Proper G ∧
    (∀ w, #{e ∈ G | w ∈ e} = 3) ∧ ExactCover G (P.n/2+P.d+1)

/-- The two tests required of an exact reduction, restricted to the
    ladder family and just one rejected graph of the same size and level.
    Pulling the grid labels back along a numbering gives the ladder labels.
    The budget need not be small or the same on all graphs. -/
structure SeparatesAt (P : Params) (cell : Named P.n → Grid (probeExp P.n))
    (G : Finset (Finset (Named P.n))) (u v a p span : ℕ) where
  numbering : TwistedLadder.Vertex P ≃ Named P.n
  gen : Generator (Data P.n) (Fin (u-1)) a p
  budgets : Fin v → EdgeORTree P p
  decode : (Fin v → Bool) → ℕ
  threshold : ℕ
  range : ∀ x, decode (fun i => evalEdgeORTree P (budgets i) x) ≤ threshold + span
  correct : ∀ x, Fits {gen.out (ladder P (label cell ∘ numbering) x)}
      (decode fun i => evalEdgeORTree P (budgets i) x) ↔
    ∃ S, IsVertexCover P x S ∧ S.card ≤ P.n/2+P.d
  reject : ¬ Fits {gen.out (edgeOr (label cell) G)} threshold

/-- Theorem 12 finite substitution inequality. The cells and rejected graph
    are fixed before the choice of circuit, arity, and budget decoder. -/
theorem shared_obstruction (P : Params) (even : Even P.n) (big : 2^480493 ≤ P.n)
    (level : P.d < P.n/6) :
    ∃ cell : Named P.n → Grid (probeExp P.n), ValidCells cell ∧
      ∃ G : Finset (Finset (Named P.n)), Rejected P G ∧
        ∀ {u v a p span s t : ℕ}, 1 ≤ p → p ≤ P.b → 1 ≤ u → 2 ≤ t → u ≤ t → v ≤ t →
        P.b ≤ 2^t → s < 2^t → 256*p*t*(s+1) ≤ P.b →
        SeparatesAt P cell G u v a p span → s+1 < a + p * charge P.n + span := by
  obtain ⟨cell,valid,levels⟩ := cheap_no_graph even big
  obtain ⟨G,simple,connected,proper,cubic,cover,lower⟩ := levels P.d level
  refine ⟨cell,valid,G,⟨simple,connected,proper,cubic,cover⟩,?_⟩
  intro u v a p span s t hp pb hu ht ut vt bt st scale model
  let lab := label cell ∘ model.numbering
  have mass := generator_mass model.gen lab model.budgets model.decode hp pb hu ht ut vt bt st
    scale model.correct
  obtain ⟨wire,ready⟩ := model.gen.atOracle (edgeOr (label cell) G)
  exact lower (answers model.gen lab model.budgets) model.decode mass model.range
    wire ready model.reject

end Multi.OracleReplay

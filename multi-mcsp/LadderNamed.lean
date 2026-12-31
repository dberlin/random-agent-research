module

public import LadderSize
public import LadderEvents

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder Finset Classical
open Multi.AdjacentReversal (colour edgeOr label ValidCells Grid)
open Multi.AdjacentReversal.Histogram (probeExp)

/-- Theorem 12 on the actual labelled graph domain. The same numbering
    works for all valid Theorem 11 cell arrays, all p, and all tests. -/
theorem named_bias {n d : ℕ} (he : Even n) (hn : 6 ≤ n) (hb : 4 ≤ switchCount n d) :
    ∃ P : Params, P.n = n ∧ P.d = d ∧ P.b = switchCount n d ∧
      ∃ e : Vertex P ≃ Named P.n, (∀ w, colour (e w) = color P w) ∧
        (∀ x, Domain P (concrete e x) ∧
          ((∃ C, Cover (concrete e x) C ∧ C.card ≤ n/2+d) ↔ parity x = false)) ∧
        (∀ (M p : ℕ), 1 ≤ M → 1 ≤ p → p ≤ P.b → ∀ Y : Input P → Fin M → Bool,
          (∀ i, Literal.Computes P.b p (fun x => Y (concrete e x) i)) →
          ∀ S : Finset (Fin M → Bool), S.Nonempty →
          let A := univ.filter fun x => Y (concrete e x) ∈ S
          |prob false A - prob true A| ≤
            (16*p*Real.logb 2 (2*S.card*P.b/p)+9*p+8*Real.logb 2 M)/P.b) ∧
        ∀ cell : Named P.n → Grid (probeExp P.n), ValidCells cell →
          Function.Injective (concrete e) ∧
          (∀ i : Fin P.b, ∃ R, ∀ x, edgeOr (label cell) (concrete e x) true R ↔ x i = true) ∧
          ∀ p : ℕ, 1 ≤ p → ∃ ts : List (EdgeORTree P p), ts.length = (P.b-1)/p+1 ∧
            let word := fun x => ts.map fun t => evalEdgeORTree P t x
            (∀ x y, word x = word y → parity x = parity y) ∧
              (univ.image word).card ≤ 2^((P.b-1)/p+1) := by
  obtain ⟨P,hN,hD,hB,_,_⟩ := params_of_width he hn hb
  obtain ⟨e,colors⟩ := numbering_exists P
  refine ⟨P,hN,hD,hB,e,colors,?_,?_,?_⟩
  · intro x
    obtain ⟨simple,connected,proper⟩ := concrete_basic e x colors
    refine ⟨⟨simple,connected,proper,concrete_degree e x⟩,?_⟩
    rw [concrete_cover,← hN,← hD]
    exact (twistedLadder_vertex_cover P x).2.2
  · intro M p hm hp pb Y rows S hs
    exact Literal.word_bias P.b_pos hp pb hm (fun x => Y (concrete e x)) rows S hs
  · intro cell valid
    exact ⟨concrete_injective e colors valid,switch_pair e colors valid,
      fun _ hp => graph_blocks e colors valid hp⟩

end Multi.OracleReplay

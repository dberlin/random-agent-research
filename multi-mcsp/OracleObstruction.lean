module

public import OracleReplay
public import LadderFraction
public import AdjacentReversalAsymptotic

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Finset Classical Multi.AdjacentReversal Multi.ParityEdges Multi.LadderRounding Multi.DepthLadder
open Multi.UnorderedGraphTest (fits_mono)

/-- On a rejected graph the fixed-graph replay price, plus the budget span,
    must strictly exceed the first integer above the ladder cutoff. -/
theorem rejection {b u v s B span a p k : ℕ} {A D E : Type}
    (out : Cube b → Answer u v) (decode : (Fin v → Bool) → ℕ)
    (mass : 0 < prob false (expensive out decode s)) (range : ∀ x, decode (out x).2 ≤ B + span)
    {F : Table D} {G : Table E} (plain : Fits {F} k) (masked : Fits {G} k)
    {W : Finset (Table A)} {f : Table A} (gen : Uses F G a p W) (wire : Has W f)
    (reject : ¬ Fits {f} B) : s + 1 < a + p*k + span :=
  rejected_above out decode mass range f reject (substitute gen plain masked wire)

/-- Theorem 12, cheap no graph. The cells are fixed before the cover level,
    and the rejected graph before the choice of generator. It need not be a
    ladder. Both kinds of oracle gate have the same upper price here. -/
theorem cheap_no_graph {n : ℕ} (even : Even n) (big : 2^480493 ≤ n) :
    let η : Bool := decide (n % 4 = 2)
    let r := (n - if η then 6 else 0) / 4
    let m := leastGridExp r
    let charge := 3500000 * 4^m * (m+1)^2 + Fintype.card (GridBit m)
    ∃ cell : Vertex r η → Grid m, ValidCells cell ∧
      ∀ d : ℕ, d < n / 6 → ∃ G : Finset (Finset (Vertex r η)),
        Graph G ∧ Prism.Connected G ∧ Proper G ∧
        (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ ExactCover G (n/2+d+1) ∧
        ∀ {b u v s B span a p : ℕ} {A : Type} (out : Cube b → Answer u v)
          (decode : (Fin v → Bool) → ℕ),
          0 < prob false (expensive out decode s) → (∀ x, decode (out x).2 ≤ B + span) →
          ∀ {W : Finset (Table A)} {f : Table A},
          Uses (edgeOr (label cell) G) (maskedEdgeOr (label cell) G) a p W → Has W f →
          ¬ Fits {f} B → s + 1 < a + p*charge + span := by
  intro η r m charge
  obtain ⟨eq,_,_,_,_,_,cell,valid,_,_,_,_,_,_,_,_,_,levels⟩ := theorem_11_asymptotic even big
  refine ⟨cell,valid,fun d hd => ?_⟩
  obtain ⟨_,_,_,G,_,_,_,_,_,_,_,_,simple,connected,proper,cubic,_,cover,_,plain,masked,_⟩ := levels d hd
  have half : 2*r + (if η then 3 else 0) = n/2 := by
    change 4*r + (if η then 6 else 0) = n at eq
    split_ifs at eq ⊢ <;> omega
  refine ⟨G,simple,connected,proper,cubic,?_,?_⟩
  · rw [← half]
    exact cover
  intro b u v s B span a p A out decode mass range W f gen wire reject
  exact rejection out decode mass range (fits_mono plain (Nat.le_add_right _ _)) masked gen wire reject

end Multi.OracleReplay

module
public import PrintedRows
public import DepthSaving

@[expose] public section
noncomputable section
namespace Multi.Hard.Printed
open Classical Filter Multi.TwistedLadder Multi.DepthLadder Multi.TM Multi.ParityEdges

variable {u B p w : ℕ → ℕ} {C d : ℕ} {ε c : ℝ}
  (f : List Bool → List Bool) (printer : Prints f) (hC : 2 ≤ C) (small : Narrow C u)
  (length : ∀ᶠ j in atTop, ∀ x, (f (adjacency j x)).length = 2^(u j))
  (correct : ∀ᶠ j in atTop, ∀ x, Fits {decode (u j) (f (adjacency j x))} (B j) ↔
    ∃ S, IsVertexCover (dyadic j) x S ∧ S.card ≤ (dyadic j).n / 2)

include printer hC small length correct

/-- The common-budget reduction's actual scalar word suffices. Only the
matrix bits and the printer appear in the uniform computation; the budget
and all the individual adaptive witnesses are absent. -/
theorem adaptive (he : 0 < ε)
    (queries : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
      Literal.Computes (cells j) (p j) test ∧ AtCell j i.val f test) :
    ETime (language (2*C) f) ∧ ∀ᶠ m : ℕ in atTop,
      ¬Fits {tableAt (language (2*C) f) m} ⌊(2:ℝ)^(((ε/2)/(2*C:ℕ))*m)⌋₊ := by
  have good : ExactOnLadders (tables u f) B := correct
  have threshold := Literals.common_threshold _ hC small good he queries (adaptive_rows small rows)
  exact explicit_language (tables u f) hC small good printer (printed small length) (half_pos he) threshold

/-- The same deterministic machine in the fixed-depth model. The only
external estimate is on leaves of one unrolled formula, not row agreement,
correlation, budget growth or computational uniformity. -/
theorem depth (hd : 1 ≤ d) (hc : 0 < c) (leaf : Saving d c)
    (width : ∀ᶠ j in atTop, w j ≤ (dyadic j).n^C)
    (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
      Gate (switches (cells j)) (w j) d (fun x => test x = true) ∧ AtCell j i.val f test) :
    ETime (language (2*C) f) ∧ ∀ᶠ m : ℕ in atTop,
      ¬Fits {tableAt (language (2*C) f) m} ⌊(2:ℝ)^((((1:ℝ)/2)/(2*C:ℕ))*m)⌋₊ := by
  have good : ExactOnLadders (tables u f) B := correct
  obtain ⟨_,estimate⟩ := leaf.decay hd hc
  have threshold := depth_budget _ hC small good estimate width (depth_rows small rows)
  exact explicit_language (tables u f) hC small good printer (printed small length)
    (by norm_num : (0:ℝ) < 1/2) threshold

end Multi.Hard.Printed

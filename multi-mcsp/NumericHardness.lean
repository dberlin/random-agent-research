module

public import NumericLanguage
public import NumericWitness
public import NumericPolynomial
public import LiteralSearch

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Filter Multi.TM Multi.ParityEdges Multi.TwistedLadder Multi.Hard.LogRows
open scoped Classical

variable {u p : ℕ → ℕ} {K : ℕ} {ε : ℝ} (out : Tables u) (g : List Bool → List Bool)

def Correct : Prop := ∀ᶠ j in atTop, ∀ x,
  Fits {out j x} (rank (g (adjacency j x))) ↔
    ∃ S, IsVertexCover (dyadic j) x S ∧ S.card ≤ (dyadic j).n / 2

/-- Only existential, separate per-bit witnesses. Both the price and the
    chosen candidate are functions of the numeric printer, not of these
    witnesses. -/
theorem costly (hc : 2 ≤ K) (small : Narrow K u) (good : Correct out g) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (bits : ∀ᶠ j in atTop, Short g K j ∧ BudgetQueries g K j)
    (rows : ∀ᶠ j in atTop, ∀ b X, Literal.Computes (dyadic j).b (p j)
      (fun x => decide (out j x b X))) :
    ∀ᶠ j in atTop, ¬Fits {out j (chooseOdd g K j)} ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ := by
  obtain ⟨bs,h⟩ := witness g K bits
  have exactPrice : ExactVariable out bs (fun _ => rank) := by
    filter_upwards [good,h] with j c w
    intro x
    change Fits {out j x} (price bs j x) ↔ _
    rw [w.2.1]
    exact c x
  have force := Literals.selected_cost out bs hc small exactPrice he table
    (.of_forall fun _ => le_rfl) (h.mono fun _ e => e.1.le) (Literals.of_tests out rows)
  filter_upwards [force,h] with j bound eq
  rwa [eq.2.2] at bound

/-- Paper, lines 498–500. Ordinary binary numerals may omit any leading
    zeros. A single reduction's table and budget transducers are the only
    uniformity hypotheses; the coefficient K is fixed independently of j.
    No query list, path transducer, finite field or per-length witness
    enters either the computation or the hypotheses. -/
theorem no_list_E (hc : 2 ≤ K) (small : Narrow K u) (good : Correct out g)
    (uniform : Uniform out) (numeric : Prints g) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (bits : ∀ᶠ j in atTop, Short g K j ∧ BudgetQueries g K j)
    (rows : ∀ᶠ j in atTop, ∀ b X, Literal.Computes (dyadic j).b (p j)
      (fun x => decide (out j x b X))) : HardInE := by
  obtain ⟨f,hf,prints⟩ := uniform
  obtain ⟨J,large⟩ := eventually_atTop.1 bits
  have time := decide_time (J:=J) (K:=K) numeric hf (fun j hj => (large j hj).1)
  refine Literals.selected out (J:=J) hc small (chooseOdd g K)
    (half_pos (half_pos (rate_positive he))) (costly out g hc small good he table bits rows) time ?_
  filter_upwards [prints] with j h
  intro x eq
  change address x (f (adjacency (level (2*K) J x.length)
    (chooseOdd g K (level (2*K) J x.length)))) = _
  rw [eq]
  exact congrArg (address x) (h (chooseOdd g K j))

end Multi.Hard.Numeric

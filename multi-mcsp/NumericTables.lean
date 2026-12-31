module

public import NumericPrinter
public import NumericHardness

@[expose] public section
noncomputable section
namespace Multi.Hard.Numeric
open Filter Multi.TM Multi.ParityEdges Multi.Hard.LogRows
open scoped Classical

/-- Even when every budget is zero an odd list member wins. Both the
    index bound and the comparison are for the actual scanned list. -/
lemma chosen (g : List Bool → List Bool) (K j : ℕ) :
    (∃ s < count K j, chooseOdd g K j = graph K j s) ∧ parity (chooseOdd g K j) = true ∧
    ∀ s < count K j, parity (graph K j s) = true →
      rank (g (adjacency j (graph K j s))) ≤ rank (g (adjacency j (chooseOdd g K j))) := by
  have below (f : ℕ → ℕ) {n : ℕ} (p : 0 < n) : best f n < n := by
    cases n with
    | zero => omega
    | succ n => rw [best]; have := best_le f n; split <;> omega
  have room := field_room K j
  have enough : (dyadic j).b * 2^(0+1) < 2^(LogRows.order K j) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (Nat.zero_le (reads K j))))) room.2
  obtain ⟨s,lt,odd,_⟩ := hit (dyadic j).b_pos room.1 enough ∅ (by simp) (oddWord j)
  exact ⟨⟨_,below (score g K j) (by unfold count; positivity),rfl⟩,(maximal g K (seed:=s) (j:=j) lt odd).1,
    fun t ht ho => (maximal g K (seed:=t) (j:=j) ht ho).2⟩

/-- Polynomial-time hard *table generation*, prior to the E-language
    padding argument. At every sufficiently large dyadic vertex count,
    any word of that length causes this one transducer to output precisely
    the selected table, including every guard and data position. -/
theorem no_list_tables {u p : ℕ → ℕ} {K : ℕ} {ε : ℝ} (out : Tables u) (g : List Bool → List Bool)
    (hc : 2 ≤ K) (small : Narrow K u) (good : Correct out g)
    (uniform : Uniform out) (numeric : Prints g) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (bits : ∀ᶠ j in atTop, Short g K j ∧ BudgetQueries g K j)
    (rows : ∀ᶠ j in atTop, ∀ b X, Literal.Computes (dyadic j).b (p j)
      (fun x => decide (out j x b X))) :
    ∃ F, Prints F ∧ ∀ᶠ j in atTop,
      (∀ x : List Bool, x.length = (dyadic j).n →
        F x = scalarBits (u j) (out j (chooseOdd g K j))) ∧
      parity (chooseOdd g K j) = true ∧
      ¬Fits {out j (chooseOdd g K j)} ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ := by
  obtain ⟨f,hf,prints⟩ := uniform
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 bits
  refine ⟨selectedTable g f K J,table_printer numeric hf (fun j hj => (fromJ j hj).1),?_⟩
  filter_upwards [eventually_ge_atTop J,prints,costly out g hc small good he table bits rows] with j hj h hard
  exact ⟨fun x hx => (table_exact (g:=g) (f:=f) (K:=K) hj x hx).trans (h _),
    (chosen g K j).2.1,hard⟩

end Multi.Hard.Numeric

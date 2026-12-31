module

public import LiteralLanguage
public import LogConsequence

@[expose] public section
noncomputable section
namespace Multi.Hard.Literals
open Filter Finset Multi.ParityEdges Multi.QueryTail Multi.LadderRounding Multi.Hard.LogRows
open Multi.UnorderedGraphTest (fits_mono)

variable {u p q : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest q)

/-- It suffices to hit the transcript of a single high budget bit. The
    table and budget trees need not have the same number of levels. -/
theorem selected_cost (hc : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs (fun _ => rank)) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3))
    (rows : Rows out p) :
    ∀ᶠ j in atTop, ¬Fits {out j (winner bs C j)} ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ := by
  let decode := fun j (v : Fin (bs j).length → Bool) => rank (List.ofFn v)
  have linear : ∀ᶠ j in atTop, (1/2:ℝ) * (dyadic j).n ≤ (dyadic j).b ∧
      (dyadic j).b ≤ C * (dyadic j).n := by
    refine .of_forall fun j => ⟨(half_size j).le,?_⟩
    exact (show (dyadic j).b ≤ (dyadic j).n by have := (dyadic j).n_eq; omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have widths : ∀ᶠ j in atTop, (u j:ℝ) ≤ C * Real.logb 2 (dyadic j).n ∧
      ((bs j).length:ℝ) ≤ C * Real.logb 2 (dyadic j).n := by
    filter_upwards [narrow_log small,width] with j hu hv
    exact ⟨hu.1,by rw [log_size]; exact_mod_cast hv⟩
  have pos := rate_positive he
  have depths := combine_depths hc table budget
  have mass := positive_fraction (b := fun j => (dyadic j).b) unbounded pos
    (by norm_num : (0:ℝ) < 1/2) hc linear depths widths (pairRows out bs) decode
    (paired out bs small rows) (by
      filter_upwards [good] with j yes
      intro x
      unfold decode
      rw [printed_budget]
      exact (yes x).trans (cover_test j x))
  filter_upwards [mass,halve (half_pos pos),gain (fractionConstant_pos C) pos 1 depths,
    budget,width,eventually_free C hc,good] with j hj half high qj vj free correct
  obtain ⟨x,hx,short⟩ := short_point (dyadic j).b_pos (show 0 < C*(j+3) by positivity)
    (bs j) qj vj _ hj
  classical
  have low := (mem_filter.mp hx).2.2
  unfold decode at low
  rw [printed_budget] at low
  rw [pow_one,mul_div_assoc] at high
  have big : 2*⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ < rank (budgetBits bs j x) :=
    (half.trans (Nat.floor_mono high)).trans_lt low
  obtain ⟨dpos,enough⟩ := field_room C j
  obtain ⟨seed,lt,odd,price⟩ := transfer_bit free dpos enough ((bs j).map compileTree) x short
    ((Nat.zero_le _).trans_lt big)
  have cost : ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ ≤ LogRows.price bs j (graph C j seed) :=
    Nat.le_of_mul_le_mul_left (big.trans price).le (by decide : 0 < 2)
  obtain ⟨par,large⟩ := winner_max bs C j lt odd
  intro fit
  have even := ((correct _).trans (cover_test j _)).mp (fits_mono fit (cost.trans large))
  exact Bool.noConfusion (par.symm.trans even)

/-- The decision procedure receives just x. Its graph-to-table and numeric
    budget printers are polynomial time. Neither printer receives query
    trees, an irreducible polynomial, a seed, or a large-budget transcript. -/
theorem logarithmic_E (hc : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs (fun _ => rank)) (uniform : Uniform out)
    (numeric : UniformBudget bs) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3))
    (rows : Rows out p) : HardInE := by
  obtain ⟨f,tablePrinter,prints⟩ := uniform
  obtain ⟨g,budgetPrinter,amounts⟩ := numeric
  obtain ⟨J,fromJ⟩ := eventually_atTop.1 (amounts.and width)
  have time := search_time bs C (2*C) J tablePrinter budgetPrinter fromJ
  refine selected out (J := J) hc small (winner bs C) (half_pos (half_pos (rate_positive he)))
    (selected_cost out bs hc small good he table budget width rows) time ?_
  filter_upwards [prints] with j hj
  intro x e
  change address x (f (adjacency (level (2*C) J x.length)
    (winner bs C (level (2*C) J x.length)))) = _
  rw [e]
  exact congrArg (address x) (hj (winner bs C j))

end Multi.Hard.Literals

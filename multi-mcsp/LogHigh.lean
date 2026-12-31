module

public import LogBand
public import LogPadding
public import LogWitness
public import LogWidth

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Filter Finset Multi.ParityEdges Multi.QueryTail Multi.LadderRounding

variable {u p q : ℕ → ℕ} {C : ℕ} {ε : ℝ} (out : Tables u) (bs : BudgetForest q)

def count (C j : ℕ) := 2^(order C j + order C j)

def graph (C j seed : ℕ) := candidate (dyadic j).b (order C j) seed

/-- The budget rows may be much shallower than the table rows. The selected
    high candidate is among the explicit integer seeds at each large size. -/
theorem high_seed (hc : 2 ≤ C) (small : Narrow C u)
    (good : ExactVariable out bs (fun _ => rank)) (he : 0 < ε)
    (table : ∀ᶠ j in atTop, 1 ≤ p j ∧ (p j:ℝ) ≤ ((dyadic j).n:ℝ)^(1-ε))
    (budget : ∀ᶠ j in atTop, q j ≤ C*(j+3)) (width : ∀ᶠ j in atTop, (bs j).length ≤ C*(j+3))
    (rows : AdaptiveRows out p) :
    ∀ᶠ j in atTop, ∃ seed < count C j, parity (graph C j seed) = true ∧
      ⌊((dyadic j).n:ℝ)^((rate ε/2)/2)⌋₊ ≤ price bs j (graph C j seed) := by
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
    (paired_trees out bs small rows) (by
      filter_upwards [good] with j yes
      intro x
      unfold decode
      rw [printed_budget]
      exact (yes x).trans (cover_test j x))
  filter_upwards [mass,halve (half_pos pos),gain (fractionConstant_pos C) pos 1 depths,
    budget,width,eventually_free C hc] with j hj half high qj vj free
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
  exact ⟨seed,lt,odd,(Nat.le_of_mul_le_mul_left (big.trans price).le (by decide : 0 < 2))⟩

end Multi.Hard.LogRows

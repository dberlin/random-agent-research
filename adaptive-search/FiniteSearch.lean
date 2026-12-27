module

public import AdaptiveSearch
public import SearchBound

@[expose] public section

namespace AdaptiveSearch

open Finset

section Atoms

variable {W K d : ℕ} {σ : Type*} [Fintype σ]
  (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)

/-- An input of zero expected cost forces input-independent output probabilities:
each positive-weight seed has an empty transcript there and hence constant output. -/
theorem zeroCost_outProb {x : Fin W → Bool} (hx : 𝒜.expCost x ≤ 0)
    (y : Fin W → Bool) (o : Option (Fin W)) : 𝒜.outProb o y = 𝒜.outProb o x := by
  refine sum_congr rfl fun s _ => ?_
  rcases (𝒜.q_nonneg s).eq_or_lt with hs | hs
  · simp [← hs]
  have h := single_le_sum (f := fun t => 𝒜.q t * ((𝒜.tree t).cost x : ℝ))
    (fun t _ => mul_nonneg (𝒜.q_nonneg t) (Nat.cast_nonneg _)) (mem_univ s)
  have hz : (𝒜.tree s).cost x = 0 := by
    by_contra hne
    have hpos : 0 < ((𝒜.tree s).cost x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    exact (not_lt_of_ge (h.trans hx)) (mul_pos hs hpos)
  have hempty : (𝒜.tree s).asked x = ∅ := card_eq_zero.mp hz
  have hout := (𝒜.tree s).out_consistent x y (fun r hr j hj => by
    have hm : j ∈ (𝒜.tree s).asked x := mem_biUnion.mpr ⟨r, mem_range.mpr hr, hj⟩
    simp [hempty] at hm)
  rw [hout]

/-- Upper half of the exact zero-probe optimum, assuming the cost bound only on the promise. -/
theorem zeroCost_bound (hk : K ≤ W) {α : ℝ}
    (hvalid : ∀ x, wt x = K → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, wt x = K → 𝒜.expCost x ≤ 0) : α ≤ 1 / (↑(W - K + 1) : ℝ) := by
  let y := fun _ : Fin W => false
  let p := fun i => 𝒜.outProb (some i) y
  have hp : ∀ i, 0 ≤ p i := fun i => sum_nonneg fun s _ => by
    split_ifs
    · exact 𝒜.q_nonneg s
    · exact le_rfl
  have hsum : ∑ i, p i ≤ 1 := by
    unfold p RandAlg.outProb
    rw [sum_comm, ← 𝒜.q_sum]
    refine sum_le_sum fun s _ => ?_
    cases (𝒜.tree s).out y with
    | none => simpa using 𝒜.q_nonneg s
    | some i => simp
  obtain ⟨S, hS, hs⟩ := zeroCost_upper hk p hp hsum
  let x := fun i => decide (i ∈ S)
  have hx : wt x = K := by simp [wt, x, hS]
  obtain ⟨i, hi, hα⟩ := hvalid x hx
  rw [← zeroCost_outProb 𝒜 (hcost x hx) y] at hα
  exact hα.trans (hs i (by simpa [x] using hi))

/-- A list of at most `s` correct answers receiving total mass `β` supplies a `β/s` atom. -/
theorem list_to_atom {s : ℕ} {β : ℝ} (hβ : 0 < β)
    (hlist : ∀ x, wt x = K → ∃ S : Finset (Fin W), S.card ≤ s ∧
      (∀ i ∈ S, x i = true) ∧ β ≤ ∑ i ∈ S, 𝒜.outProb (some i) x) :
    ∀ x, wt x = K → ∃ i, x i = true ∧ β / s ≤ 𝒜.outProb (some i) x := by
  intro x hx
  obtain ⟨S, hs, hvalid, hsum⟩ := hlist x hx
  have hne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h => by
    rw [h, sum_empty] at hsum
    exact hβ.not_ge hsum
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (card_pos.mpr hne).trans_le hs
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hne fun i hi => h i (hvalid i hi)
  rw [sum_const, nsmul_eq_mul] at hlt
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs)
    (div_nonneg hβ.le hs0.le)
  rw [mul_div_cancel₀ _ hs0.ne'] at hle
  exact hle.not_gt (hsum.trans_lt hlt)

/-- Restrict FIND1 (`2 wt x ≥ W`) to the ceiling-half slice, retaining both the
pointwise valid atom and the expected-cost budget. -/
theorem find1_restriction {α T : ℝ}
    (hvalid : ∀ x, W ≤ 2 * wt x → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, W ≤ 2 * wt x → 𝒜.expCost x ≤ T) :
    (∀ x, wt x = (W + 1) / 2 → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x) ∧
    (∀ x, wt x = (W + 1) / 2 → 𝒜.expCost x ≤ T) :=
  ⟨fun x hx => hvalid x (by omega), fun x hx => hcost x (by omega)⟩

/-- Theorem 1's finite lower bound for the at-least-half FIND1 promise. -/
theorem find1_lower_bound (hfp : SearchBalance.Brouwer W) (hW : 2 ≤ W) (hd : 1 ≤ d)
    {α T : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hvalid : ∀ x, W ≤ 2 * wt x → ∃ i, x i = true ∧ α ≤ 𝒜.outProb (some i) x)
    (hcost : ∀ x, W ≤ 2 * wt x → 𝒜.expCost x ≤ T)
    (h16 : 16 ≤ α * ((↑(W / 2) : ℝ) + 1))
    (hn : (d : ℝ) - 1 ≤ Lpar d ((↑(W / 2) : ℝ) + 1)) :
    let R := (↑(W / 2) : ℝ) + 1
    min (α * R / 8192) (α * R * Real.log (α * R / (4 * Real.exp 1)) /
      (25.6 * Lpar d R * Gpar (Lpar d R) (d - 1))) ≤ T := by
  obtain ⟨hv, ht⟩ := find1_restriction 𝒜 hvalid hcost
  have e : (↑(W / 2) : ℝ) = (W : ℝ) - ↑((W + 1) / 2) := by
    rw [← Nat.cast_sub (by omega : (W + 1) / 2 ≤ W), show W - (W + 1) / 2 = W / 2 by omega]
  rw [e] at h16 hn ⊢
  exact search_lower_bound hfp (K := (W + 1) / 2) (by omega) (by omega) hd 𝒜 hα hα1 hv ht h16 hn

end Atoms

/-- Realize the optimum fixed output law as a randomized tree with no probes. -/
theorem zeroCost_algorithm {W K : ℕ} (hK : 1 ≤ K) (hk : K ≤ W) :
    ∃ 𝒜 : RandAlg (Fin W) (Fin W) Bool (Option (Fin W)) 1,
      (∀ x, 𝒜.expCost x = 0) ∧ ∀ x, wt x = K →
        ∃ i, x i = true ∧ 𝒜.outProb (some i) x = 1 / (↑(W - K + 1) : ℝ) := by
  obtain ⟨p, hp, hsum, hhit⟩ := zeroCost_attain hK hk
  let 𝒜 : RandAlg (Fin W) (Fin W) Bool (Option (Fin W)) 1 :=
    ⟨p, hp, hsum, fun i => ⟨fun _ _ => ∅, fun _ => some i,
      fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  refine ⟨𝒜, fun x => ?_, fun x hx => ?_⟩
  · simp [𝒜, RandAlg.expCost, BatchAlg.cost, BatchAlg.asked, BatchAlg.askedBefore]
  · obtain ⟨i, hi, he⟩ := hhit (univ.filter fun j => x j = true) hx
    exact ⟨i, (mem_filter.mp hi).2, by simpa [𝒜, RandAlg.outProb] using he⟩

/-- Query `R-1` fixed positions in one batch, then default to a further position.
This also gives a fixed answer with no queries when `K=W`. -/
theorem deterministic_search {W K : ℕ} (hK : 1 ≤ K) (hk : K ≤ W) :
    ∃ T : BatchAlg (Fin W) Bool (Option (Fin W)) 1,
      (∀ x, T.cost x = W - K) ∧ ∀ x, wt x = K → ∃ i, x i = true ∧ T.out x = some i := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (show W - K ≤ (univ : Finset (Fin W)).card by
    rw [card_univ, Fintype.card_fin]; omega)
  have hs : Sᶜ.card = K := by rw [card_compl, Fintype.card_fin, hS]; omega
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < Sᶜ.card by omega)
  let hits := fun x : Fin W → Bool => S.filter fun i => x i = true
  let answer := fun U : Finset (Fin W) => if h : U.Nonempty then U.min' h else j
  let T : BatchAlg (Fin W) Bool (Option (Fin W)) 1 := {
    query := fun _ _ => S
    out := fun x => some (answer (hits x))
    query_consistent := fun _ _ _ _ => rfl
    out_consistent := by
      intro x y h
      have he : hits y = hits x := filter_congr fun i hi => by rw [h 0 (by decide) i hi]
      rw [he] }
  refine ⟨T, fun x => ?_, fun x hx => ⟨answer (hits x), ?_, rfl⟩⟩
  · simp [T, BatchAlg.cost, BatchAlg.asked, BatchAlg.askedBefore, hS]
  · unfold answer
    split_ifs with h
    · exact (mem_filter.mp ((hits x).min'_mem h)).2
    · have hsub : univ.filter (fun i => x i = true) ⊆ Sᶜ := by
        intro i hi
        exact mem_compl.mpr fun his => h ⟨i, mem_filter.mpr ⟨his, (mem_filter.mp hi).2⟩⟩
      have he := eq_of_subset_of_card_le hsub (by rw [hs]; exact le_of_eq hx.symm)
      exact (mem_filter.mp (he.symm ▸ hj : j ∈ univ.filter fun i => x i = true)).2

end AdaptiveSearch

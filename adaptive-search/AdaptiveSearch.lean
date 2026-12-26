module

public import ScoreIntegral
public import SearchBalance
public import VariancePotential
public import WeightedCross

@[expose] public section

namespace AdaptiveSearch

open Finset

/-- At zero cost a fixed output law cannot guarantee an atom larger than
`1/(W-K+1)` on every weight-K input. Missing probability may represent failure. -/
theorem zeroCost_upper {W K : ℕ} (hK : K ≤ W) (p : Fin W → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) :
    ∃ S : Finset (Fin W), S.card = K ∧ ∀ i ∈ S, p i ≤ 1 / (↑(W - K + 1) : ℝ) := by
  classical
  let R := W - K + 1
  have hr : 0 < (R : ℝ) := by unfold R; positivity
  let T := univ.filter fun i => 1 / (R : ℝ) < p i
  have hm : T.card < R := by
    by_contra! h
    have hT : T.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) h)
    have hsum := sum_lt_sum_of_nonempty hT (fun i hi => (mem_filter.mp hi).2)
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => hp i)
    have hge : 1 ≤ (∑ _i ∈ T, 1 / (R : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ hr, one_mul]
      exact_mod_cast h
    exact (not_lt_of_ge (hle.trans ht)) (hge.trans_lt hsum)
  have hc : K ≤ Tᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    unfold R at hm
    omega
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hc
  refine ⟨S, hcard, fun i hi => le_of_not_gt fun h => ?_⟩
  exact (mem_compl.mp (hS hi)) (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- A uniform guess from any fixed `W-K+1` coordinates attains that bound. -/
theorem zeroCost_attain {W K : ℕ} (hK : 1 ≤ K) (hk : K ≤ W) :
    ∃ p : Fin W → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      ∀ S : Finset (Fin W), S.card = K → ∃ i ∈ S, p i = 1 / (↑(W - K + 1) : ℝ) := by
  classical
  let R := W - K + 1
  have hr : 0 < (R : ℝ) := by unfold R; positivity
  obtain ⟨T, _, hT⟩ := exists_subset_card_eq
    (show R ≤ (univ : Finset (Fin W)).card by rw [card_univ, Fintype.card_fin]; unfold R; omega)
  refine ⟨fun i => if i ∈ T then 1 / (R : ℝ) else 0, fun i => ?_, ?_, ?_⟩
  · by_cases hi : i ∈ T
    · simpa only [ite_eq_left hi] using (one_div_nonneg.mpr hr.le)
    · simp [hi]
  · rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, hT,
      ← mul_div_assoc, mul_one, div_self hr.ne']
  · intro S hS
    have h : ¬ S ⊆ Tᶜ := by
      intro hs
      have hc := card_le_card hs
      rw [card_compl, Fintype.card_fin, hT, hS] at hc
      unfold R at hc
      omega
    obtain ⟨i, hi, hn⟩ := not_subset.mp h
    have hiT : i ∈ T := by simpa using hn
    exact ⟨i, hi, ite_eq_left hiT⟩

end AdaptiveSearch

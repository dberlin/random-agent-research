module
public import GuardQuery
public import GcostList

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open Counted ProductPanel ProjectionGuard Certified.Records

private lemma tariff {m k h c T : ℕ} (big : 2 ≤ T) (hm : m ≤ T^4) (hk : k ≤ T) (hh : h ≤ T)
    (hc : c ≤ T^80) :
    c + EmpiricalAnswer.runB m (m+(c+(k*(k+1)+h*(4*k+8)))) ≤ T^128 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_pow hm
  have := pw_of_le hk
  have := pw_of_le hh
  have := pw_of_pow hc
  let u := m+(c+(k*(k+1)+h*(4*k+8)))
  have : Pw T 1 u 85 0 := pw_of_pow (by unfold u; exact Pw.bound1 T _ big (by decide))
  change c + EmpiricalAnswer.runB m u ≤ _
  unfold EmpiricalAnswer.runB EmpiricalAnswer.fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound1 T _ big (by decide)

theorem ask_price {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : I → D → ℚ} {θ : I → ℚ} {β : K → I → ℚ} {τ : K → ℚ}
    {μ : D → Bool → ℚ} {ε : ℚ} {T : ℕ} (h : Budget L E θ β τ μ ε T)
    (ko : Order K) (xs : Fin (GuardList.length (K → Bool) ε) → D → Bool)
    (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    (ask L E θ β τ ko xs (truth ko po event)).cost ≤ T^128 := by
  have rows : (truth ko po event).length ≤ T := by
    rw [truth,List.length_map,po.length]
    exact h.labels
  exact (ask_cost L E θ β τ ko xs h _).trans (tariff h.two (length_bound h)
    (ko.unique.length_le_card.trans h.tests) rows le_rfl)

theorem include_query {T e d a b : ℕ} (big : 2 ≤ T) (large : 128 ≤ e)
    (build : a ≤ T^(e*2^d)) (read : b ≤ T^128) : a+b ≤ T^((e+1)*2^d) := by
  have ht := Nat.one_le_two_pow (n:=d)
  have room : 128 ≤ e*2^d := large.trans (Nat.le_mul_of_pos_right _ ht)
  refine (Nat.add_le_add build (read.trans (Nat.pow_le_pow_right (by omega) room))).trans ?_
  rw [← mul_two,Nat.add_mul e,one_mul,pow_add]
  exact Nat.mul_le_mul_left _ (pow_ge big ht)

end ThresholdCounting.Gcost.Query

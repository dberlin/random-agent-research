module
public import GuardQueryCost
public import GcostFinal

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open Counted ProductPanel ProjectionGuard Certified.Records

private lemma family_tariff {m k h c T H : ℕ} (big : 2 ≤ T) (hp : 1 ≤ H)
    (hm : m ≤ (H*T)^10) (hk : k ≤ T) (hh : h ≤ T) (hc : c ≤ T^80) :
    10*H + (c + EmpiricalAnswer.runB m (m+(c+(k*(k+1)+h*(4*k+8))))) ≤ H^650 * T^128 := by
  have : Fact (2 ≤ T) := ⟨big⟩
  have : Fact (1 ≤ H) := ⟨hp⟩
  have : Pw T H H 0 1 := ⟨by simp⟩
  have : Pw T H k 1 0 := ⟨by simpa using hk⟩
  have : Pw T H h 1 0 := ⟨by simpa using hh⟩
  have : Pw T H m 10 10 := ⟨by rw [mul_comm H,mul_pow] at hm; exact hm⟩
  have : Pw T H c 80 0 := ⟨by simpa using hc⟩
  let u := m+(c+(k*(k+1)+h*(4*k+8)))
  have : Pw T H u 85 10 := ⟨by unfold u; exact Pw.bound T H _ big hp (by decide) (by decide)⟩
  change 10*H + (c + EmpiricalAnswer.runB m u) ≤ _
  rw [mul_comm (H^650)]
  unfold EmpiricalAnswer.runB EmpiricalAnswer.fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound T H _ big hp (by decide) (by decide)

lemma family_query_bound {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : I → D → ℚ} {θ : I → ℚ} {β : K → I → ℚ} {τ : K → ℚ}
    {μ : D → Bool → ℚ} {ε : ℚ} {T H : ℕ} (h : Budget L E θ β τ μ ε T) (hp : 1 ≤ H)
    (ko : Order K) (xs : List (D → Bool)) (len : xs.length ≤ (H*T)^10)
    (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    10*H + (ask L E θ β τ ko xs.get (truth ko po event)).cost ≤ H^650*T^128 := by
  have rows : (truth ko po event).length ≤ T := by
    rw [truth,List.length_map,po.length]
    exact h.labels
  exact (Nat.add_le_add_left (ask_cost L E θ β τ ko xs.get h _) _).trans
    (family_tariff h.two hp len (ko.length.le.trans h.tests) rows le_rfl)

lemma include_family {T d a b H e : ℕ} (big : 2 ≤ T) (large : 128 ≤ e)
    (build : a ≤ H*T^(e*2^d)) (read : b ≤ H*T^128) : a+b ≤ H*T^((e+1)*2^d) := by
  refine (Nat.add_le_add build read).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (include_query big large le_rfl le_rfl)

end ThresholdCounting.Gcost.Query

module
public import MixedRawQuery

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted MixedInput ProductPanel ParityScope Certified.Records

private theorem query_arithmetic {X H m k s a b c : ℕ} (big : 2 ≤ X)
    (hk : k ≤ X) (hs : s ≤ X) (hm : m ≤ (H+1)*X^266)
    (ha : a ≤ X^256) (hb : b ≤ X^8) (hc : c ≤ X^30) :
    10*H + ((a+b) + EmpiricalAnswer.runB m (m + (c + (k*(k+1) + s*(4*k+8))))) ≤
      (H+1)^60 * X^1100 := by
  have hp : 1 ≤ H+1 := Nat.succ_pos _
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ H+1) := ⟨hp⟩
  have : Pw X (H+1) H 0 1 := ⟨by simp⟩
  have : Pw X (H+1) k 1 0 := ⟨by simpa using hk⟩
  have : Pw X (H+1) s 1 0 := ⟨by simpa using hs⟩
  have : Pw X (H+1) m 266 1 := ⟨by rw [pow_one,mul_comm]; exact hm⟩
  have : Pw X (H+1) a 256 0 := ⟨by simpa only [pow_zero,mul_one] using ha⟩
  have : Pw X (H+1) b 8 0 := ⟨by simpa using hb⟩
  have : Pw X (H+1) c 30 0 := ⟨by simpa using hc⟩
  let r := m + (c + (k*(k+1) + s*(4*k+8)))
  have : Pw X (H+1) r 270 1 := ⟨by
    unfold r
    exact Pw.bound X (H+1) _ big hp (by decide) (by decide)⟩
  change 10*H + ((a+b) + EmpiricalAnswer.runB m r) ≤ _
  rw [mul_comm ((H+1)^60)]
  unfold EmpiricalAnswer.runB EmpiricalAnswer.fractionB EmpiricalAnswer.scanB sumB
  exact Pw.bound X (H+1) _ big hp (by decide) (by decide)

theorem query_bound {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    {J : K → Type} [∀ i, Fintype (J i)] {d X H : ℕ} (P : MixedInput I K J d)
    (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (q : ℕ) (xs : List (Bits I))
    (po : Order (K → Bool)) (event : (K → Bool) → Bool)
    (raw : P.normSize q ≤ X) (width : PanelCost.size (P.width ko) ≤ X)
    (len : xs.length ≤ (H+1)*X^266) :
    10*H + (query P io ko js q xs (truth ko po event)).cost ≤ (H+1)^60 * X^1100 := by
  have hk := ko.unique.length_le_card.trans (P.nL_card_K raw)
  have ht : (truth ko po event).length ≤ X := by
    rw [truth,List.length_map,po.length]
    exact (panel_parameters (P.width ko)).1.trans width
  exact (Nat.add_le_add_left (query_cost P io ko js q xs raw _) _).trans
    (query_arithmetic (P.nL_two raw) hk ht len le_rfl le_rfl le_rfl)

private theorem combine_power {X p t a b C k : ℕ} (big : 2 ≤ X) (ht : 1 ≤ t)
    (ha : a ≤ C * X^(p*t)) (hb : b ≤ C * X^k) :
    a+b ≤ C * X^((p+(k+1))*t) := by
  have xpos : 0 < X := lt_of_lt_of_le (by decide : 0 < 2) big
  have step : a+b ≤ C * (X^(p*t+k) + X^(p*t+k)) := by
    rw [mul_add]
    exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xpos (Nat.le_add_right _ _))))
      (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xpos (Nat.le_add_left _ _))))
  refine step.trans (Nat.mul_le_mul_left C ?_)
  rw [← mul_two,Nat.add_mul p]
  exact (Nat.mul_le_mul_left _ big).trans ((pow_succ _ _).symm.le.trans
    (Nat.pow_le_pow_right xpos (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _)))

theorem combine_query {X p t a b C : ℕ} (big : 2 ≤ X) (ht : 1 ≤ t)
    (ha : a ≤ C * X^(p*t)) (hb : b ≤ C * X^1100) :
    a+b ≤ C * X^((p+1101)*t) :=
  combine_power (k:=1100) big ht ha hb

end ThresholdCounting.Mixed.Raw

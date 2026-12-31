module

public import PriceScan

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
open LocalRead Signal RowBasis
variable {N : ℕ}

private lemma limits (large : 16 ≤ depth N) :
    groups N + 4 ≤ groups N ^ 2 ∧ N^2 < 2^groups N := by
  obtain ⟨m,k,_⟩ := group_bound large
  have n := base_size large
  have s := Nat.mul_le_mul_left (groups N) k
  rw [← pow_two] at s
  exact ⟨by omega,((Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 2 ≤ 8)).trans
    (label_bound N)).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

private lemma registers (large : 16 ≤ depth N) {l : List ℕ} (fit : Fits N l)
    (chain : l.IsChain (fun x y => 2*y+1 ≤ 3*x)) (small : groups N ^ l.length ≤ N) :
    let W := store (bank N)
    FitsWords N W l ∧ (quotePlan N W l).lower ≤ (groups N ^ l.length)^2 ∧
      (quotePlan N W l).upper ≤ (groups N ^ l.length)^2 := by
  have k := (group_bound large).2.1
  have kp : 0 < groups N := by omega
  have lim := limits large
  induction l with
  | nil =>
    simp only [FitsWords,quotePlan,List.length_nil,pow_zero,one_pow,le_refl,and_true]
    exact (by omega : 1 ≤ groups N).trans_lt Nat.lt_two_pow_self
  | cons t l ih =>
    rw [List.length_cons,pow_succ] at small
    have room := label_room large fit.tail.1 chain.tail
    obtain ⟨good,x,y⟩ := ih fit.tail.1 chain.tail ((Nat.le_mul_of_pos_right _ kp).trans small)
    let W := store (bank N)
    have a : localPrice N W l + 4 ≤ groups N ^ 2 := by
      obtain ⟨J,e,_⟩ := Signal.optimum (valid large) l room
      have bound : J.card ≤ groups N := (Finset.card_le_univ J).trans_eq (Fintype.card_fin _)
      rw [local_eq (valid large) l room,← e]
      exact (Nat.add_le_add_right bound 4).trans lim.1
    have e : (groups N ^ l.length)^2 * groups N ^ 2 < 2^groups N := by
      rw [← mul_pow]
      exact (Nat.pow_le_pow_left small 2).trans_lt lim.2
    have x' := Nat.mul_le_mul x ((Nat.le_add_right _ 4).trans a)
    have y' := Nat.mul_le_mul y a
    have af := (a.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (groups N ^ l.length)^2))).trans_lt e
    simp only [FitsWords,quotePlan,List.length_cons,pow_succ (groups N) l.length,mul_pow]
    exact ⟨⟨good,index_lt room,af,x'.trans_lt e,y'.trans_lt e⟩,x',y'⟩

theorem fits (large : 16 ≤ depth N) : FitsWords N (store (bank N)) (plan N) := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  exact (registers large (show Fits N (plan N) from total.le) chain (paths large)).1

end PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote

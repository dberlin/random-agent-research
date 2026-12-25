module
public import LinearColumns

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset

private theorem row_balance {M : Type} (f : M → Bool) (P : Finset M) :
    2 * (∑ v ∈ P.powerset, if (∏ a ∈ v, sgn (f a)) = -1 then 1 else 0 : ℕ) ≤
      P.powerset.card := by
  have pos : (0 : ℝ) ≤ ∏ a ∈ P, (1 + sgn (f a)) := by
    apply prod_nonneg
    intro a _
    cases f a <;> norm_num [sgn]
  rw [prod_one_add] at pos
  have eq (v : Finset M) :
      2 * (if (∏ a ∈ v, sgn (f a)) = -1 then 1 else 0 : ℝ) =
        1 - ∏ a ∈ v, sgn (f a) := by
    have sq : (∏ a ∈ v, sgn (f a)) ^ 2 = 1 := by
      rw [← prod_pow]
      apply prod_eq_one
      intro a _
      cases f a <;> norm_num [sgn]
    rcases sq_eq_one_iff.mp sq with h | h <;> norm_num [h]
  have bound : 2 * (∑ v ∈ P.powerset,
      if (∏ a ∈ v, sgn (f a)) = -1 then 1 else 0 : ℝ) ≤ (P.powerset.card : ℝ) := by
    rw [mul_sum]
    simp_rw [eq]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    exact sub_le_self _ pos
  exact_mod_cast bound

/-- Some translate by a padding mask has weight at most the block length minus `d`. -/
theorem light {M T : Type} [DecidableEq M] [Fintype T]
    (H : T → M → Bool) (P : Finset M) (i : M) (out : i ∉ P)
    {d : ℕ} (small : d < 2^P.card)
    (dist : ∀ v : Finset M, v.Nonempty → d ≤ #{j | (∏ a ∈ v, sgn (H j a)) = -1}) :
    ∃ v : Finset M, v ⊆ P ∧
      #{j | (∏ a ∈ insert i v, sgn (H j a)) = -1} + d ≤ Fintype.card T := by
  let w (v : Finset M) := #{j | (∏ a ∈ v, sgn (H j a)) = -1}
  have upper : 2 * (∑ v ∈ (insert i P).powerset, w v) ≤
      Fintype.card T * (insert i P).powerset.card := by
    simp only [w, card_filter]
    rw [sum_comm, mul_sum]
    simpa only [sum_const, card_univ, smul_eq_mul] using
      sum_le_sum (s := (univ : Finset T)) (fun j _ => row_balance (H j) (insert i P))
  rw [sum_powerset_insert out, card_powerset, card_insert_of_notMem out, pow_succ,
    ← mul_assoc, mul_comm _ 2] at upper
  by_contra! bad
  have lower := sum_le_sum (s := P.powerset) (f := fun _ => Fintype.card T + 1)
      (g := fun v => w v + w (insert i v) + if v = ∅ then d else 0) (by
    intro v hv
    have h : Fintype.card T < w (insert i v) + d := bad v (mem_powerset.mp hv)
    split
    · omega
    · next ne =>
        have hd : d ≤ w v := dist v (nonempty_iff_ne_empty.mpr ne)
        omega)
  rw [sum_const, smul_eq_mul, card_powerset, mul_add, mul_one, mul_comm _ (Fintype.card T),
    sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_powerset.mpr (empty_subset P))]
    at lower
  omega

#check light
#print axioms light
end PartialComposition.Secret.Linear.RecoveryBound

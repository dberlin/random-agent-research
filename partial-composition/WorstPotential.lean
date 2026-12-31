module

public import WorstBudget

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Interpolate Real Finset
open scoped Classical
variable {m k : ℕ}

def penalty (X : Table m k) :=
  (∑ i : Fin m, (tilt X {i} (9/500) + tilt X {i} (-9/500))) +
  ∑ S : Finset (Fin m), tilt X S (109/1000)

lemma mean_penalty (hm : 65536 ≤ m) (hk : 128*m ≤ k) :
    ∑ X : Table m k, density X * penalty X < 1 := by
  refine lt_of_le_of_lt ?_ (budget_lt_one hm hk)
  conv_lhs => simp only [penalty,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun (X : Table m k) i => density X * tilt X {i} (9/500)),
    sum_comm (f:=fun (X : Table m k) i => density X * tilt X {i} (-9/500)),
    sum_comm (f:=fun (X : Table m k) S => density X * tilt X S (109/1000))]
  refine add_le_add ?_ ?_
  · rw [← sum_add_distrib]
    refine (sum_le_sum (fun i _ => add_le_add (mean_tilt k {i} (9/500))
      (mean_tilt k {i} (-9/500)))).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  · refine (sum_le_sum (fun S _ => mean_tilt k S (109/1000))).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat]

lemma sample (hm : 65536 ≤ m) (hk : 128*m ≤ k) :
    ∃ X : Table m k, (∀ i, tilt X {i} (9/500) < 1 ∧ tilt X {i} (-9/500) < 1) ∧
      ∀ S, tilt X S (109/1000) < 1 := by
  obtain ⟨X,h⟩ : ∃ X : Table m k, penalty X < 1 := by
    by_contra! bad
    apply (mean_penalty hm hk).not_ge
    calc
      _ = ∑ X : Table m k, density X := (density_total m k).symm
      _ ≤ _ := sum_le_sum fun X _ => le_mul_of_one_le_right (density_pos X) (bad X)
  have nn (S : Finset (Fin m)) (t) : 0 ≤ tilt X S t := (exp_pos _).le
  have hs (i : Fin m) : 0 ≤ tilt X {i} (9/500) + tilt X {i} (-9/500) := add_nonneg (nn _ _) (nn _ _)
  have hm' := sum_nonneg (s:=univ) (fun i _ => hs i)
  have hk' := sum_nonneg (s:=univ) (fun S _ => nn S (109/1000))
  unfold penalty at h
  refine ⟨X,?_,?_⟩
  · intro i
    have l := single_le_sum (s:=univ) (fun j _ => hs j) (mem_univ i)
    have u := lt_of_le_of_lt (l.trans (le_add_of_nonneg_right hk')) h
    exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (nn _ _)) u,
      lt_of_le_of_lt (le_add_of_nonneg_left (nn _ _)) u⟩
  intro S
  have l := single_le_sum (s:=univ) (fun U _ => nn U (109/1000)) (mem_univ S)
  exact lt_of_le_of_lt (l.trans (le_add_of_nonneg_left hm')) h

end PartialComposition.Secret.Linear.Worst

module
public import SweepRun
public import PrefixBucket

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep
open Finset
variable {N : ℕ}

/-- The stored indices are sign words. Complement exactly the low `m` bits
    once per column to obtain the binary matrix used in the directory. -/
def columns (N : ℕ) : Vector (Label N) (groups N) :=
  let h := (run (labels N) (groups N)).2
  Vector.ofFn fun i : Fin (groups N) => join 0 h[i.val]

theorem columns_eq (N : ℕ) : columns N = PrefixRank.columns N := by
  apply Vector.ext
  intro i hi
  simp only [columns, PrefixRank.columns, Vector.getElem_ofFn]
  let j : Fin (groups N) := ⟨i,hi⟩
  apply (signs (labels N)).injective
  rw [Equiv.apply_symm_apply]
  change (fun a => !(word (labels N) (join 0 (run (labels N) (groups N)).2[j.val]) a)) = _
  rw [word_join, history_eq _ _ j]
  funext a
  have zero : word (labels N) 0 a = false := by simp [word_bit]
  simp only [zero]
  change (!((false == greedyColumns (Equiv.refl _) (groups N) j a))) =
    greedyColumns (Equiv.refl _) (groups N) j a
  cases greedyColumns (Equiv.refl _) (groups N) j a <;> rfl

/-- One candidate visit in the argmin pass and one destination cell in
    the update pass. Initialization and the final complement are separate. -/
def visits (m k : ℕ) : ℕ :=
  ∑ t : Fin k, ((run m t.val).1.size + (run m (t.val+1)).1.size)

theorem visits_eq (m k : ℕ) : visits m k = 2 * k * 2^m := by
  change (∑ _ : Fin k, (2^m + 2^m : ℕ)) = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem sweep_budget (large : 16 ≤ depth N) :
    visits (labels N) (groups N) ≤ 2 * N^10 ∧
    ∀ t ≤ groups N, ∀ j : Label N, (run (labels N) t).1[j.val] < 2^(2 * groups N + 1) := by
  constructor
  · rw [visits_eq, mul_assoc]
    exact Nat.mul_le_mul_left _ (by
      have g : groups N ≤ N :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
      exact (Nat.mul_le_mul g (candidate_bound large)).trans_eq (by ring))
  · intro t ht j
    refine (cell_bound _ _ j).trans_lt ?_
    rw [pow_succ, pow_mul]
    have le : 3^t ≤ (2^2)^groups N :=
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t).trans (Nat.pow_le_pow_right (by decide) ht)
    have pos : 0 < (2^2)^groups N := by positivity
    omega

#check columns_eq
#print axioms columns_eq
#check visits_eq
#print axioms visits_eq
#check sweep_budget
#print axioms sweep_budget
end PartialComposition.Secret.Linear.Sweep

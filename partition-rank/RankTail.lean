module

public import RankCoins

@[expose] public section
noncomputable section
namespace PartitionRank.Coins
open Classical Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- The experiment is finite. A union over all integer thresholds can be
truncated at the largest first bad threshold among the actual outcomes. -/
theorem tail (P : ℕ → Ω → Prop) (M : ℝ) (hm : 0 ≤ M) (r : ℕ)
    (bound : ∀ n, r ≤ n → Rare (P n) (M * exp (-(n:ℝ)))) :
    Rare (fun c => ∃ n, r ≤ n ∧ P n c) (2 * M * exp (-(r:ℝ))) := by
  have finite (N a : ℕ) (ha : r ≤ a) :
      Rare (fun c => ∃ n, a ≤ n ∧ n < a + N ∧ P n c) (2 * M * exp (-(a:ℝ))) := by
    induction N generalizing a with
    | zero =>
      have no (c : Ω) : ¬ ∃ n, a ≤ n ∧ n < a + 0 ∧ P n c := by
        rintro ⟨n,h,k,_⟩; omega
      simp only [Rare,bit,no,↓reduceIte,sum_const_zero]; positivity
    | succ N ih =>
      apply ((bound a ha).union (ih (a+1) (by omega))).mono
      · rintro c ⟨n,hn,lt,hp⟩
        by_cases h : n = a
        · exact Or.inl (h ▸ hp)
        · exact Or.inr ⟨n,by omega,by omega,hp⟩
      · have low : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
        have le : 2 * exp (-((a+1 : ℕ):ℝ)) ≤ exp (-(a:ℝ)) := by
          apply (mul_le_mul_of_nonneg_right low (exp_pos _).le).trans_eq
          rw [← exp_add,Nat.cast_add,Nat.cast_one,show (1:ℝ) + -(a+1:ℝ) = -a by ring]
        linarith [mul_le_mul_of_nonneg_left le hm]
  have witness (c : Ω) : ∃ n, (∃ j, r ≤ j ∧ P j c) → r ≤ n ∧ P n c := by
    by_cases h : ∃ j, r ≤ j ∧ P j c
    · obtain ⟨n,hn⟩ := h; exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose f hf using witness
  apply (finite (univ.sup f + 1) r le_rfl).mono _ le_rfl
  intro c h
  have le : f c ≤ univ.sup f := le_sup (f := f) (mem_univ c)
  exact ⟨f c,(hf c h).1,by omega,(hf c h).2⟩

/-- `y` is the desired error exponent. The threshold is taken strictly
above `2*y`, paying at most one integer of slack. -/
theorem choose_start (y M t : ℝ) (hm : 0 ≤ M) (hy : 2*M+1 ≤ y) (ht : t ≤ y) :
    ∃ r : ℕ, t ≤ r ∧ (r:ℝ) ≤ 2*y+1 ∧ 2*M*exp (-(r:ℝ)) ≤ exp (-y) := by
  have ex := exists_nat_gt (2*y)
  let r := Nat.find ex
  have hr : 2*y < r := Nat.find_spec ex
  have ub : (r:ℝ) ≤ 2*y+1 := by
    by_cases h : r = 0
    · rw [h,Nat.cast_zero]; linarith
    have le : ((r-1:ℕ):ℝ) ≤ 2*y := not_lt.mp (Nat.find_min ex (show r-1 < r by omega))
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at le
    linarith
  refine ⟨r,by linarith,ub,?_⟩
  have h : 2*M ≤ exp y := by linarith [add_one_le_exp y]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add,Real.exp_le_exp]; linarith

end PartitionRank.Coins
end

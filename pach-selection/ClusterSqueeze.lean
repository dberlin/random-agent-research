module

public import PlaneDeletions

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Cluster
open Finset MeasureTheory
variable {m : ℕ}

private lemma erase_middle_le (d t : ℝ) (ht : t < 1) (i : Fin m) (x : Fin (m+2) → ℝ) :
    mask (univ.erase i.succ.succ) (rows m d t) x + mask univ (rows m d 0) x ≤
      mask univ (rows m d t) x + mask {0} (rows m d 0) x := by
  have bound (I : Finset (Fin (m+2))) (u : Fin (m+2) → Fin (m+2) → ℝ) :
      mask I u x ≤ 1 := (le_abs_self _).trans (mask_le I u x)
  have inactive (j : Fin (m+2)) (hj : j ≠ i.succ.succ) (h : ¬ 0 < rows m d t j ⬝ᵥ x) :
      mask (univ.erase i.succ.succ) (rows m d t) x + mask univ (rows m d 0) x ≤
        mask univ (rows m d t) x + mask {0} (rows m d 0) x := by
    have zero (I : Finset (Fin (m+2))) (hj' : j ∈ I) : mask I (rows m d t) x = 0 :=
      prod_eq_zero hj' (ite_eq_right h)
    rw [zero _ (mem_erase.mpr ⟨hj,mem_univ _⟩),zero _ (mem_univ j),zero_add,zero_add]
    by_cases h₀ : 0 < rows m d 0 0 ⬝ᵥ x
    · rw [show mask {0} (rows m d 0) x = 1 by rw [mask,prod_singleton,ite_eq_left h₀]]
      exact bound _ _
    · exact le_of_eq ((show mask univ (rows m d 0) x = 0 from
        prod_eq_zero (mem_univ 0) (ite_eq_right h₀)).trans
          (show mask {0} (rows m d 0) x = 0 from prod_eq_zero (mem_singleton_self _) (ite_eq_right h₀)).symm)
  by_cases a : 0 < rows m d t 0 ⬝ᵥ x
  · by_cases b : 0 < rows m d t (Fin.succ 0) ⬝ᵥ x
    · rw [first_eval] at a
      rw [second_eval] at b
      have c : 0 < x (Fin.succ 0) := pos_of_mul_pos_right
        (show 0 < (1-t)*x (Fin.succ 0) by linarith only [a,b]) (sub_pos.mpr ht).le
      have eq : mask univ (rows m d 0) x = mask univ (rows m d t) x := by
        simp only [full,test,neg_zero,zero_mul,zero_add,sub_zero,one_mul,ite_eq_left a,ite_eq_left b,
          ite_eq_left c]
      have single : mask {0} (rows m d 0) x = 1 := by
        rw [mask,prod_singleton,first_eval,zero_mul,zero_add,sub_zero,one_mul,ite_eq_left c]
      rw [eq,single,add_comm _ (1:ℝ)]
      exact add_le_add (bound _ _) le_rfl
    · exact inactive (Fin.succ 0) (fun h => by have := congrArg Fin.val h; simp at this) b
  · exact inactive 0 (fun h => by have := congrArg Fin.val h; simp at this) a

/-- The whole middle-block loss is bounded by the deficit of the
    coincident-extreme event, independently of the angle parameter. -/
theorem middle_bound (d t : ℝ) (ht : t < 1) (i : Fin m) :
    deletion (rows m d t) i.succ.succ + chance univ (rows m d 0) ≤
      chance univ (rows m d t) + 1/2 := by
  refine le_trans ?_ (add_le_add le_rfl (halfspace_le (rows m d 0) 0))
  unfold deletion chance
  rw [← integral_add (mask_integrable _ _) (mask_integrable _ _),
    ← integral_add (mask_integrable _ _) (mask_integrable _ _)]
  exact integral_mono ((mask_integrable _ _).add (mask_integrable _ _))
    ((mask_integrable _ _).add (mask_integrable _ _)) (erase_middle_le d t ht i)

theorem extreme_upper (hm : 0 < m) (d t : ℝ) :
    deletion (rows m d t) 0 ≤ 1/4 + chance univ (rows m d t)/2 := by
  let k : Fin m := ⟨0,hm⟩
  have h := deletion_pair (rows m d t) (show (0 : Fin (m+2)) ≠ Fin.succ 0 by simp)
    (show k.succ.succ ≠ 0 by simp) (fun h => by have := congrArg Fin.val h; simp at this)
  rw [← reflected] at h
  linarith only [h]

end PachSelection.Spherical.Cluster

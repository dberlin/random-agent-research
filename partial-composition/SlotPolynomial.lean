module
public import SlotCloud

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Polynomial
open scoped Classical
noncomputable section

/-- The rowwise cloud average extends continuously, with polynomial coordinate
    restrictions. Below two degrees per slot its full mixed difference vanishes. -/
theorem cloud_polynomial {S G A : Type} [Fintype S] [DecidableEq S] [Fintype G] [Fintype A]
    {a : ℝ} (C : Cloud G A a) {d : ℕ} {p : Cube (S × G × A) → ℝ}
    (low : d < Fintype.card G) (small : d < 2 * Fintype.card S)
    (deg : Deg (ordinary _).coord d p) :
    ∃ Q : (S → ℝ) → ℝ, Continuous Q ∧
      (∀ x, (∀ i, Across a (x i)) → Q x = mean (fun i => C.μ (x i)) (fun y => p (joint y))) ∧
      (∀ x i, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = Q (Function.update x i t)) ∧
      ∀ x : S → ℝ, (∑ z : Cube S, (∏ i, sgn (z i)) * Q (fun i => if z i then a else x i)) = 0 := by
  apply factor p deg (fun F => ∃ Q : (S → ℝ) → ℝ, Continuous Q ∧
    (∀ x, (∀ i, Across a (x i)) → Q x = mean (fun i => C.μ (x i)) F) ∧
    (∀ x i, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = Q (Function.update x i t)) ∧
    ∀ x : S → ℝ, (∑ z : Cube S, (∏ i, sgn (z i)) * Q (fun i => if z i then a else x i)) = 0)
  · rintro u v ⟨U,cu,mu,pu,zu⟩ ⟨V,cv,mv,pv,zv⟩
    refine ⟨fun x => U x + V x, cu.add cv, ?_, ?_, ?_⟩
    · intro x hx
      rw [mean_add, ← mu x hx, ← mv x hx]
    · intro x i
      obtain ⟨q,hq,eq⟩ := pu x i
      obtain ⟨r,hr,er⟩ := pv x i
      exact ⟨q+r, (natDegree_add_le q r).trans (max_le hq hr), fun t => by
        rw [eval_add, eq, er]⟩
    · intro x
      simp only [mul_add, sum_add_distrib, zu x, zv x, zero_add]
  intro c n f size hf
  have cost (i : S) : n i ≤ d :=
    (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans size
  choose H bound line using fun i => C.line ((cost i).trans_lt low) (hf i)
  refine ⟨fun x => c * ∏ i, (H i).eval (x i), ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_finsetProd univ fun i _ =>
      (H i).continuous.comp (continuous_apply i))
  · intro x hx
    rw [disjoint_mean]
    exact congrArg (c * ·) (prod_congr rfl fun i _ => line i _ (hx i))
  · intro x i
    refine ⟨Polynomial.C c * (H i * Polynomial.C (∏ j ∈ univ.erase i, (H j).eval (x j))),
      natDegree_mul_le.trans ?_, ?_⟩
    · rw [natDegree_C, zero_add]
      apply natDegree_mul_le.trans
      rw [natDegree_C, add_zero]
      exact (bound i).trans ((Nat.sub_le _ _).trans (cost i))
    · intro t
      simp only [eval_mul, eval_C]
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      congr 2
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1]
  · intro x
    obtain ⟨i,hi⟩ : ∃ i, n i < 2 := by
      by_contra! h
      have hsum : ∑ _ : S, 2 ≤ ∑ i, n i := sum_le_sum fun j _ => h j
      exact small.not_ge (by simpa [mul_comm] using hsum.trans size)
    have zero : (H i).natDegree = 0 := by have := bound i; omega
    let g (j : S) (b : Bool) := sgn b * (H j).eval (if b then a else x j)
    have cancel : ∑ b, g i b = 0 := by
      unfold g
      rw [eq_C_of_natDegree_eq_zero zero]
      simp [sgn]
    calc
      _ = c * ∑ z : Cube S, ∏ j, g j (z j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        unfold g
        rw [prod_mul_distrib, mul_left_comm]
      _ = c * ∏ j, ∑ b, g j b := congrArg (c * ·) (Fintype.prod_sum (κ := fun _ => Bool) g).symm
      _ = 0 := by rw [prod_eq_zero (mem_univ i) cancel, mul_zero]

#check cloud_polynomial
#print axioms cloud_polynomial
end
end PartialComposition.Secret.Linear.Slot

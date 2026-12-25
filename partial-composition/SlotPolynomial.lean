module
public import SlotCloud

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Polynomial
open scoped Classical
noncomputable section

/-- A nonconstant row factor of degree `j` costs at least `j+1` original bits.
    Constants can use budget zero. -/
inductive Weighted (S : Type) [Fintype S] (d : ℕ) : ((S → ℝ) → ℝ) → Prop where
  | term (c : ℝ) (n : S → ℕ) (H : S → ℝ[X]) (size : ∑ i, n i ≤ d)
      (bound : ∀ i, (H i).natDegree ≤ n i - 1) :
      Weighted S d (fun x => c * ∏ i, (H i).eval (x i))
  | add {U V} : Weighted S d U → Weighted S d V → Weighted S d (fun x => U x + V x)

/-- Annihilation by a product of signed measures. Order zero imposes no
    condition; order `j > 0` kills degrees below `j` and costs `j+1` bits. -/
theorem Weighted.cancel {S I : Type} [Fintype S] [DecidableEq S] [Fintype I]
    {d : ℕ} {Q : (S → ℝ) → ℝ} (h : Weighted S d Q)
    (t μ : S → I → ℝ) (order : S → ℕ)
    (kill : ∀ i, ∀ q : ℝ[X], q.natDegree < order i → ∑ j, μ i j * q.eval (t i j) = 0)
    (over : d < ∑ i, if order i = 0 then 0 else order i + 1) :
    ∑ z : S → I, (∏ i, μ i (z i)) * Q (fun i => t i (z i)) = 0 := by
  induction h with
  | add _ _ hu hv => simp only [mul_add, sum_add_distrib, hu, hv, zero_add]
  | term c n H size bound =>
    obtain ⟨i,hi⟩ : ∃ i, (H i).natDegree < order i := by
      by_contra! ge
      apply over.not_ge
      refine le_trans (sum_le_sum fun i _ => ?_) size
      have := bound i
      split <;> grind
    let g (i : S) (j : I) := μ i j * (H i).eval (t i j)
    have zero : ∑ j, g i j = 0 := kill i _ hi
    calc
      _ = c * ∑ z : S → I, ∏ i, g i (z i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        unfold g
        rw [prod_mul_distrib, mul_left_comm]
      _ = c * ∏ i, ∑ j, g i j := congrArg (c * ·) (Fintype.prod_sum (κ := fun _ : S => I) g).symm
      _ = 0 := by rw [prod_eq_zero (mem_univ i) zero, mul_zero]

theorem Weighted.mixed_zero {S : Type} [Fintype S] [DecidableEq S]
    {d : ℕ} {Q : (S → ℝ) → ℝ} (h : Weighted S d Q)
    (small : d < 2 * Fintype.card S) (a : ℝ) (x : S → ℝ) :
    (∑ z : Cube S, (∏ i, sgn (z i)) * Q (fun i => if z i then a else x i)) = 0 := by
  refine h.cancel (fun i b => if b then a else x i) (fun _ => sgn) (fun _ => 1) ?_ ?_
  · intro i q hq
    rw [eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)]
    simp [sgn]
  · simpa [mul_comm] using small

/-- The filtered average retains the joint row budget, not just separate
    bounds on the coordinate restrictions. -/
theorem cloud_polynomial {S G A : Type} [Fintype S] [DecidableEq S] [Fintype G] [Fintype A]
    {a : ℝ} (C : Cloud G A a) {d : ℕ} {p : Cube (S × G × A) → ℝ}
    (low : d < Fintype.card G)
    (deg : Deg (ordinary _).coord d p) :
    ∃ Q : (S → ℝ) → ℝ, Continuous Q ∧
      (∀ x, (∀ i, Across a (x i)) → Q x = mean (fun i => C.μ (x i)) (fun y => p (joint y))) ∧
      (∀ x i, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = Q (Function.update x i t)) ∧
      Weighted S d Q := by
  apply factor p deg (fun F => ∃ Q : (S → ℝ) → ℝ, Continuous Q ∧
    (∀ x, (∀ i, Across a (x i)) → Q x = mean (fun i => C.μ (x i)) F) ∧
    (∀ x i, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ t, q.eval t = Q (Function.update x i t)) ∧
    Weighted S d Q)
  · rintro u v ⟨U,cu,mu,pu,zu⟩ ⟨V,cv,mv,pv,zv⟩
    refine ⟨fun x => U x + V x, cu.add cv, ?_, ?_, ?_⟩
    · intro x hx
      rw [mean_add, ← mu x hx, ← mv x hx]
    · intro x i
      obtain ⟨q,hq,eq⟩ := pu x i
      obtain ⟨r,hr,er⟩ := pv x i
      exact ⟨q+r, (natDegree_add_le q r).trans (max_le hq hr), fun t => by
        rw [eval_add, eq, er]⟩
    · exact zu.add zv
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
  · exact Weighted.term c n H size bound

#check Weighted.cancel
#print axioms Weighted.cancel
#check Weighted.mixed_zero
#print axioms Weighted.mixed_zero

#check cloud_polynomial
#print axioms cloud_polynomial
end
end PartialComposition.Secret.Linear.Slot

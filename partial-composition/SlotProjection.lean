module
public import SlotTriangle

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot.Triangle
open Finset Polynomial
open scoped Classical
noncomputable section
variable {S : Type} [DecidableEq S]

def pin (a : ℝ) (x : S → ℝ) (T : Finset S) (i : S) : ℝ := if i ∈ T then a else x i

/-- Toggle a free coordinate. The alternating sum over every face containing
    `L` vanishes if the summand ignores that coordinate. -/
private theorem toggle {U L : Finset S} {j : S} (hj : j ∈ U) (free : j ∉ L)
    (f : Finset S → ℝ) (same : ∀ T, f (insert j T) = f T) :
    (∑ T ∈ U.powerset, if L ⊆ T then alt T * f T else 0) = 0 := by
  let g (T : Finset S) := if L ⊆ T then alt T * f T else 0
  have flip (T : Finset S) (hT : T ∈ (U.erase j).powerset) : g (insert j T) = -g T := by
    have iff : L ⊆ insert j T ↔ L ⊆ T := by
      refine ⟨fun e i hi => ?_, fun e => e.trans (subset_insert _ _)⟩
      exact (mem_insert.mp (e hi)).resolve_left (fun eq => free (eq ▸ hi))
    have ne := notMem_mono (mem_powerset.mp hT) (notMem_erase j U)
    simp only [g, iff, alt_insert ne, same, neg_mul]
    split <;> simp
  change ∑ T ∈ U.powerset, g T = 0
  rw [← insert_erase hj, sum_powerset_insert (notMem_erase _ _), sum_congr rfl flip,
    sum_neg_distrib, add_neg_cancel]

private theorem vanish {U : Finset S} {m : ℕ} (f : Finset S → ℝ)
    (free : ∀ L ⊆ U, L.card ≤ m → ∃ j ∈ U, j ∉ L ∧ ∀ T, f (insert j T) = f T) :
    (∑ T ∈ U.powerset, coeff U.card m T * f T) = 0 := by
  have big : ¬ U.card ≤ m := by
    intro h
    obtain ⟨_,hi,hn,_⟩ := free U (Subset.refl _) h
    exact hn hi
  calc
    _ = ∑ T ∈ U.powerset, ∑ L ∈ U.powerset, row m L *
        (if L ⊆ T then alt T * f T else 0) := by
      apply sum_congr rfl; intro T hT
      have sub : U.powerset.filter (fun L => L ⊆ T) = T.powerset := by
        ext L
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (mem_powerset.mp hT), h⟩⟩
      simp only [coeff, big, ↓reduceIte, mul_ite, mul_zero, ← sum_filter, sub, ← sum_mul]
      ring
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero; intro L hL
      rw [← mul_sum]
      by_cases small : L.card ≤ m
      · obtain ⟨j,hj,hfree,eq⟩ := free L (mem_powerset.mp hL) small
        rw [toggle hj hfree f eq, mul_zero]
      · simp [row, small]

variable [Fintype S]

def project (a : ℝ) (x : S → ℝ) (i : S) (Q : (S → ℝ) → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ T ∈ (univ.erase i).powerset, coeff (univ.erase i).card m T * Q (Function.update (pin a x T) i u)

/-- A large degree at `i` leaves more than `m` other factors constant. Every
    surviving alternating section therefore has degree at most `2*m`. -/
theorem project_degree {d : ℕ} {Q : (S → ℝ) → ℝ} (w : Weighted S d Q)
    (small : d < 2 * Fintype.card S) (a : ℝ) (x : S → ℝ) (i : S) (m : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*m ∧ ∀ u, p.eval u = project a x i Q m u := by
  induction w with
  | add _ _ hu hv =>
    obtain ⟨p,hp,ep⟩ := hu
    obtain ⟨q,hq,eq⟩ := hv
    refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), fun u => ?_⟩
    simp only [eval_add, ep, eq, project, mul_add, sum_add_distrib]
  | term c n H size bound =>
    let U := univ.erase i
    let f (T : Finset S) := c * ∏ j ∈ U, (H j).eval (pin a x T j)
    let z := ∑ T ∈ U.powerset, coeff U.card m T * f T
    have evals (u : ℝ) : project a x i (fun y => c * ∏ j, (H j).eval (y j)) m u =
        z * (H i).eval u := by
      unfold project z
      rw [sum_mul]
      apply sum_congr rfl; intro T _
      dsimp only
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
      have rest : (∏ j ∈ U, (H j).eval (Function.update (pin a x T) i u j)) =
          ∏ j ∈ U, (H j).eval (pin a x T j) := by
        apply prod_congr rfl; intro j hj
        rw [Function.update_of_ne (mem_erase.mp hj).1]
      unfold U at rest
      rw [rest]; unfold f U; ring
    by_cases lo : (H i).natDegree ≤ 2*m
    · exact ⟨C z * H i, (natDegree_C_mul_le _ _).trans lo, fun u => by rw [evals, eval_mul, eval_C]⟩
    have zero : z = 0 := by
      apply vanish
      intro L hL hcard
      obtain ⟨j,hj,hcheap⟩ : ∃ j ∈ U \ L, n j < 2 := by
        by_contra! ge
        have rest : (U \ L).card * 2 ≤ ∑ j ∈ U, n j := by
          calc
            _ = ∑ _j ∈ U \ L, 2 := by simp
            _ ≤ ∑ j ∈ U \ L, n j := sum_le_sum ge
            _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
        rw [card_sdiff_of_subset hL] at rest
        have count : U.card + 1 = Fintype.card S := by
          simpa [U] using card_erase_add_one (mem_univ i)
        rw [← sum_erase_add _ n (mem_univ i)] at size
        change (∑ j ∈ U, n j) + n i ≤ d at size
        have := bound i
        omega
      refine ⟨j,(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,?_⟩
      intro T
      unfold f; congr 1
      apply prod_congr rfl; intro k _
      by_cases e : k = j
      · subst k
        rw [eq_C_of_natDegree_eq_zero (show (H j).natDegree = 0 by have := bound j; omega),
          eval_C, eval_C]
      · simp [pin, e]
    exact ⟨0, by simp, fun u => by rw [evals, zero, zero_mul, eval_zero]⟩

#check project_degree
#print axioms project_degree
end
end PartialComposition.Secret.Linear.Slot.Triangle

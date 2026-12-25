module
public import ParityBill

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ} {P : Price N}

/-- Merge the inactive children and one active child into one ticket. The
    product on the shared slot stays fixed; the merged half sign is negative. -/
theorem absorb (cl : Closed N P) (g : Mask (labels N)) (f : Group N → Mask (labels N))
    (c : Group N → ℕ) (pay : ∀ j, P (f j) (c j)) (ok : compatible N t l g f) :
    bill N t l P (active N g).card ≤ ∑ j, c j := by
  let S := active N g
  by_cases empty : S = ∅
  · change bill N t l P S.card ≤ _
    simp [empty,bill]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
  let R := S.erase i
  let U := univ \ R
  have all (x : Group N → ℝ) : (∏ j ∈ U, x j) * ∏ j ∈ R, x j = ∏ j, x j :=
    prod_sdiff (subset_univ R)
  obtain ⟨a,d,paid,bound,eq⟩ := cl.fold U f c pay
  have neg (j) (hj : j ∈ S) : half (N:=N) t l (f j) = -1 :=
    (ok.2.1 j).trans (mem_filter.mp hj).2
  have ticket : priced N t l P a d := by
    refine ⟨paid,fun x => ?_,?_⟩
    · rw [eq]; exact prod_eq_one fun j _ => ok.1 j x
    · unfold half
      rw [eq,prod_eq_single_of_mem i (show i ∈ U by simp [U,R])]
      · exact neg i hi
      · intro j hj ne
        have outside : j ∉ S := fun h => (mem_sdiff.mp hj).2 (mem_erase.mpr ⟨ne,h⟩)
        exact (ok.2.1 j).trans (g.sign _ fun h => outside (mem_filter.mpr ⟨mem_univ _,h⟩))
  let F : Group N → Ticket N := fun j => if j = i then (a,d) else (f j,c j)
  have other (j) (hj : j ∈ R) : F j = (f j,c j) := ite_eq_right (mem_erase.mp hj).1
  have at_i : F i = (a,d) := ite_eq_left rfl
  have b : bundle N t l P S F := by
    constructor
    · intro j hj
      by_cases e : j = i
      · subst j; rw [at_i]; exact ticket
      rw [other j (mem_erase.mpr ⟨e,hj⟩)]
      exact ⟨pay j,ok.1 j,neg j hj⟩
    · intro x
      rw [← mul_prod_erase S _ hi,at_i]
      change a.val _ * (∏ j ∈ R, slot (N:=N) t l (F j).1 x) = 1
      rw [eq]
      refine Eq.trans ?_ ((all (fun j => slot (N:=N) t l (f j) x)).trans (ok.2.2 x))
      exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [other j hj])
  apply (bill_le b).trans
  rw [← add_sum_erase S _ hi,at_i,← sum_sdiff (subset_univ R)]
  have rest : (∑ j ∈ R, (F j).2) = ∑ j ∈ R, c j :=
    sum_congr rfl fun j hj => by rw [other j hj]
  exact Nat.add_le_add bound rest.le

#check absorb
#print axioms absorb
end
end PartialComposition.Secret.Linear.ParityPrice

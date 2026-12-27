module

public import AllJumpSets

@[expose] public section
noncomputable section
namespace AllJump.Blocks
open Finset JumpCharge
open scoped BigOperators

variable {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Uniform product sample, one entry for each block. -/
abbrev Draw (A : J → Finset I) := ∀ j, ↥(A j)

def picked {A : J → Finset I} (x : Draw A) := univ.image (fun j => (x j : I))

def atom (A : J → Finset I) (U : Finset I) :=
  𝔼 x : Draw A, if picked x = U then (1 : ℝ) else 0

def rate (A : J → Finset I) (i : I) : ℝ := ∑ j, if i ∈ A j then (1 : ℝ)/(A j).card else 0

def covers (A : J → Finset I) (T : Finset I) := univ.filter (fun x : Draw A => T ⊆ picked x)

variable {A : J → Finset I} {l : ℕ}

/-- Freeing the selection in the block containing `i` injects each successful
draw, paired with an arbitrary new selection, into draws covering the rest. -/
theorem free (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k)) {j : J} {i : I} (hi : i ∈ A j)
    {T : Finset I} (ht : i ∉ T) :
    (covers A (insert i T)).card * (A j).card ≤ (covers A T).card := by
  let s := covers A (insert i T) ×ˢ (univ : Finset ↥(A j))
  have fix (x : Draw A) (hx : x ∈ covers A (insert i T)) : (x j : I) = i := by
    obtain ⟨k,_,hk⟩ := mem_image.mp ((mem_filter.mp hx).2 (mem_insert_self ..))
    have he : k = j := by
      by_contra h
      exact disjoint_left.mp (hd k j h) (x k).property (hk.symm ▸ hi)
    subst k; exact hk
  have h : s.card ≤ (covers A T).card := by
    apply card_le_card_of_injOn (fun p : Draw A × ↥(A j) => Function.update p.1 j p.2)
    · intro p hp
      have hp' := (mem_product.mp hp).1
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro a ha
      obtain ⟨k,hk,he⟩ := mem_image.mp ((mem_filter.mp hp').2 (mem_insert_of_mem ha))
      have hn : k ≠ j := by
        rintro rfl
        exact ht ((he.symm.trans (fix _ hp')) ▸ ha)
      exact mem_image.mpr ⟨k,hk,by simpa only [Function.update_of_ne hn] using he⟩
    · intro p hp r hr he
      apply Prod.ext
      · funext k
        by_cases hk : k = j
        · subst k
          exact Subtype.ext ((fix _ (mem_product.mp hp).1).trans (fix _ (mem_product.mp hr).1).symm)
        simpa only [Function.update_of_ne hk] using congrFun he k
      · simpa only [Function.update_self] using congrFun he j
  simpa [s] using h

omit [DecidableEq J] in
theorem total [Fintype I] (hn : ∀ j, (A j).Nonempty) : (∑ i, rate A i) = Fintype.card J := by
  unfold rate
  rw [sum_comm]
  have he (j : J) : (∑ i, if i ∈ A j then 1/((A j).card : ℝ) else 0) = 1 := by
    have hp : (0 : ℝ) < (A j).card := by exact_mod_cast card_pos.mpr (hn j)
    simp [hp.ne']
  simp only [he, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem law [Fintype I] (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (hl : 0 < l) (hm : ∀ j, l ≤ (A j).card) : Law (atom A) (rate A) (1/l) := by
  have hn (j : J) := card_pos.mp (hl.trans_le (hm j))
  let : Nonempty (Draw A) := ⟨fun j => ⟨(hn j).choose,(hn j).choose_spec⟩⟩
  have hs (i : I) : 0 ≤ rate A i := sum_nonneg fun _ _ => by split <;> positivity
  have he (i : I) (j : J) (hi : i ∈ A j) : rate A i = 1/(A j).card := by
    unfold rate
    rw [sum_eq_single j, ite_eq_left hi]
    · intro k _ h; exact ite_eq_right (fun hk => disjoint_left.mp (hd k j h) hk hi)
    · simp
  have hc (T : Finset I) : ((covers A T).card : ℝ) ≤ (∏ i ∈ T, rate A i) * Fintype.card (Draw A) := by
    induction T using Finset.induction_on with
    | empty => simp [covers]
    | insert i T hi ih =>
      rw [prod_insert hi,mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (hs i))
      by_cases hh : ∃ j, i ∈ A j
      · obtain ⟨j,hj⟩ := hh
        rw [he i j hj, one_div, inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast hl.trans_le (hm j))]
        exact_mod_cast free hd hj hi
      · have hz : covers A (insert i T) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨j,_,hj⟩ := mem_image.mp ((mem_filter.mp hx).2 (mem_insert_self ..))
          exact hh ⟨j,hj ▸ (x j).property⟩
        rw [hz, card_empty,Nat.cast_zero]
        exact mul_nonneg (hs i) (by positivity)
  constructor
  · intro U; exact expect_nonneg fun _ _ => by split <;> norm_num
  · simp only [atom, ← expect_sum_comm, sum_ite_eq, mem_univ, ite_true, expect_const univ_nonempty]
  · intro i
    refine ⟨hs i,?_⟩
    by_cases hh : ∃ j, i ∈ A j
    · obtain ⟨j,hj⟩ := hh
      rw [he i j hj]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm j)
    have hz (j : J) : i ∉ A j := fun hi => hh ⟨j,hi⟩
    simp [rate,hz]
  · positivity
  · intro T
    have hi (U : Finset I) : (if T ⊆ U then atom A U else 0) =
        𝔼 x : Draw A, if picked x = U then (if T ⊆ U then (1 : ℝ) else 0) else 0 := by
      by_cases ht : T ⊆ U <;> simp [ht,atom]
    simp only [hi, ← expect_sum_comm, sum_ite_eq, mem_univ, ite_true]
    rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_univ]
    exact (div_le_iff₀ (by positivity)).mpr (hc T)

end AllJump.Blocks
#check AllJump.Blocks.law
#print axioms AllJump.Blocks.law

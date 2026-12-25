module

public import RandomDense
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical
variable {r n m L : ℕ}

private lemma sample_pow (C B : Box n) :
    n^#C * #{p : Shuffle n | C.image p ⊆ B} ≤ (#B)^#C * Fintype.card (Shuffle n) := by
  have hb : #B ≤ n := by simpa using card_le_univ B
  have aux (k : ℕ) : n^k * (#B).descFactorial k ≤ (#B)^k * n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have sub : n*(#B-k) ≤ #B*(n-k) := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_comm n (#B)]
        have := Nat.mul_le_mul_right k hb
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
        mul_mul_mul_comm n, mul_mul_mul_comm (#B)]
      exact Nat.mul_le_mul sub ih
  have h := aux #C
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm ((#B)^#C)] at h
  have ratio := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show #C ≤ n by simpa using card_le_univ C))
  rw [mul_left_comm, sample C B rfl, ← mul_assoc, ← mul_assoc, mul_comm (n.choose #C)]
  exact Nat.mul_le_mul_right _ ratio

private def covers (C : Box n) (B : Fin r → Box n) : Pack r n :=
  univ.filter fun p => ∀ x ∈ C, ∃ j, p j x ∈ B j

private lemma covers_bound (C : Box n) (B : Fin r → Box n) :
    n^#C * #(covers C B) ≤ (∑ j, #(B j))^#C * Fintype.card (Matching r n) := by
  let T (f : C → Fin r) (j : Fin r) := (univ.filter fun x => f x = j).image (Subtype.val : C → Fin n)
  let P (f : C → Fin r) := Fintype.piFinset fun j =>
    univ.filter fun p : Shuffle n => (T f j).image p ⊆ B j
  have sub : covers C B ⊆ univ.biUnion P := by
    intro p hp
    have h (x : C) := (mem_filter.mp hp).2 x x.property
    choose f hf using h
    refine mem_biUnion.mpr ⟨f,mem_univ _,Fintype.mem_piFinset.mpr fun j =>
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← (mem_filter.mp hx).2]
    exact hf x
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le))
  have expansion : (∑ j, #(B j))^#C = ∑ f : C → Fin r, ∏ x, #(B (f x)) := by
    simpa using Fintype.prod_sum (κ := fun _ : C => Fin r) (fun _ j => #(B j))
  rw [mul_sum, expansion, sum_mul]
  apply sum_le_sum
  intro f _
  have split (w : Fin r → ℕ) : (∏ j, w j ^ #(T f j)) = ∏ x, w (f x) := by
    rw [← prod_fiberwise univ f (fun x => w (f x))]
    apply prod_congr rfl
    intro j _
    unfold T
    rw [card_image_of_injective _ Subtype.val_injective, ← prod_const]
    exact prod_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2.symm
  have h := prod_le_prod (s := univ) (fun j _ => sample_pow (T f j) (B j))
  rw [prod_mul_distrib, prod_mul_distrib, split (fun _ => n), split (fun j => #(B j))] at h
  unfold P
  rw [Fintype.card_piFinset]
  simpa [Matching] using h

private def anchor (i : Fin r) (p : Matching r n) : Matching r n :=
  fun j => if j = i then p i else (p i).symm.trans (p j)

private lemma anchor_inj (i : Fin r) : Function.Injective (anchor (n := n) i) := by
  intro p q h
  have hi : p i = q i := by simpa [anchor] using congrFun h i
  funext j
  by_cases hj : j = i
  · exact hj ▸ hi
  have he := congrFun h j
  simp only [anchor, ite_eq_right hj, hi] at he
  exact Equiv.ext fun x => by simpa using congrArg (fun e : Shuffle n => e (q i x)) he

/-- Union over the spared hole, retaining the actual total blocker budget. -/
theorem badMatching_exact (i : Fin r) (A : Box n) (S : Fin r → Box n)
    (hm : 2 ≤ m) (ha : #A = m) (hi : S i = univ \ A) :
    n^(m-1) * #(onePass S) ≤
      m * (∑ j ∈ univ.erase i, #(S j))^(m-1) * Fintype.card (Matching r n) := by
  let B : Fin r → Box n := fun j => if j = i then ∅ else S j
  have sumB : (∑ j, #(B j)) = ∑ j ∈ univ.erase i, #(S j) := by
    rw [← sum_erase_add univ (fun j => #(B j)) (mem_univ i), show #(B i) = 0 by simp [B], add_zero]
    exact sum_congr rfl fun j hj => by simp [B,(mem_erase.mp hj).1]
  let U := A.powersetCard (m-1)
  have hU : #U = m := by
    unfold U
    rw [card_powersetCard, ha, Nat.choose_symm (show 1 ≤ m by omega), Nat.choose_one_right]
  have hcard : #(onePass S) ≤ #(U.biUnion fun C => covers C B) := by
    apply card_le_card_of_injOn (anchor i) _ (anchor_inj i).injOn
    intro p hp
    let D := (misses p S).image (p i)
    have hd : #D ≤ 1 := card_image_le.trans (mem_filter.mp hp).2
    have hc : m-1 ≤ #(A \ D) := by
      have := le_card_sdiff D A
      omega
    obtain ⟨C,hC,hsize⟩ := exists_subset_card_eq hc
    refine mem_biUnion.mpr ⟨C,mem_powersetCard.mpr ⟨hC.trans sdiff_subset,hsize⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx
    obtain ⟨ha',hd'⟩ := mem_sdiff.mp (hC hx)
    by_contra! hn
    apply hd'
    refine mem_image.mpr ⟨(p i).symm x,mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩, (p i).apply_symm_apply x⟩
    by_cases hj : j = i
    · subst j
      simp [hi,ha']
    · simpa [anchor,B,hj] using hn j
  apply le_trans (Nat.mul_le_mul_left _ (hcard.trans card_biUnion_le))
  rw [mul_sum]
  calc
    _ ≤ ∑ _ ∈ U, (∑ j, #(B j))^(m-1) * Fintype.card (Matching r n) := by
      apply sum_le_sum
      intro C hC
      simpa only [(mem_powersetCard.mp hC).2] using covers_bound C B
    _ = _ := by rw [sum_const, smul_eq_mul, hU, sumB, mul_assoc]

theorem badMatching_bound (i : Fin r) (A : Box n) (S : Fin r → Box n)
    (hm : 2 ≤ m) (ha : #A = m) (hi : S i = univ \ A)
    (hs : ∑ j ∈ univ.erase i, #(S j) ≤ L*m) :
    n^(m-1) * #(onePass S) ≤ (2*L*m)^(m-1) * Fintype.card (Matching r n) := by
  apply (badMatching_exact i A S hm ha hi).trans
  rw [mul_assoc 2 L m, mul_pow]
  have h := Nat.lt_two_pow_self (n := m-1)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left hs _))

#check badMatching_exact
#print axioms badMatching_exact
#check badMatching_bound
#print axioms badMatching_bound
end SliceCore.LevelMatch

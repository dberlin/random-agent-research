module
public import ParityModel

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section

private theorem xor_of_ne {a b : Bool} (h : a ≠ b) : (a ^^ b) = true := by
  cases a <;> cases b <;> simp_all

/-- Eliminate one observation at a time. A collision witnessing that a bit is
    essential gives a translation flipping both that bit and the target. -/
private theorem extend_bits {n : ℕ} {K : Type} (A : (Fin n → Bool) → K → Bool)
    (aff : ∀ x y z k, A (fun a => x a ^^ y a ^^ z a) k = (A x k ^^ A y k ^^ A z k))
    (R : Finset K) (B : (Fin n → Bool) → Bool)
    (lin : ∀ x y z, B (fun a => x a ^^ y a ^^ z a) = (B x ^^ B y ^^ B z))
    (det : ∀ x y, (∀ k ∈ R, A x k = A y k) → B x = B y) :
    ∃ T ⊆ R, ∃ s : ℝ, s * s = 1 ∧ ∀ x, (∏ k ∈ T, -sgn (A x k)) = s * sgn (B x) := by
  induction R using Finset.induction_on generalizing B with
  | empty =>
    let z : Fin n → Bool := fun _ => false
    have sq : sgn (B z) * sgn (B z) = 1 := by cases B z <;> simp [sgn]
    refine ⟨∅, Subset.rfl, sgn (B z), sq, fun x => ?_⟩
    rw [prod_empty, det x z (by simp), sq]
  | @insert k R hk ih =>
    simp only [forall_mem_insert] at det
    by_cases drop : ∀ x y, (∀ j ∈ R, A x j = A y j) → B x = B y
    · obtain ⟨T, hT, h⟩ := ih B lin drop
      exact ⟨T, hT.trans (subset_insert k R), h⟩
    simp only [not_forall] at drop
    obtain ⟨u, v, same, diff⟩ := drop
    have flip := xor_of_ne (show A u k ≠ A v k from fun h => diff (det u v ⟨h, same⟩))
    let C := fun x => B x ^^ A x k
    have linC : ∀ x y z, C (fun a => x a ^^ y a ^^ z a) = (C x ^^ C y ^^ C z) := by
      intro x y z
      unfold C
      rw [lin, aff]
      simp only [Bool.xor_left_comm, Bool.xor_comm]
    have detC : ∀ x y, (∀ j ∈ R, A x j = A y j) → C x = C y := by
      intro x y agree
      by_cases h : A x k = A y k
      · simp only [C, det x y ⟨h, agree⟩, h]
      have neg : (!A x k) = A y k := by
        rw [← Bool.true_xor, ← xor_of_ne h, Bool.xor_comm (A x k), Bool.xor_assoc,
          Bool.xor_self, Bool.xor_false]
      have eq : B (fun a => u a ^^ v a ^^ x a) = B y := by
        apply det
        constructor
        · rw [aff, flip, Bool.true_xor, neg]
        · intro j hj
          rw [aff, same j hj, Bool.xor_self, Bool.false_xor, agree j hj]
      rw [lin, xor_of_ne diff, Bool.true_xor] at eq
      unfold C
      rw [← eq, ← neg]
      exact (by decide : ∀ a b : Bool, (a ^^ b) = ((!a) ^^ (!b))) _ _
    obtain ⟨T, hT, s, hs, rep⟩ := ih C linC detC
    refine ⟨insert k T, insert_subset_insert k hT, s, hs, fun x => ?_⟩
    rw [prod_insert (fun h => hk (hT h)), rep, mul_left_comm]
    unfold C
    cases A x k <;> cases B x <;> simp [sgn]

private def bitMask {m : ℕ} (U : Finset (Fin m)) : Mask m where
  val x := ∏ k ∈ U, -sgn (x.testBit k.val)
  zero := by simp [sgn]
  add x y := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    rw [Nat.testBit_xor]
    cases x.testBit k.val <;> cases y.testBit k.val <;> simp [sgn]
  trunc x := by
    apply prod_congr rfl
    intro k _
    simp [Nat.testBit_mod_two_pow, k.isLt]

/-- An input bit determined by affine addresses is a product of characters
    of the observed addresses, up to one constant sign. -/
theorem extend_mask {m n : ℕ} {J : Type} (E : (Fin n → Bool) → J → ℕ) (i : Fin n)
    (S : Finset J)
    (aff : ∀ x y z j, E (fun a => x a ^^ y a ^^ z a) j = E x j ^^^ E y j ^^^ E z j)
    (bound : ∀ x j, E x j < 2^m)
    (det : ∀ x y, (∀ j ∈ S, E x j = E y j) → x i = y i) :
    ∃ (f : J → Mask m) (s : ℝ), s*s = 1 ∧
      ∀ x, (∏ j ∈ S, (f j).val (E x j)) = s * sgn (x i) := by
  let A (x : Fin n → Bool) (p : J × Fin m) := (E x p.1).testBit p.2.val
  have lin : ∀ x y z p, A (fun a => x a ^^ y a ^^ z a) p = (A x p ^^ A y p ^^ A z p) := by
    intro x y z p
    simp only [A, aff, Nat.testBit_xor]
  have read : ∀ x y, (∀ p ∈ S ×ˢ univ, A x p = A y p) → x i = y i := by
    intro x y same
    apply det
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases h : k < m
    · exact same (j, ⟨k, h⟩) (mem_product.mpr ⟨hj, mem_univ _⟩)
    · have high (z : Fin n → Bool) : (E z j).testBit k = false := by
        rw [← Nat.mod_eq_of_lt (bound z j), Nat.testBit_mod_two_pow]
        simp [h]
      rw [high, high]
  obtain ⟨T, hT, s, hs, rep⟩ := extend_bits A lin (S ×ˢ univ) (fun x => x i)
    (fun _ _ _ => rfl) read
  refine ⟨fun j => bitMask (univ.filter fun k => (j, k) ∈ T), s, hs, fun x => ?_⟩
  have selected : ((S ×ˢ univ).filter fun p => p ∈ T) = T := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hT]
  rw [← rep, ← selected, prod_filter, prod_product]
  simp only [bitMask, prod_filter, A, selected]

#check extend_mask
#print axioms extend_mask
end
end PartialComposition.Secret.Linear.ParityPrice

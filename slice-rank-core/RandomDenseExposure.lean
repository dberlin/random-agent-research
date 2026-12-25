module

public import LevelMatchFamily
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

variable {r n : ℕ}

/-- No missed edge among the labels in `A`. -/
def noMiss (S : Fin r → Box n) (A : Box n) : Finset (Matching r n) :=
  univ.filter fun p => ∀ x ∈ A, x ∉ misses p S

private def available (S : Fin r → Box n) (A : Box n) (p : Matching r n) (i : Fin r) :=
  ((univ \ S i).image (p i).symm) \ A

private def switch (b : Fin n) (p : Matching r n) (x : Fin r → Fin n) : Matching r n :=
  fun i => (Equiv.swap b (x i)).trans (p i)

/-- Keep the exposed labels fixed. A choice of one unused hole per axis
can be moved onto `b`; recording the old labels makes this reversible. -/
private lemma switch_count (S : Fin r → Box n) (A : Box n) (b : Fin n) (hb : b ∉ A) :
    (∑ p ∈ noMiss S A, ∏ i, #(available S A p i)) ≤
    #((noMiss S A).filter fun p => b ∈ misses p S) * n^r := by
  let choices (p : Matching r n) := Fintype.piFinset (available S A p)
  let T := (noMiss S A).filter fun p => b ∈ misses p S
  have h : #((noMiss S A).sigma choices) ≤ #(T ×ˢ (univ : Finset (Fin r → Fin n))) := by
    apply card_le_card_of_injOn (fun z => (switch b z.1 z.2, z.2))
    · rintro ⟨p,x⟩ hz
      obtain ⟨hp,hx⟩ := mem_sigma.mp hz
      have hx' (i : Fin r) := mem_sdiff.mp (Fintype.mem_piFinset.mp hx i)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,mem_univ _⟩
      · refine mem_filter.mpr ⟨mem_univ _,fun a ha hmiss => ?_⟩
        apply (mem_filter.mp hp).2 a ha
        apply mem_filter.mpr
        refine ⟨mem_univ _,fun i => ?_⟩
        have ha₁ : a ≠ b := ne_of_mem_of_not_mem ha hb
        have ha₂ : a ≠ x i := ne_of_mem_of_not_mem ha (hx' i).2
        simpa only [switch, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha₁ ha₂]
          using (mem_filter.mp hmiss).2 i
      · refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
        obtain ⟨y,hy,he⟩ := mem_image.mp (hx' i).1
        change (p i).symm y = x i at he
        change p i (Equiv.swap b (x i) b) ∉ S i
        rw [Equiv.swap_apply_left, ← he, Equiv.apply_symm_apply]
        exact (mem_sdiff.mp hy).2
    · rintro ⟨p,x⟩ _ ⟨q,y⟩ _ e
      change (switch b p x,x) = (switch b q y,y) at e
      obtain ⟨he,rfl⟩ := Prod.mk.inj e
      have ep : p = q := by
        funext i
        apply Equiv.ext
        intro a
        simpa only [switch, Equiv.trans_apply, Equiv.swap_apply_self] using
          congrArg (fun u : Matching r n => u i (Equiv.swap b (x i) a)) he
      rw [ep]
  simpa only [card_sigma,choices,Fintype.card_piFinset,card_product,card_univ,
    Fintype.card_pi_const,Fintype.card_fin,T] using h

private lemma exposure_step {d : ℝ} (hd : 0 < d) (S : Fin r → Box n)
    (hS : ∀ i, 2*d*n ≤ ((n - #(S i) : ℕ) : ℝ)) (A : Box n) (hA : (#A : ℝ) ≤ d*n)
    (b : Fin n) (hb : b ∉ A) :
    (#(noMiss S (insert b A)) : ℝ) ≤ Real.exp (-(d^r)) * #(noMiss S A) := by
  let T := (noMiss S A).filter fun p => b ∈ misses p S
  have step : (d*n)^r * #(noMiss S A) ≤ (#T : ℝ) * (n : ℝ)^r := by
    have h := switch_count S A b hb
    have hr : (∑ p ∈ noMiss S A, ∏ i, (#(available S A p i) : ℝ)) ≤
        (#T : ℝ) * (n : ℝ)^r := by exact_mod_cast h
    refine le_trans ?_ hr
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun p _ => ?_
    have eq : (d*n)^r = ∏ _i : Fin r, (d*n) := by simp
    rw [eq]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    have hi : n - #(S i) ≤ #(available S A p i) + #A := by
      unfold available
      apply le_trans _ card_le_card_sdiff_add_card
      rw [card_image_of_injective _ (p i).symm.injective,card_sdiff_of_subset (subset_univ _)]
      simp
    have hi' : ((n - #(S i) : ℕ) : ℝ) ≤ (#(available S A p i) : ℝ) + #A := by
      exact_mod_cast hi
    linarith [hS i]
  have count : d^r * #(noMiss S A) ≤ (#T : ℝ) := by
    have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
    rw [mul_pow,mul_right_comm] at step
    exact le_of_mul_le_mul_right step (by positivity)
  have eq : noMiss S (insert b A) = (noMiss S A).filter (fun p => b ∉ misses p S) := by
    ext p
    simp [noMiss, and_comm]
  have split : (#T : ℝ) + #(noMiss S (insert b A)) = (#(noMiss S A) : ℝ) := by
    rw [eq]
    exact_mod_cast card_filter_add_card_filter_not (s := noMiss S A) (fun p => b ∈ misses p S)
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(d^r)))
    (Nat.cast_nonneg (α := ℝ) #(noMiss S A))]

/-- Under the uniform law on all independently labelled permutations,
each further exposure costs at least `d^r` of the surviving mass. -/
theorem dense_no_miss {d : ℝ} (hd : 0 < d) (S : Fin r → Box n)
    (hS : ∀ i, 2*d*n ≤ ((n - #(S i) : ℕ) : ℝ)) (A : Box n) (hA : (#A : ℝ) ≤ d*n) :
    (#(noMiss S A) : ℝ) ≤ Real.exp (-(d^r)) ^ #A * Fintype.card (Matching r n) := by
  induction A using Finset.induction_on with
  | empty => simp [noMiss]
  | @insert b A hb ih =>
    rw [card_insert_of_notMem hb] at hA ⊢
    have ha : (#A : ℝ) ≤ d*n := (Nat.cast_le.mpr (Nat.le_succ _)).trans hA
    apply (exposure_step hd S hS A ha b hb).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih ha) (Real.exp_pos _).le
#check dense_no_miss
#print axioms dense_no_miss
end SliceCore.LevelMatch

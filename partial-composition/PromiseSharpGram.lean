module

public import PromiseSharpRows
public import PromiseSharpTail

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ} {X : Type} [Fintype X]

abbrev Concrete (G : ℕ) := Example (100*G) (counts (G:=G))
abbrev Letters (G : ℕ) := Payload (dim (100*G) (counts (G:=G)))

variable (E : Concrete G)

def signs (x : Letters G) (i : Fin G) (j : Index (100*G)) :=
  sgn (E.frame.code x (some i,j))

lemma signed_diag (x : Letters G) (i : Fin G) : corr (signs E x i) (signs E x i) = 1 := by
  let _ : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  exact diagonal (fun z j => E.frame.code z (some i,j)) x

lemma signed_unit (x y : Letters G) (i : Fin G) : |corr (signs E x i) (signs E y i)| ≤ 1 := by
  let _ : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  exact Unbounded.PromiseCode.range (c:=fun z j => E.frame.code z (some i,j)) x
    (t:=signs E y i) (fun _ => (abs_sgn _).le)

lemma gram_decay {x y : Letters G} (s : Fin G) (changed : x s ≠ y s) (α : Fin G → ℕ) :
    |∏ i, corr (signs E x i) (signs E y i)^α i| ≤
      eps (100*G)^(∑ i ∈ univ.filter (s ≤ ·), α i) := by
  rw [abs_prod,sum_filter,← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  by_cases h : s ≤ i
  · rw [ite_eq_left h]
    exact pow_le_pow_left₀ (abs_nonneg _) (E.frame.cross (some i) (x:=x) (y:=y)
      ⟨s,(see_some _ _).mpr h,changed⟩) _
  rw [ite_eq_right h,pow_zero]
  exact pow_le_one₀ (abs_nonneg _) (signed_unit E x y i)

/-- Arbitrary injectively indexed completion sets are allowed. The low
coordinates that were frozen may already have been omitted from α. -/
theorem gram (c : X → Letters G) (inj : Function.Injective c) (r : ℕ)
    (common : ∀ x y (i : Fin G), i.val < r → c x i = c y i) (α : Fin G → ℕ)
    (orders : ∀ i : Fin G, r ≤ i.val → counts i ≤ ∑ j ∈ univ.filter (i ≤ ·), α j)
    (x : X) : ∑ y, |∏ i, corr (signs E (c x) i) (signs E (c y) i)^α i| ≤ 2 := by
  apply row_sum c inj x
  · simp [signed_diag]
  intro y ne
  let diff := univ.filter (fun i => c x i ≠ c y i)
  have non : diff.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp (inj.ne ne.symm)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let s := diff.min' non
  have changed : c x s ≠ c y s := (mem_filter.mp (min'_mem diff non)).2
  have agree (i) (hi : i < s) : c x i = c y i := by
    by_contra no
    exact hi.not_ge (min'_le diff i (mem_filter.mpr ⟨mem_univ _,no⟩))
  have visible : r ≤ s.val := le_of_not_gt fun lo => changed (common x y s lo)
  have expo := (suffix_dimensions s).trans (Nat.mul_le_mul_left _ (orders s visible))
  apply (gram_decay E s changed α).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (toll_bound _ _ s agree) (by positivity))
  unfold eps
  rw [← mul_inv,← pow_add,← pow_mul,inv_pow,← pow_mul,← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by
    simpa only [Nat.mul_assoc] using expo))

end PartialComposition.Sharp

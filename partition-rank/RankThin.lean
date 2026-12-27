module

public import RankMarks

@[expose] public section
noncomputable section
namespace PartitionRank.Thin
open Classical Finset MvPolynomial

variable {X F : Type*} [Field F]

def mask (x : X → F) (s : Finset X) (i : X) : F := if i ∈ s then x i else 0

private theorem project (x : X → F) (s : Finset X) (a : X →₀ ℕ) (c : F) :
    eval (mask x s) (monomial a c) =
      if a.support ⊆ s then eval x (monomial a c) else 0 := by
  rw [eval_monomial,eval_monomial]
  split
  next h =>
    unfold Finsupp.prod
    apply congrArg (c * ·)
    apply prod_congr rfl
    intro i hi
    simp [mask,h hi]
  next h =>
    obtain ⟨i,hi,ne⟩ := not_subset.mp h
    have z : mask x s i ^ a i = 0 := by
      rw [mask,ite_eq_right ne,zero_pow (Finsupp.mem_support_iff.mp hi)]
    unfold Finsupp.prod
    rw [prod_eq_zero hi z,mul_zero]

/-- This thinning does not require an infinite field. Group monomials by
support before picking a minimal surviving group, so coincident polynomial
functions over small fields cause no problem. -/
theorem thin (x : X → F) (p : MvPolynomial X F) (h : eval x p ≠ 0) :
    ∃ s : Finset X, s.card ≤ p.totalDegree ∧ eval (mask x s) p ≠ 0 := by
  let f (a : X →₀ ℕ) := eval x (monomial a (p.coeff a))
  let S := p.support.image Finsupp.support
  let g (s : Finset X) := ∑ a ∈ p.support, if a.support = s then f a else 0
  have ne : ∑ s ∈ S, g s ≠ 0 := by
    unfold g
    rw [sum_comm]
    have e : ∑ a ∈ p.support, ∑ s ∈ S, (if a.support = s then f a else 0) = eval x p := by
      calc
        _ = ∑ a ∈ p.support, f a := sum_congr rfl fun a ha => by
          simp [S,show a.support ∈ p.support.image Finsupp.support from mem_image_of_mem _ ha]
        _ = _ := by unfold f; rw [← map_sum,← as_sum p]
    rwa [e]
  obtain ⟨s,hs,hs'⟩ := exists_ne_zero_of_sum_ne_zero ne
  have hn : (S.filter (fun t => g t ≠ 0)).Nonempty := ⟨s,mem_filter.mpr ⟨hs,hs'⟩⟩
  obtain ⟨t,ht,lo⟩ := exists_min_image _ Finset.card hn
  obtain ⟨ht,nt⟩ := mem_filter.mp ht
  refine ⟨t,?_,?_⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    apply le_trans _ (le_totalDegree ha)
    change a.support.card ≤ ∑ i ∈ a.support, a i
    simpa only [sum_const,smul_eq_mul,mul_one,Nat.cast_id] using
      (sum_le_sum (s := a.support) (fun i hi => Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp hi)))
  · have e : eval (mask x t) p = ∑ s ∈ S, if s ⊆ t then g s else 0 := by
      calc
        _ = ∑ a ∈ p.support, if a.support ⊆ t then f a else 0 := by
          simp_rw [f,← project x t]; rw [← map_sum,← as_sum p]
        _ = _ := by
          unfold g
          have e (s : Finset X) : (if s ⊆ t then ∑ a ∈ p.support,
              (if a.support = s then f a else 0) else 0) =
              ∑ a ∈ p.support, if s ⊆ t then (if a.support = s then f a else 0) else 0 := by
            by_cases hst : s ⊆ t <;> simp [hst]
          simp only [e]
          rw [sum_comm]
          apply sum_congr rfl
          intro a ha
          rw [sum_eq_single_of_mem a.support (mem_image_of_mem _ ha)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
    rw [e,sum_eq_single_of_mem t ht]
    · simpa using nt
    · intro b hb ne
      split
      next sub =>
        by_contra hn
        exact not_lt.mpr (lo b (mem_filter.mpr ⟨hb,hn⟩))
          (card_lt_card ⟨sub,fun h => ne (Subset.antisymm sub h)⟩)
      next => rfl

end PartitionRank.Thin
end

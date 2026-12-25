module
public import ParityExtend
public import ParityStep

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N : ℕ}

private def choices (N : ℕ) := (bitIndex N (plan N)).trans (unpack N (plan N))

private theorem record_key (large : 16 ≤ depth N) (x : Input N) (j : Position N) :
    record large x j = keyAt (valid large) (plan N) (choices N x) (position N (plan N) j) :=
  (materialize_spec (valid large) (plan N) (choices N x)).2 j

private theorem record_lt (large : 16 ≤ depth N) (x : Input N) (j : Position N) :
    record large x j < 2^labels N := by
  obtain ⟨_,_,_,_,chain,total,_⟩ := plan_spec large
  rw [record_key]
  exact (key_lt _ _ _ _).trans (label_room large total.le chain)

private theorem indexed (large : 16 ≤ depth N) (d : ℕ) :
    witness (valid large) (plan N) (leaf N) d ↔
    ∃ (f : Position N → Mask (labels N)) (c : Position N → ℕ) (s : ℝ),
      (∀ j, leaf N (f j) (c j)) ∧ (∑ j, c j) ≤ d ∧ s*s = 1 ∧
      ∀ x : Input N, (∏ j, (f j).val (record large x j)) = s * sgn (x (seed N)) := by
  let e := position N (plan N)
  have sites_eq : sites N (plan N) = univ.map e.toEmbedding := (sites_map _).symm
  have col (x : Input N) : colorAt N (plan N) (choices N x) = x (seed N) := record_color large x
  constructor
  · rintro ⟨f,c,s,pay,size,ss,ans⟩
    rw [sites_eq,sum_map] at size
    refine ⟨fun j => f (e j),fun j => c (e j),s,fun j => pay (e j),size,ss,?_⟩
    intro x
    have h := ans (choices N x)
    rw [sites_eq,prod_map,col] at h
    simp_rw [record_key]
    exact h
  · rintro ⟨f,c,s,pay,size,ss,ans⟩
    refine ⟨fun p => f (e.symm p),fun p => c (e.symm p),s,fun p => pay _,?_,ss,?_⟩
    · simpa only [sites_eq,sum_map,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using size
    · intro a
      obtain ⟨x,rfl⟩ := (choices N).surjective a
      rw [sites_eq,prod_map,col]
      simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply,record_key,e] using ans x

/-- The recurrence starts at unit price per address, not per address bit.
    Its root answer is exact at every budget, including budget zero. -/
theorem exact_price (large : 16 ≤ depth N) (d : ℕ) :
    solve (valid large) (plan N) (leaf N) d ↔ Recovers large d := by
  rw [solve_iff, indexed large d]
  constructor
  · rintro ⟨f,c,s,pay,size,ss,ans⟩
    let S := univ.filter (fun j => c j = 1)
    have count : S.card ≤ d := by
      calc
        S.card = ∑ _j ∈ S, 1 := by simp
        _ = ∑ j ∈ S, c j := sum_congr rfl fun _ hj => (mem_filter.mp hj).2.symm
        _ ≤ ∑ j, c j := sum_le_sum_of_subset (subset_univ _)
        _ ≤ d := size
    refine ⟨S,count,?_⟩
    apply affine_zero_leaf_predictor _ _ _ (record_affine large)
    intro x agree
    let z : Input N := fun _ => false
    have eq : s * sgn (x (seed N)) = s * sgn (z (seed N)) := by
      rw [← ans x, ← ans z]
      apply prod_congr rfl
      intro j hj
      rcases pay j with one | ⟨_,free⟩
      · exact congrArg (f j).val (agree j (mem_filter.mpr ⟨hj,one⟩))
      · rw [free,free]
    cases h : x (seed N)
    · rfl
    · simp [h,z,sgn] at eq
      nlinarith
  · rintro ⟨S,size,F,predict,_⟩
    have det (x y : Input N) (eq : ∀ j ∈ S, record large x j = record large y j) :
        x (seed N) = y (seed N) := by
      rw [← predict x, ← predict y]
      exact congrArg F (funext fun j => eq j.val j.property)
    obtain ⟨f,s,ss,ans⟩ := extend_mask (record large) (seed N) S (record_affine large)
      (record_lt large) det
    refine ⟨fun j => if j ∈ S then f j else unit _,fun j => if j ∈ S then 1 else 0,s,?_,?_,ss,?_⟩
    · intro j
      by_cases hj : j ∈ S
      · exact Or.inl (ite_eq_left hj)
      · simp only [hj,ite_false]; exact Or.inr ⟨rfl,fun _ => rfl⟩
    · simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one] using size
    · intro x
      refine Eq.trans ?_ (ans x)
      have h := prod_ite_mem univ S (fun j => (f j).val (record large x j))
      rw [univ_inter] at h
      refine Eq.trans ?_ h
      apply prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
      · simp only [hj, ite_false]; rfl

#check exact_price
#print axioms exact_price
end
end PartialComposition.Secret.Linear.ParityPrice

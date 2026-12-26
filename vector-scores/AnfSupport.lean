module

public import Mathlib

@[expose] public section

namespace VectorScores

open Finset
open scoped Classical

variable {I B : Type*}

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

/-- Over the binary field, subset summation is its own inverse. -/
theorem subset_sum_twice (s : Finset I) (f : Finset I → ZMod 2) :
    ∑ T ∈ s.powerset, ∑ J ∈ T.powerset, f J = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, ih]
    have h : ∀ T ∈ s.powerset, a ∉ T := fun T hT h => ha (mem_powerset.mp hT h)
    rw [sum_congr rfl (fun T hT => sum_powerset_insert (h T hT) f), sum_add_distrib,
      ih, ih (fun J => f (insert a J)), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem binary_sum (s : Finset I) (v : I → B → ZMod 2) (D : I → ZMod 2) :
    ∑ i ∈ s, D i • v i = ∑ i ∈ s.filter (fun i => D i = 1), v i := by
  rw [sum_filter]
  exact sum_congr rfl fun i _ => by rcases bit_cases (D i) with h | h <;> simp [h]

variable [Fintype B] (v : I → B → ZMod 2) (c : B → ZMod 2)

/-- Parity of the subsets of T whose vector sum is c. -/
noncomputable def anfCoeff (T : Finset I) : ZMod 2 :=
  ∑ J ∈ T.powerset, if ∑ i ∈ J, v i = c then 1 else 0

omit [Fintype B] in
private theorem dependent_subset (T : Finset I)
    (h : ¬ LinearIndependent (ZMod 2) (fun i : T => v i)) :
    ∃ K ⊆ T, K ≠ ∅ ∧ ∑ i ∈ K, v i = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi⟩ := h
  let D : I → ZMod 2 := fun j => if hj : j ∈ T then g ⟨j, hj⟩ else 0
  refine ⟨T.filter (fun j => D j = 1), filter_subset _ _, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mp
    exact ⟨i, mem_filter.mpr ⟨i.property, by simpa [D] using (bit_cases (g i)).resolve_left hi⟩⟩
  · rw [← binary_sum, sum_subtype T (p := fun j => j ∈ T) (F := inferInstance) (fun _ => Iff.rfl)]
    simpa [D] using hg

omit [Fintype B] in
private theorem sum_toggle (J K : Finset I) :
    ∑ i ∈ symmDiff J K, v i = (∑ i ∈ J, v i) + ∑ i ∈ K, v i := by
  have e : symmDiff J K = (J ∪ K) \ (J ∩ K) := by
    ext i
    simp only [Finset.mem_symmDiff, mem_sdiff, mem_union, mem_inter]
    tauto
  have h : J ∩ K ⊆ J ∪ K := inter_subset_left.trans subset_union_left
  rw [e, ← sum_union_inter, ← sum_sdiff h, add_assoc]
  have hz : (∑ i ∈ J ∩ K, v i) + (∑ i ∈ J ∩ K, v i) = 0 := by
    ext b
    exact CharTwo.add_self_eq_zero _
  rw [hz, add_zero]

/-- Toggling a nonempty zero-sum subset cancels every solution in pairs. -/
theorem anfCoeff_eq_zero (T : Finset I)
    (h : ¬ LinearIndependent (ZMod 2) (fun i : T => v i)) : anfCoeff v c T = 0 := by
  obtain ⟨K, hK, hn, hz⟩ := dependent_subset v T h
  unfold anfCoeff
  apply sum_involution (fun J _ => symmDiff J K)
  · intro J _
    rw [sum_toggle, hz, add_zero, CharTwo.add_self_eq_zero]
  · intro J _ _ he
    apply hn
    exact symmDiff_right_inj.mp (show symmDiff J K = symmDiff J ∅ by simpa using he)
  · intro J hJ
    exact mem_powerset.mpr (symmDiff_subset_union.trans (union_subset (mem_powerset.mp hJ) hK))
  · exact fun J _ => symmDiff_symmDiff_cancel_right K J

/-- The binary vector equality test has ANF supported on independent families. -/
theorem independent_support_anf [Fintype I] (D : I → ZMod 2) :
    (if ∑ i, D i • v i = c then (1 : ZMod 2) else 0) =
      ∑ T ∈ (univ : Finset I).powerset with LinearIndependent (ZMod 2) (fun i : ↥(T : Finset I) => v i),
        anfCoeff v c T * ∏ i ∈ T, D i := by
  let S := univ.filter (fun i => D i = 1)
  have hm (T : Finset I) : (∏ i ∈ T, D i) = if T ⊆ S then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun i hi => (mem_filter.mp (h hi)).2
    · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
      exact prod_eq_zero hi ((bit_cases (D i)).resolve_right fun he =>
        hn (mem_filter.mpr ⟨mem_univ _, he⟩))
  rw [sum_filter_of_ne (fun T _ h => by
    by_contra hn
    exact h (by rw [anfCoeff_eq_zero v c T hn, zero_mul])), binary_sum]
  have hs : (univ : Finset I).powerset.filter (fun T => T ⊆ S) = S.powerset := by
    ext T
    simp
  change (if ∑ i ∈ S, v i = c then (1 : ZMod 2) else 0) = _
  rw [← subset_sum_twice S (fun J => if ∑ i ∈ J, v i = c then 1 else 0)]
  change ∑ T ∈ S.powerset, anfCoeff v c T = _
  rw [← hs, sum_filter]
  apply sum_congr rfl
  intro T _
  rw [hm]
  split <;> simp

end VectorScores

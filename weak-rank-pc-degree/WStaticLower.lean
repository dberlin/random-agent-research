module

public import WFiltered
public import WStatic

@[expose] public section

/-! The projected certificate has outer degree at most r. Evaluating the
resulting polynomial identity on the prescribed constant matrix is impossible. -/
namespace WeakRank
open MvPolynomial Finset Fischer
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {m r D : ℕ}

theorem ns_lower (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (hp : NS A r D 1) :
    2*r+2 ≤ D := by
  by_contra! hD
  obtain ⟨q,hq,h1⟩ := hp
  have hsmall (a : Ix m) : (q a).totalDegree < 2*r := by
    have h := Drop.coefficient (d := 2*r-1) A hr a (q a) ((hq a).trans (by omega))
    omega
  choose P hP he using fun a => filtered_project (hsmall a)
  let term := fun a : Ix m => P a * (X a - C (A a.1 a.2))
  have ht : (∑ a, term a).totalDegree ≤ r := by
    refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h := totalDegree_sub_C_le (X a) (A a.1 a.2)
    rw [totalDegree_X] at h
    exact (Nat.add_le_add_left h _).trans (hP a)
  have hid : (1 : MvPolynomial (Ix m) K) - ∑ a, term a = 0 := by
    apply Fischer.unique ((totalDegree_sub _ _).trans (max_le (by simp) ht)) (le_refl r)
    intro Q hQ
    have heq : pair (substG K m r (∑ a, term a)) (substG K m r Q) =
        pair 1 (substG K m r Q) := by
      rw [map_sum,h1,Fischer.sum_pair,Fischer.sum_pair]
      exact sum_congr rfl fun a _ => equation_pair A a (q a) (P a) hr (he a) Q hQ
    rw [map_sub,map_one,sub_eq_add_neg,← neg_one_smul K (substG K m r (∑ a, term a)),
      commute,pair_add,pair_smul,commute (substG K m r Q) (substG K m r (∑ a, term a)),
      heq,commute]
    ring
  have hv := congrArg (eval (fun a : Ix m => A a.1 a.2)) (sub_eq_zero.mp hid)
  simp [term] at hv

/-- Exact static degree in characteristic zero, with all ranks, dimensions
and constant matrices quantified. -/
theorem ns_exact (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (ha : r < A.rank) :
    NS A r D 1 ↔ 2*r+2 ≤ D := by
  refine ⟨ns_lower A hr,fun hD => ?_⟩
  obtain ⟨q,hq,he⟩ := ns_upper A hr ha
  exact ⟨q,fun a => (hq a).trans hD,he⟩

#print axioms ns_lower
#print axioms ns_exact
end
end WeakRank

module

public import RankRays

@[expose] public section
noncomputable section
namespace PartitionRank.Cube
open Classical Finset MvPolynomial

variable {I X F : Type*} [DecidableEq I] [Field F] [Fintype X] [Fintype I]


def partialWeight (z : I → X → F) (s : List I) (w x : I → X) :=
  if ∀ i, i ∉ s → x i = w i then ∏ i ∈ s.toFinset, z i (x i) else 0

theorem contraction_aux (z : I → X → F) (s : List I) (hs : s.Nodup)
    (w : I → X) (p : Poly I X F) : jet z s p =
    ∑ x : I → X, partialWeight z s w x * eval 0 ((polynomialDirections I X F).mixed s x p) := by
  induction s generalizing w p with
  | nil =>
    simp [partialWeight,← funext_iff,Directions.mixed,jet,ite_mul]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    rw [jet]
    have e (a : X) := ih hs (Function.update w i a) (pderiv (i,a) p)
    simp only [e,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single (x i)]
    · have eq : (∀ j, j ∉ s → x j = Function.update w i (x i) j) ↔
          ∀ j, j ∉ i :: s → x j = w j := by
        constructor
        · intro h j hj
          obtain ⟨ne,notmem⟩ := not_or.mp (mt List.mem_cons.mpr hj)
          simpa [ne] using h j notmem
        · intro h j hj
          by_cases ne : j = i
          · subst j; simp
          · rw [Function.update_of_ne ne]; exact h j (by simp [ne,hj])
      have weight : partialWeight z (i :: s) w x = z i (x i) *
          partialWeight z s (Function.update w i (x i)) x := by
        simp only [partialWeight,eq,List.toFinset_cons,prod_insert (by simpa using hi : i ∉ s.toFinset),
          mul_ite,mul_zero]
      rw [weight,mul_assoc,Directions.mixed]
      rfl
    · intro a _ ne
      have bad : ¬ ∀ j, j ∉ s → x j = Function.update w i a j := by
        intro h; exact ne (by simpa using (h i hi).symm)
      simp only [partialWeight,ite_eq_right bad,zero_mul,mul_zero]
    · exact fun h => (h (mem_univ _)).elim

/-- Entrywise derivatives assembled as a table really evaluate on arbitrary
vectors to the mixed Taylor coefficient of the polynomial along them. -/
theorem contraction (o : X) (z : I → X → F) (p : Poly I X F) :
    jet z univ.toList p = ∑ x : I → X, (∏ i, z i (x i)) *
      eval 0 ((polynomialDirections I X F).mixed univ.toList x p) := by
  rw [contraction_aux z _ (nodup_toList _) (fun _ => o)]
  simp [partialWeight]

end PartitionRank.Cube
end

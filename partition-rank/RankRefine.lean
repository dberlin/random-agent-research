module

public import RankSparse

@[expose] public section
noncomputable section
namespace PartitionRank.Chart.System
open Classical Finset MvPolynomial

variable {k : ℕ} {J F X : Type*} [Field F] [Fintype X] (E : System k J X F)

abbrev Index := {j : J × Finset (Fin k) // j.2 ⊆ E.s j.1 ∧ j.2.Nonempty}

def refineAt (a : Fin k → X → F) : System k E.Index X F where
  s j := j.val.2
  nonempty j := j.property.2
  a j y := E.a j.val.1 y * ∏ i ∈ E.s j.val.1 \ j.val.2, a i (y i)

omit [Field F] [Fintype X] in
theorem count_index [Fintype J] : Fintype.card E.Index ≤ Fintype.card J * 2^k := by
  have h := Fintype.card_le_of_injective (Subtype.val : E.Index → J × Finset (Fin k))
    Subtype.val_injective
  simpa using h

/-- Multilinear refinement at a solution works for independent increments
in every slot, not only the equal-parameter line. -/
theorem refined {a x : Fin k → X → F} (ha : E.Solves (RingHom.id F) a)
    (hx : (E.refineAt a).Solves (RingHom.id F) x) (u : Fin k → F) :
    E.Solves (RingHom.id F) (fun i b => u i * x i b + a i b) := by
  intro j
  simp only [RingHom.id_apply,prod_add,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t ht
  by_cases h : t.Nonempty
  · let l : E.Index := ⟨(j,t),mem_powerset.mp ht,h⟩
    have e : ∑ y, (E.a j y * ∏ i ∈ E.s j \ t, a i (y i)) * ∏ i ∈ t, x i (y i) = 0 := hx l
    refine Eq.trans ?_ ((congrArg ((∏ i ∈ t, u i) * ·) e).trans (mul_zero _))
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    rw [prod_mul_distrib]; ring
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using ha j

theorem zero : E.Solves (RingHom.id F) 0 := by
  intro j
  apply sum_eq_zero
  intro y _
  obtain ⟨i,hi⟩ := E.nonempty j
  rw [prod_eq_zero hi (by rfl),mul_zero]

/-- Thin a solution keeping an arbitrary separately low-degree polynomial
witness nonzero. This also works when its formal degree exceeds the field size. -/
theorem thin [Fintype J] (A : Fin k → Set X) (a : Fin k → X → F)
    (ha : Supported A a) (sol : E.Solves (RingHom.id F) a)
    (f : (Fin k → X → F) → F) (ne : f a ≠ 0) (d : ℕ)
    (sym : ∀ (z : Fin k → X → F) (i : Fin k) (L : (X → F) →ₗ[F] X → F),
      ∃ p : MvPolynomial X F, p.totalDegree ≤ d ∧ ∀ y, eval y p = f (Function.update z i (L y)))
    (s : Finset (Fin k)) :
    ∃ w : Fin k → X → F, Supported A w ∧ E.Solves (RingHom.id F) w ∧ f w ≠ 0 ∧
      ∀ t ∈ s, ∃ P : Finset X, P.card ≤ Fintype.card J + d ∧ ∀ x, x ∉ P → w t x = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨a,ha,sol,ne,by simp⟩
  | insert t s ht ih =>
    obtain ⟨w,hw,hsol,hne,small⟩ := ih
    obtain ⟨ker,fixed⟩ := E.kernel w t hsol
    obtain ⟨v,P,card,off,supp,kernel,good⟩ := Thin.kernel_point _ _ (A t) (w t)
      (hw t) ker (fun y => f (Function.update w t y)) (by simpa using hne) d (sym w t)
    refine ⟨Function.update w t v,?_,fixed v kernel,good,?_⟩
    · intro i x h
      by_cases e : i = t
      · subst i; rw [Function.update_self]; exact supp x h
      · rw [Function.update_of_ne e]; exact hw i x h
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨P,card.trans (Nat.add_le_add (card_filter_le _ _) le_rfl),off⟩
      · rw [Function.update_of_ne (show i ≠ t by rintro rfl; contradiction)]
        exact small i hi

end PartitionRank.Chart.System
end

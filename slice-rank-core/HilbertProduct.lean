import HilbertFilter

noncomputable section
namespace SliceCore.Block.Rectangular.HilbertSeries
open Classical Finset MvPolynomial
open scoped Pointwise

variable {V F : Type} [Field F]

/-- Keep only the distinct variables chosen from the successive factors.
The squarefree part divides the choice product even for repeated choices. -/
private theorem choices (F : Type) [Field F] (L : List (Finset V)) :
    ∃ S : Set (MvPolynomial V F),
      (L.map (coordinateIdeal F)).prod = Ideal.span S ∧
      ∀ p ∈ S, ∃ T : Finset V, (∏ v ∈ T, X v) ∣ p ∧ ∀ C ∈ L, ∃ v ∈ C, v ∈ T := by
  induction L with
  | nil =>
    refine ⟨{1}, by simp, ?_⟩
    rintro p -
    exact ⟨∅, by simp, by simp⟩
  | cons C L ih =>
    obtain ⟨S,hs,ok⟩ := ih
    refine ⟨(X '' (C : Set V)) * S, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hs, coordinateIdeal, Ideal.span_mul_span]
    rintro _ ⟨_, ⟨v,hv,rfl⟩, p, hp, rfl⟩
    obtain ⟨T,div,hit⟩ := ok p hp
    refine ⟨insert v T, ?_, ?_⟩
    · by_cases h : v ∈ T
      · rw [insert_eq_of_mem h]
        exact div.trans (dvd_mul_left _ _)
      rw [prod_insert h]
      exact mul_dvd_mul_left _ div
    intro D hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨v,hv,mem_insert_self _ _⟩
    obtain ⟨w,hw,hw'⟩ := hit D hd
    exact ⟨w,hw,mem_insert_of_mem hw'⟩

variable [Fintype V]

/-- The product over all vertex covers lies in the edge ideal. It suffices
that each cover occur at least once; no irredundancy assumption is needed. -/
theorem product_le (I : Ideal (MvPolynomial V F)) (E : Set (Finset V))
    (rows : ∀ e ∈ E, (∏ v ∈ e, X v) ∈ I) (L : List (Finset V))
    (all : ∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ e, v ∈ C) → C ∈ L) :
    (L.map (coordinateIdeal F)).prod ≤ I := by
  obtain ⟨S,eq,ok⟩ := choices F L
  rw [eq, Ideal.span_le]
  intro p hp
  obtain ⟨T,div,hit⟩ := ok p hp
  have sub : ∃ e ∈ E, e ⊆ T := by
    by_contra! bad
    have mem := all Tᶜ fun e he => by
      obtain ⟨v,hv,h⟩ := not_subset.mp (bad e he)
      exact ⟨v,hv,mem_compl.mpr h⟩
    obtain ⟨v,hv,h⟩ := hit _ mem
    exact mem_compl.mp hv h
  obtain ⟨e,he,inc⟩ := sub
  exact I.mem_of_dvd ((prod_dvd_prod_of_subset e T X inc).trans div) (rows e he)

#check product_le
#print axioms product_le
end SliceCore.Block.Rectangular.HilbertSeries

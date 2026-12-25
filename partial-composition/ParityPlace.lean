module
public import ParityFields

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical

theorem fill_odd {ι A : Type} (S T : Finset ι) (size : T.card ≤ S.card)
    (par : T.card % 2 = S.card % 2) (f : ι → A) (a : A) (cost : A → ℕ)
    (sign : A → ℕ → ℝ) (sq : ∀ x, sign a x * sign a x = 1) :
    ∃ g : ι → A, (∀ i ∈ S, g i = a ∨ ∃ j ∈ T, g i = f j) ∧
      (∑ i ∈ S, cost (g i)) = (∑ i ∈ T, cost (f i)) + (S.card-T.card)*cost a ∧
      ∀ x, ∏ i ∈ S, sign (g i) x = ∏ j ∈ T, sign (f j) x := by
  obtain ⟨U, sub, card⟩ := exists_subset_card_eq size
  let e : U ≃ T := Fintype.equivOfCardEq (by simpa using card)
  let g := fun i => if h : i ∈ U then f (e ⟨i, h⟩) else a
  have onU (i : U) : g i = f (e i) := dite_eq_left i.property
  have offU (i : ι) (hi : i ∈ S \ U) : g i = a := dite_eq_right (mem_sdiff.mp hi).2
  have rest : (S \ U).card = S.card - T.card := by rw [card_sdiff_of_subset sub, card]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i _
    by_cases h : i ∈ U
    · exact Or.inr ⟨_, (e ⟨i, h⟩).property, onU ⟨i, h⟩⟩
    · exact Or.inl (dite_eq_right h)
  · have placed : ∑ i ∈ U, cost (g i) = ∑ j ∈ T, cost (f j) := by
      rw [← sum_attach, ← sum_attach T]
      exact sum_equiv e (by simp) (fun i _ => congrArg cost (onU i))
    rw [← sum_sdiff sub, add_comm, placed]
    congr 1
    rw [sum_congr rfl (fun i hi => congrArg cost (offU i hi)), sum_const, rest, smul_eq_mul]
  · intro x
    have placed : ∏ i ∈ U, sign (g i) x = ∏ j ∈ T, sign (f j) x := by
      rw [← prod_attach, ← prod_attach T]
      exact prod_equiv e (by simp) (fun i _ => congrArg (fun b => sign b x) (onU i))
    have even : S.card - T.card = 2 * ((S.card - T.card) / 2) := by omega
    rw [← prod_sdiff sub, placed,
      prod_congr rfl (fun i hi => congrArg (fun b => sign b x) (offU i hi)),
      prod_const, rest, even, pow_mul, pow_two, sq, one_pow, one_mul]

#check fill_odd
#print axioms fill_odd
end PartialComposition.Secret.Linear.ParityPrice

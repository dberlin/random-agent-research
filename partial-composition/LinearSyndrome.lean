module
public import LinearColumns

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section

private theorem label_expansion {M : Type} [Fintype M] (b y : M → Bool) :
    (if y = b then (2 : ℝ) ^ Fintype.card M else 0) - 1 =
      ∑ v ∈ (univ : Finset M).powerset.erase ∅,
        (∏ j ∈ v, sgn (b j)) * ∏ j ∈ v, sgn (y j) := by
  have h : (if y = b then (2 : ℝ) ^ Fintype.card M else 0) =
      ∏ j, (sgn (b j) * sgn (y j) + 1) := by
    split
    · subst y
      have e (a : Bool) : sgn a * sgn a + 1 = 2 := by cases a <;> norm_num [sgn]
      simp [e]
    · rename_i hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      symm
      apply prod_eq_zero (mem_univ j)
      cases hb : b j <;> cases hy : y j <;> simp_all [sgn]
  rw [h, prod_add, sum_erase_eq_sub (by simp)]
  simp [prod_mul_distrib]

/-- A label decoder whose centered fiber indicators expand into signed products,
each balanced in at least a quarter of the groups. -/
theorem exists_encoder (M T A S : Type) [Fintype M] [Fintype T] [Fintype A] [Fintype S]
    (hk : 128 * Fintype.card M ≤ Fintype.card T) (hd : 4 ∣ Fintype.card T)
    (hp : 0 < Fintype.card T) (he : Even (Fintype.card A))
    (hs : Fintype.card S = 2 ^ Fintype.card M) :
    ∃ (decode : (T → A) → S) (w : Finset M → T → A → ℝ) (c : S → Finset M → ℝ),
      (∀ v i a, |w v i a| = 1) ∧ (∀ s v, |c s v| = 1) ∧
      (∀ v : Finset M, v.Nonempty → Fintype.card T / 4 ≤ #{i | ∑ a, w v i a = 0}) ∧
      (∃ (β : A → Bool) (read : (T → Bool) → S), ∀ x, decode x = read (β ∘ x)) ∧
      ∀ s x, (if decode x = s then (Fintype.card S : ℝ) else 0) - 1 =
        ∑ v ∈ (univ : Finset M).powerset.erase ∅, c s v * ∏ i, w v i (x i) := by
  obtain ⟨H, hH⟩ := exists_columns M T hk hd hp
  let e : A ≃ Bool × Fin (Fintype.card A / 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_div_cancel' he.two_dvd])
  let l : S ≃ (M → Bool) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, hs])
  let f (j : M) (i : T) (a : A) : ℝ := if (e a).1 then sgn (H i j) else 1
  have hf (j i a) : |f j i a| = 1 := by unfold f; split <;> simp [abs_sgn]
  let y (x : T → A) (j : M) := decide ((∏ i, f j i (x i)) = 1)
  have hy (x : T → A) (j : M) : sgn (y x j) = ∏ i, f j i (x i) := by
    have h : |∏ i, f j i (x i)| = |(1 : ℝ)| := by simp [abs_prod, hf]
    rcases eq_or_eq_neg_of_abs_eq h with h | h <;> norm_num [y, sgn, h]
  let w (v : Finset M) (i : T) (a : A) := ∏ j ∈ v, f j i a
  refine ⟨fun x => l.symm (y x), w, fun s v => ∏ j ∈ v, sgn (l s j), ?_, ?_, ?_, ?_, ?_⟩
  · intros; simp [w, abs_prod, hf]
  · intros; simp [abs_prod, abs_sgn]
  · intro v hv
    refine (hH v hv).trans (card_le_card ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (mem_filter.mp hi).2
    rw [← Equiv.sum_comp e.symm (w v i), Fintype.sum_prod_type]
    simp [w, f, h]
  · exact ⟨fun a => (e a).1, fun b => l.symm fun j =>
      decide ((∏ i, if b i then sgn (H i j) else 1) = 1), fun _ => rfl⟩
  · intro s x
    trans ∑ v ∈ (univ : Finset M).powerset.erase ∅,
      (∏ j ∈ v, sgn (l s j)) * ∏ j ∈ v, sgn (y x j)
    · rw [← label_expansion]
      by_cases h : y x = l s <;> simp [Equiv.symm_apply_eq, h, hs]
    refine sum_congr rfl fun v _ => ?_
    simp only [hy, w]
    exact congrArg _ (prod_comm (f := fun j i => f j i (x i)))
#check exists_encoder
#print axioms exists_encoder
end
end PartialComposition.Secret.Linear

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
theorem encoder_expansion {M T A S : Type} [Fintype M] [Fintype T] [Fintype A] [Fintype S]
    (e : A ≃ Bool × Fin (Fintype.card A / 2)) (l : S ≃ (M → Bool))
    (H : T → M → Bool) (hH : ∀ v : Finset M, v.Nonempty →
      Fintype.card T / 4 ≤ #{i | (∏ j ∈ v, sgn (H i j)) = -1}) :
    let decode := fun x : T → A => readBits l H (fun i => (e (x i)).1)
    ∃ (w : Finset M → T → A → ℝ) (c : S → Finset M → ℝ),
      (∀ v i a, |w v i a| = 1) ∧ (∀ s v, |c s v| = 1) ∧
      (∀ v : Finset M, v.Nonempty → Fintype.card T / 4 ≤ #{i | ∑ a, w v i a = 0}) ∧
      ∀ s x, (if decode x = s then (Fintype.card S : ℝ) else 0) - 1 =
        ∑ v ∈ (univ : Finset M).powerset.erase ∅, c s v * ∏ i, w v i (x i) := by
  have hs : Fintype.card S = 2 ^ Fintype.card M := by
    simpa only [Fintype.card_fun, Fintype.card_bool] using Fintype.card_congr l
  let f (j : M) (i : T) (a : A) : ℝ := if (e a).1 then sgn (H i j) else 1
  have hf (j i a) : |f j i a| = 1 := by unfold f; split <;> simp [abs_sgn]
  let y (x : T → A) := parity H (fun i => (e (x i)).1)
  have hy (x : T → A) (j : M) : sgn (y x j) = ∏ i, f j i (x i) :=
    parity_sign H (fun i => (e (x i)).1) j
  let w (v : Finset M) (i : T) (a : A) := ∏ j ∈ v, f j i a
  refine ⟨w, fun s v => ∏ j ∈ v, sgn (l s j), ?_, ?_, ?_, ?_⟩
  · intros; simp [w, abs_prod, hf]
  · intros; simp [abs_prod, abs_sgn]
  · intro v hv
    refine (hH v hv).trans (card_le_card ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (mem_filter.mp hi).2
    rw [← Equiv.sum_comp e.symm (w v i), Fintype.sum_prod_type]
    simp [w, f, h]
  · intro s x
    change (if l.symm (y x) = s then (Fintype.card S : ℝ) else 0) - 1 = _
    trans ∑ v ∈ (univ : Finset M).powerset.erase ∅,
      (∏ j ∈ v, sgn (l s j)) * ∏ j ∈ v, sgn (y x j)
    · rw [← label_expansion]
      by_cases h : y x = l s <;> simp [Equiv.symm_apply_eq, h, hs]
    refine sum_congr rfl fun v _ => ?_
    simp only [hy, w]
    exact congrArg _ (prod_comm (f := fun j i => f j i (x i)))
#check encoder_expansion
#print axioms encoder_expansion
end
end PartialComposition.Secret.Linear

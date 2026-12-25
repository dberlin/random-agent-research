module
public import SlotCloud

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section

/-- Broken rows force a positive mean of the negated sign polynomial;
    replacing one parameter by zero gives exactly one live slot. -/
theorem cloud_signs {S G A : Type} [Fintype S] [DecidableEq S] [Fintype G] [Fintype A]
    {a : ℝ} (C : Cloud G A a) (ha : 0 < a) {p : Cube (S × G × A) → ℝ}
    (sign : ∀ x b, gate S G A x = some b → 0 < sgn b * p x) {Q : (S → ℝ) → ℝ}
    (agree : ∀ x, (∀ i, Across a (x i)) → Q x = mean (fun i => C.μ (x i)) (fun y => -p (joint y))) :
    (∀ x, (∀ i, a ≤ x i ∧ x i ≤ 1) → 0 < Q x) ∧
      ∀ x, (∀ i, a ≤ x i ∧ x i ≤ 1) → ∀ i, Q (Function.update x i 0) < 0 := by
  have strict (x : S → ℝ) (hx : ∀ i, Across a (x i)) (b : Bool)
      (support : ∀ y : S → Row G A, (∀ i, x i = 0 → ∃ z, y i = single z) →
        (∀ i, 0 < x i → dead (y i)) → gate S G A (joint y) = some b) :
      0 < -sgn b * Q x := by
    -- Use the same enumeration of row tuples as `mean`.
    let _ : DecidableEq S := Classical.typeDecidableEq S
    let w (y : S → Row G A) := ∏ i, C.μ (x i) (y i)
    have mass : ∑ y, w y = 1 := by
      unfold w
      rw [← Fintype.prod_sum (κ := fun _ : S => Row G A) (fun i => C.μ (x i))]
      exact prod_eq_one fun i _ => C.mass _ (hx i)
    have good (y : S → Row G A) (hy : w y ≠ 0) : 0 < -sgn b * (-p (joint y) * w y) := by
      have nz (i : S) : C.μ (x i) (y i) ≠ 0 := prod_ne_zero_iff.mp hy i (mem_univ _)
      have nn : 0 ≤ w y := prod_nonneg fun i _ => C.pos _ (hx i) _
      rw [← mul_assoc,neg_mul_neg]
      refine mul_pos (sign _ b (support y ?_ ?_)) (lt_of_le_of_ne nn hy.symm)
      · intro i hi
        exact C.origin _ (hi ▸ nz i)
      · intro i hi
        have box := (hx i).resolve_left hi.ne'
        exact C.broken _ box.1 box.2 _ (nz i)
    rw [agree x hx]
    change 0 < -sgn b * ∑ y, -p (joint y) * w y
    rw [mul_sum]
    apply sum_pos'
    · intro y _
      by_cases h : w y = 0
      · simp [h]
      exact (good y h).le
    · obtain ⟨y,mem,hy⟩ := exists_ne_zero_of_sum_ne_zero (mass.trans_ne one_ne_zero)
      exact ⟨y,mem,good y hy⟩
  constructor
  · intro x hx
    have h := strict x (fun i => Or.inr (hx i)) false (fun _ _ broken =>
      gate_false.mpr fun i => broken i (ha.trans_le (hx i).1))
    simpa [sgn] using h
  · intro x hx i
    have across (j : S) : Across a (Function.update x i 0 j) := by
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact Or.inl rfl
      rw [Function.update_of_ne e]; exact Or.inr (hx j)
    have h : 0 < -sgn true * Q (Function.update x i 0) := by
      apply strict _ across
      intro y origin broken
      obtain ⟨z,hz⟩ := origin i (Function.update_self ..)
      refine gate_true.mpr ⟨i,z,hz,fun j hj => broken j ?_⟩
      rw [Function.update_of_ne hj]
      exact ha.trans_le (hx j).1
    simpa [sgn] using h

#check cloud_signs
#print axioms cloud_signs
end
end PartialComposition.Secret.Linear.Slot

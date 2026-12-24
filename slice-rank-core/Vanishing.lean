module

public import Tests
import Mathlib.Logic.Equiv.Prod

@[expose] public section
noncomputable section
namespace SliceCore
open Classical

variable {I V F : Type} [Field F] [Fintype I] [Fintype V] {k : ℕ}

/-- Sum along a slot first, allowing its test vector to vary. -/
private theorem test_fibres (T : (I → V) → F) (s : I) (h : I → V → F) (u : V → F) :
    test T (Function.update h s u) =
      ∑ y : {i // i ≠ s} → V,
        ((fun v => T ((Equiv.funSplitAt s V).symm (v, y))) ⬝ᵥ u) *
          ∏ i ∈ Finset.univ.erase s, if e : i = s then 1 else h i (y ⟨i, e⟩) := by
  unfold test
  rw [← (Equiv.funSplitAt s V).symm.sum_comp, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  let x := (Equiv.funSplitAt s V).symm (v, y)
  rw [← Finset.mul_prod_erase _ (fun i => Function.update h s u i (x i))
    (Finset.mem_univ s), Function.update_self, show x s = v by simp [x], mul_assoc]
  congr 1
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have ne := (Finset.mem_erase.mp hi).1
  simp only [Function.update_of_ne ne, x, Equiv.funSplitAt_symm_apply, dite_eq_right ne]

theorem Decomp.vanishes {T : (I → V) → F} (D : Decomp T k) :
    Vanishes T D.slot D.factor := by
  intro h hh
  unfold test
  simp only [D.eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  let s := D.slot j
  let A (x : I → V) := D.factor j (x s) * D.rest j x
  change test A h = 0
  have e := test_fibres A s h (h s)
  rw [Function.update_eq_self] at e
  rw [e]
  apply Finset.sum_eq_zero
  intro y _
  apply mul_eq_zero_of_left
  let x (v : V) := (Equiv.funSplitAt s V).symm (v, y)
  by_cases hv : Nonempty V
  · obtain ⟨v₀⟩ := hv
    have eq (v : V) : A (x v) = D.rest j (x v₀) * D.factor j v := by
      have same (i : I) (ne : i ≠ s) : x v i = x v₀ i := by
        simp only [x, Equiv.funSplitAt_symm_apply, dite_eq_right ne]
      unfold A
      rw [D.away j _ _ same, show x v s = v by simp [x], mul_comm]
    change (fun v => A (x v)) ⬝ᵥ h s = 0
    simp only [dotProduct, eq, mul_assoc, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hh j)
  · let _ := not_nonempty_iff.mp hv
    simp [dotProduct]

private def partner (T : (I → V) → F) (s : I) (w : V → F) (x : I → V) : F :=
  (fun v => T (Function.update x s v)) ⬝ᵥ w

/-- Subtracting a slice from the table is dual to correcting the test vector. -/
private theorem test_correct (T : (I → V) → F) (s : I) (f w : V → F) (h : I → V → F) :
    test (fun x => T x - f (x s) * partner T s w x) h =
      test T (Function.update h s (h s - (f ⬝ᵥ h s) • w)) := by
  have e := test_fibres (fun x => T x - f (x s) * partner T s w x) s h (h s)
  rw [Function.update_eq_self] at e
  rw [e, test_fibres]
  apply Finset.sum_congr rfl
  intro y _
  let x (v : V) := (Equiv.funSplitAt s V).symm (v, y)
  have upd (v u : V) : Function.update (x v) s u = x u := by
    funext i
    by_cases hi : i = s
    · subst i
      simp [x]
    · simp only [Function.update_of_ne hi, x, Equiv.funSplitAt_symm_apply, dite_eq_right hi]
  have xs (v : V) : x v s = v := by simp [x]
  let a (v : V) := T (x v)
  have eq : (fun v => T (x v) - f (x v s) * partner T s w (x v)) =
      a - (a ⬝ᵥ w) • f := by
    funext v
    simp only [partner, upd, xs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, mul_comm]
  apply congrArg (· * _)
  change (fun v => T (x v) - f (x v s) * partner T s w (x v)) ⬝ᵥ h s =
    a ⬝ᵥ (h s - (f ⬝ᵥ h s) • w)
  rw [eq, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, mul_comm]

private theorem test_point (T : (I → V) → F) (x : I → V) :
    test T (fun i => Pi.single (x i) 1) = T x := by
  unfold test
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [hi]))
  · simp

private theorem remove_constraint (T : (I → V) → F) (slot : Fin k → I)
    (f : Fin k → V → F) (S : Finset (Fin k)) (j : Fin k)
    (h : ∀ u, (∀ l ∈ insert j S, f l ⬝ᵥ u (slot l) = 0) → test T u = 0) :
    ∃ w : V → F, ∀ u, (∀ l ∈ S, f l ⬝ᵥ u (slot l) = 0) →
      test (fun x => T x - f j (x (slot j)) * partner T (slot j) w x) u = 0 := by
  by_cases pivot : ∃ z : I → V → F, (∀ l ∈ S, f l ⬝ᵥ z (slot l) = 0) ∧
      f j ⬝ᵥ z (slot j) ≠ 0
  · obtain ⟨z, hz, ne⟩ := pivot
    let w := (f j ⬝ᵥ z (slot j))⁻¹ • z (slot j)
    have hw : f j ⬝ᵥ w = 1 := by
      unfold w
      rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ne]
    refine ⟨w, fun u hu => ?_⟩
    rw [test_correct]
    apply h
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [Function.update_self, dotProduct_sub, dotProduct_smul, hw, smul_eq_mul,
        mul_one, sub_self]
    · by_cases same : slot l = slot j
      · have zero : f l ⬝ᵥ w = 0 := by
          unfold w
          rw [dotProduct_smul, ← same, hz l hl, smul_zero]
        rw [same, Function.update_self, dotProduct_sub, dotProduct_smul, zero,
          smul_zero, sub_zero, ← same, hu l hl]
      · rw [Function.update_of_ne same, hu l hl]
  · refine ⟨0, fun u hu => ?_⟩
    rw [test_correct, smul_zero, sub_zero, Function.update_eq_self]
    apply h
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact by_contra fun ne => pivot ⟨u, hu, ne⟩
    · exact hu l hl

private theorem decompose_on (T : (I → V) → F) (slot : Fin k → I)
    (f : Fin k → V → F) (S : Finset (Fin k))
    (h : ∀ u, (∀ l ∈ S, f l ⬝ᵥ u (slot l) = 0) → test T u = 0) :
    ∃ r : Fin k → (I → V) → F,
      (∀ j x y, (∀ i, i ≠ slot j → x i = y i) → r j x = r j y) ∧
      ∀ x, T x = ∑ j ∈ S, f j (x (slot j)) * r j x := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨0, fun _ _ _ _ => rfl, fun x => ?_⟩
    rw [Finset.sum_empty, ← test_point T x]
    exact h _ (by simp)
  | @insert j S hj ih =>
    obtain ⟨w, hw⟩ := remove_constraint T slot f S j h
    obtain ⟨r, away, eq⟩ := ih _ hw
    refine ⟨Function.update r j (partner T (slot j) w), ?_, ?_⟩
    · intro l x y same
      by_cases e : l = j
      · subst l
        rw [Function.update_self]
        have upd (v : V) : Function.update x (slot j) v = Function.update y (slot j) v := by
          funext i
          by_cases hi : i = slot j
          · simp [hi]
          · simp only [Function.update_of_ne hi, same i hi]
        simp only [partner, upd]
      · rw [Function.update_of_ne e, away l x y same]
    · intro x
      rw [Finset.sum_insert hj, Function.update_self, ← sub_eq_iff_eq_add']
      refine (eq x).trans (Finset.sum_congr rfl ?_)
      intro l hl
      rw [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hl))]

theorem Vanishes.decompose {T : (I → V) → F} {slot : Fin k → I} {f : Fin k → V → F}
    (h : Vanishes T slot f) : ∃ D : Decomp T k, D.slot = slot ∧ D.factor = f := by
  obtain ⟨r, away, eq⟩ := decompose_on T slot f Finset.univ
    (fun u hu => h u fun j => hu j (Finset.mem_univ _))
  exact ⟨⟨slot, f, r, away, eq⟩, rfl, rfl⟩

#print axioms Decomp.vanishes
#print axioms Vanishes.decompose

end SliceCore

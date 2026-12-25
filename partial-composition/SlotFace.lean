module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset
open scoped Classical
noncomputable section

private theorem corner_mass {n k : ℕ} (hk : 0 < k) (hn : n ≤ k) :
    (1 + 1 / (4 * (k : ℝ))) ^ n < 2 := by
  let b : ℝ := 1 / (4 * k)
  have hb : 0 < b := by unfold b; positivity
  have small (r : ℕ) (hr : r ≤ k) : (r : ℝ) * b ≤ 1 / 4 := by
    rw [show b = 1 / (4 * (k : ℝ)) from rfl, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (r : ℝ) ≤ k by exact_mod_cast hr]
  have bound (r : ℕ) (hr : r ≤ k) : (1 + b) ^ r ≤ 1 + 2 * r * b := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := small r (Nat.le_of_succ_le hr)
      rw [pow_succ, Nat.cast_succ]
      apply (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hr)) (by positivity : 0 ≤ 1 + b)).trans
      linarith [mul_le_mul_of_nonneg_right h hb.le]
  exact (bound n hn).trans_lt (by linarith [small n hn])

/-- At a box maximum, the unpinned corner outweighs all the other corners
    together: each pin reduces the section bound by another factor of `4*k`. -/
theorem exists_mixed_ne_zero {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {a : ℝ} {k : ℕ} {Q : (S → ℝ) → ℝ}
    (ha : a ≤ 1) (hk : 0 < k) (hn : Fintype.card S ≤ k) (hc : Continuous Q)
    (hp : ∀ x : S → ℝ, (∀ i, a ≤ x i ∧ x i ≤ 1) → 0 < Q x)
    (hpin : ∀ x : S → ℝ, (∀ i, a ≤ x i ∧ x i ≤ 1) → ∀ i : S, ∀ M : ℝ, 0 < M →
      (∀ t, a ≤ t → t ≤ 1 → Q (Function.update x i t) ≤ M) →
      Q (Function.update x i a) ≤ M / (4 * k)) :
    ∃ x : S → ℝ, (∀ i, a ≤ x i ∧ x i ≤ 1) ∧
      (∑ z : Cube S, (∏ i, sgn (z i)) * Q (fun i => if z i then a else x i)) ≠ 0 := by
  let box := Set.pi Set.univ (fun _ : S => Set.Icc a 1)
  have compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have inhabit : box.Nonempty := ⟨fun _ => a, fun _ _ => ⟨le_rfl, ha⟩⟩
  obtain ⟨x, hx, hmax⟩ := compact.exists_isMaxOn inhabit hc.continuousOn
  have inside : ∀ i, a ≤ x i ∧ x i ≤ 1 := fun i => hx i (Set.mem_univ i)
  have hpos := hp x inside
  refine ⟨x, inside, ?_⟩
  let b : ℝ := 1 / (4 * k)
  have hb : 0 < b := by unfold b; positivity
  have pinned (T : Finset S) (y : S → ℝ) (hy : ∀ i, a ≤ y i ∧ y i ≤ 1)
      (he : ∀ i ∈ T, y i = a) : Q y ≤ Q x * b ^ T.card := by
    induction T using Finset.induction_on generalizing y with
    | empty => simpa using (show Q y ≤ Q x from hmax (show y ∈ box from fun i _ => hy i))
    | @insert i T hi ih =>
      have sectionBound (t : ℝ) (ht : a ≤ t) (ht' : t ≤ 1) :
          Q (Function.update y i t) ≤ Q x * b ^ T.card := by
        apply ih
        · intro j
          by_cases e : j = i
          · subst j; simpa using And.intro ht ht'
          · simpa [e] using hy j
        · intro j hj
          have ne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [ne] using he j (mem_insert_of_mem hj)
      have step := hpin y hy i _ (by positivity : 0 < Q x * b ^ T.card) sectionBound
      rw [← he i (mem_insert_self i T), Function.update_eq_self] at step
      rw [card_insert_of_notMem hi, pow_succ, ← mul_assoc]
      simpa only [b, mul_one_div] using step
  let corner (z : Cube S) := fun i => if z i then a else x i
  let F (z : Cube S) := (∏ i, sgn (z i)) * Q (corner z)
  have magnitude (z : Cube S) : |F z| = Q (corner z) := by
    have h : 0 < Q (corner z) := by
      apply hp; intro i; unfold corner; split
      · exact ⟨le_rfl, ha⟩
      · exact inside i
    simp [F, abs_mul, abs_prod, abs_sgn, abs_of_pos h]
  have total : ∑ z, |F z| < Q x * 2 := by
    calc
      _ ≤ ∑ z : Cube S, Q x * ∏ i, (if z i then b else 1) := by
        apply sum_le_sum; intro z _
        rw [magnitude, ← prod_filter (fun i => z i = true) (fun _ => b), prod_const]
        apply pinned
        · intro i; unfold corner; split
          · exact ⟨le_rfl, ha⟩
          · exact inside i
        · intro i hi; simp [corner, (mem_filter.mp hi).2]
      _ = Q x * (1 + b) ^ Fintype.card S := by
        rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ => Bool) (fun _ z => if z then b else 1)]
        simp [add_comm]
      _ < _ := mul_lt_mul_of_pos_left (corner_mass hk hn) hpos
  let u : Cube S := fun _ => false
  have hu : |F u| = Q x := by rw [magnitude]; rfl
  change (∑ z, F z) ≠ 0
  intro hzero
  rw [← sum_erase_add _ F (mem_univ u), add_eq_zero_iff_eq_neg] at hzero
  have rest := abs_sum_le_sum_abs F (univ.erase u)
  rw [hzero, abs_neg, hu] at rest
  rw [← sum_erase_add _ (fun z => |F z|) (mem_univ u), hu] at total
  linarith

#check exists_mixed_ne_zero
#print axioms exists_mixed_ne_zero
end
end PartialComposition.Secret.Linear.Slot

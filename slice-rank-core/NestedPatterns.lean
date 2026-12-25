module

public import AllPatterns

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

private theorem descend (T : J → (∀ i, X i) → F) (q : ℕ)
    (A : ∀ i, Finset (X i)) (ha : Stable T (q+1) A) :
    ∃ B : ∀ i, Finset (X i), B ≤ A ∧
      (∀ i, (B i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧ Stable T q B := by
  obtain ⟨D, size, hd⟩ := pattern_box (fun j => Rect.keep A (T j)) q
  let B := fun i => A i ∩ D i
  refine ⟨B, fun i => Finset.inter_subset_left, fun i =>
    (Finset.card_le_card Finset.inter_subset_right).trans (size i), ?_⟩
  intro E _ g c l hl p
  let U := fun x => ∑ j, c j * g (T j x)
  have eq : (fun x => ∑ j, c j * g (Rect.keep A (T j) x)) = Rect.keep A U := by
    funext x
    by_cases h : ∀ i, x i ∈ A i <;> simp [Rect.keep, h, U]
  have both : Rect.keep D (Rect.keep A U) = Rect.keep B U := by
    funext x
    by_cases h : ∀ i, x i ∈ D i <;> simp [Rect.keep, B, forall_and, h]
  have step := hd E g c l hl p
  rw [eq, both] at step
  exact (ha E g c l (Nat.lt_succ_of_lt hl) p).trans step

private theorem le_basicCost (q r : ℕ) (hr : 0 < r) : q ≤ basicCost q r := by
  have pos : 0 < degree r * r := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [degree]
    positivity
  have power := Nat.le_self_pow pos.ne' q
  unfold basicCost
  split
  · refine le_min power (le_min (Nat.le_floor ?_) (Nat.le_floor ?_))
    swap
    · unfold bandCost
      have h : (q : ℝ) ≤ (q : ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) q
      exact le_add_of_nonneg_of_le (by positivity) (h.trans (le_mul_of_one_le_left
        (by positivity) (by norm_num)))
    have count : q ≤ (2*q+1).choose 3 := by
      rw [← card_probeSimplex]
      let f := fun i : ℕ => (i+1,1,1)
      have inj : Function.Injective f := fun i j e => Nat.succ.inj (congrArg Prod.fst e)
      have sub : (Finset.range q).image f ⊆ probeSimplex (2*q+1) := by
        intro p hp
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
        have := Finset.mem_range.mp hi
        exact mem_probeSimplex.mpr ⟨by omega,by omega,by omega,by omega⟩
      simpa only [Finset.card_image_of_injective _ inj,Finset.card_range] using Finset.card_le_card sub
    unfold curvedCost
    exact (Nat.cast_le.mpr count).trans (le_add_of_nonneg_right (by positivity))
  · exact power

private theorem le_cost (q r : ℕ) (hr : 0 < r) : q ≤ cost q r := by
  have base := le_basicCost q r hr
  unfold cost
  split
  · refine le_min base ?_
    unfold Joint.restoredCost
    apply le_trans (Nat.le_self_pow hr.ne' q)
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r))
    calc
      q ^ r = ∏ _i ∈ Finset.range r, q := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.le_add_left _ _)
  · exact base

/-- The same increasing boxes preserve all ordered patterns and all truncated ranks. -/
theorem nested [Nonempty J] (T : J → (∀ i, X i) → F) (hi : 2 ≤ Fintype.card I) :
    ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      Stable T q (S q) ∧ ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E)
        (R : Set (Pattern I)) (hr : R.Nonempty),
        let U := fun x => ∑ j, c j * g (T j x)
        min q (rank hr (Rect.keep (S q) U)) = min q (rank hr U) := by
  let Good := fun q (A : ∀ i, Finset (X i)) =>
    (∀ i, (A i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧ Stable T q A
  let Tail := fun n : ℕ => ∃ S : ℕ → ∀ i, Finset (X i),
    ∀ q, n ≤ q → Good q (S q) ∧ S q ≤ S (q+1)
  let N := ∑ i, Fintype.card (X i)
  have start : Tail N := by
    refine ⟨fun _ _ => Finset.univ, fun q hq => ⟨⟨?_, ?_⟩, le_rfl⟩⟩
    · intro i
      rw [Finset.card_univ]
      have h : Fintype.card (X i) ≤ N := Finset.single_le_sum
        (f := fun i => Fintype.card (X i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (h.trans hq).trans ((le_cost q (Fintype.card I - 1) (by omega)).trans
        (Nat.le_mul_of_pos_left _ Fintype.card_pos))
    · intro E _ g c l hl p
      have full (U : (∀ i, X i) → E) : Rect.keep (fun _ => Finset.univ) U = U := by
        funext x
        simp [Rect.keep]
      rw [full]
  have extend : ∀ n, Tail (n+1) → Tail n := by
    rintro n ⟨S, hs⟩
    obtain ⟨B, sub, size, stable⟩ := descend T n (S (n+1)) (hs (n+1) le_rfl).1.2
    refine ⟨fun q => if q = n then B else S q, ?_⟩
    intro q hq
    rcases hq.eq_or_lt with rfl | lt
    · simpa using (show Good n B ∧ B ≤ S (n+1) from ⟨⟨size, stable⟩, sub⟩)
    · simpa [lt.ne', show q+1 ≠ n by omega] using hs q lt
  have down : ∀ n, Tail n → Tail 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (extend n h)
  have all : Tail 0 := down N start
  obtain ⟨S, hs⟩ := all
  refine ⟨S, monotone_nat_of_le_succ fun q => (hs q (Nat.zero_le q)).2, ?_⟩
  intro q
  obtain ⟨size, keep⟩ := (hs q (Nat.zero_le q)).1
  exact ⟨size, keep, fun E _ g c _ hr => truncated hr _ (S q) q (keep E g c)⟩

#check nested
#print axioms nested
end SliceCore.Block.Rectangular

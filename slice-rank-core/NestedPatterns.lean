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
      have pos : 0 < degree (Fintype.card I - 1) * (Fintype.card I - 1) := by
        obtain ⟨r, e⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card I - 1 ≠ 0 by omega)
        rw [e, degree]
        positivity
      exact (h.trans hq).trans ((Nat.le_self_pow (Nat.ne_of_gt pos) q).trans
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

module

public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F : Type} [Field F] {m n : ℕ}

private theorem prefix_rank (M : Matrix (Fin m) (Fin n) F) (k : ℕ)
    (zero : ∀ i j, k ≤ i.val → M i j = 0) : M.rank ≤ k := by
  let S := Finset.univ.filter (fun i : Fin m => i.val < k)
  have bound : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · exact Fin.val_injective.injOn
  refine (M.rank_le_card_of_support_subset S ?_).trans (by simpa using bound)
  rw [Function.support_subset_iff']
  intro i hi
  exact funext fun j => zero i j (by simpa [S] using hi)

/-- If the southeast rectangle is zero, the first rows and columns cover the support. -/
private theorem corner_rank (M : Matrix (Fin m) (Fin n) F) (i j : ℕ)
    (zero : ∀ a b, i ≤ a.val → j ≤ b.val → M a b = 0) : M.rank ≤ i + j := by
  let A := Matrix.of fun a b => if a.val < i then M a b else 0
  let B := Matrix.of fun a b => if a.val < i then 0 else M a b
  have split : M = A + B := by
    ext a b
    by_cases ha : a.val < i <;> simp [A, B, ha]
  have ra : A.rank ≤ i := prefix_rank A i fun a b ha => by simp [A, not_lt.mpr ha]
  have rb : B.rank ≤ j := by
    rw [← Matrix.rank_transpose]
    exact prefix_rank _ j fun b a hb => by
      by_cases ha : a.val < i
      · simp [B, ha]
      · simp [B, zero a b (le_of_not_gt ha) hb]
  have eq : M.mulVecLin = A.mulVecLin + B.mulVecLin := by
    rw [split]
    exact LinearMap.ext (Matrix.add_mulVec A B)
  unfold Matrix.rank
  rw [eq]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add ra rb))

/-- In a downset supporting a matrix, the pivot's two axis segments are disjoint
    from the positive-coordinate triangle forced by the rank. -/
theorem pivot_grid (J : Finset (ℕ × ℕ))
    (down : ∀ p ∈ J, ∀ i j, i ≤ p.1 → j ≤ p.2 → (i,j) ∈ J)
    {x y : ℕ} (pivot : (x,y) ∈ J) (M : Matrix (Fin m) (Fin n) F)
    (support : ∀ i j, M i j ≠ 0 → (i.val, j.val) ∈ J) :
    2 * (x + y + 1) + (M.rank - 2)^2 ≤ 2 * J.card := by
  have triangle (i j : ℕ) (h : i + j < M.rank) : (i,j) ∈ J := by
    by_contra missing
    apply h.not_ge
    apply corner_rank M i j
    intro a b ha hb
    by_contra ne
    exact missing (down _ (support a b ne) _ _ ha hb)
  let S (k : ℕ) := J.filter fun p => p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 ≤ k + 1
  have count (k : ℕ) (hk : k ≤ M.rank - 2) :
      2 * (x + y + 1) + k^2 ≤ 2 * (S k).card := by
    induction k with
    | zero =>
      let X := (Finset.range (x+1)).image fun i => (i,0)
      let Y := (Finset.range y).image fun j => (0,j+1)
      have sub : X ∪ Y ⊆ S 0 := by
        intro p hp
        rcases Finset.mem_union.mp hp with hx | hy
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨down _ pivot _ _ (Nat.le_of_lt_succ
            (Finset.mem_range.mp hi)) (Nat.zero_le _), .inr (.inl rfl)⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_filter.mpr ⟨down _ pivot _ _ (Nat.zero_le _)
            (Finset.mem_range.mp hj), .inl rfl⟩
      have dis : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro p hx hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        simp [Y] at hy
      have bound := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint dis] at bound
      unfold X Y at bound
      rw [Finset.card_image_of_injective _ (by simp [Function.Injective]),
        Finset.card_image_of_injective _ (by simp [Function.Injective]),
        Finset.card_range, Finset.card_range] at bound
      rw [show (0:ℕ)^2 = 0 by rfl]
      omega
    | succ k ih =>
      have prev := ih (by omega)
      let d (i : ℕ) := (i+1, k-i+1)
      let D := (Finset.range (k+1)).image d
      have sub : S k ∪ D ⊆ S (k+1) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hs | hd
        · obtain ⟨hj, h⟩ := Finset.mem_filter.mp hs
          exact Finset.mem_filter.mpr ⟨hj, by omega⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
          have := Finset.mem_range.mp hi
          exact Finset.mem_filter.mpr ⟨triangle (i+1) (k-i+1) (by omega),
            .inr (.inr (by dsimp [d]; omega))⟩
      have dis : Disjoint (S k) D := by
        rw [Finset.disjoint_left]
        intro p hs hd
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
        have h := (Finset.mem_filter.mp hs).2
        dsimp [d] at h
        omega
      have bound := Finset.card_le_card sub
      have inj : Function.Injective d := fun i j h => Nat.succ.inj (congrArg Prod.fst h)
      rw [Finset.card_union_of_disjoint dis] at bound
      unfold D at bound
      rw [Finset.card_image_of_injective _ inj, Finset.card_range] at bound
      nlinarith
  exact (count _ le_rfl).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _)))

#check pivot_grid
#print axioms pivot_grid
end SliceCore.Block

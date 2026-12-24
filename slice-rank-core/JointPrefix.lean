module

public import JointBudget
public import JointSlice

@[expose] public section
namespace SliceCore.Block.Joint

/-- `width i` is the maximum length in position `i+1` of a nonempty cell. -/
def width (q M : ℕ) : ℕ → ℕ
  | 0 => Nat.sqrt q
  | i+1 => height q M i

variable {q M : ℕ}

private theorem root_bound (q : ℕ) : Nat.sqrt q ≤ q := by
  by_cases h : 0 < Nat.sqrt q
  · exact (Nat.le_mul_of_pos_right _ h).trans (Nat.sqrt_le q)
  · omega

private theorem limit_mono (hq : 0 < q) (hM : 0 < M) (i : ℕ) :
    limit q M i ≤ limit q M (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => exact Nat.sqrt_pos.mpr hq
    | 1 =>
      change Nat.sqrt q ≤ 2 * M * (4 * q * M * 1) * 1
      simp only [mul_one]
      exact (root_bound q).trans (((Nat.le_mul_of_pos_left q (by decide : 0 < 4)).trans
        (Nat.le_mul_of_pos_right _ hM)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    | j+2 =>
      have h := ih j (by omega)
      change 2*M*(4*q*M*limit q M j)*limit q M j ≤
        2*M*(4*q*M*limit q M (j+1))*limit q M (j+1)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) h

private theorem width_le (hq : 0 < q) (hM : 0 < M) (i : ℕ) :
    width q M i ≤ height q M i := by
  cases i with
  | zero =>
    simp only [width, height, limit, mul_one]
    exact (root_bound q).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans
      (Nat.le_mul_of_pos_right _ hM))
  | succ j => exact Nat.mul_le_mul_left _ (limit_mono hq hM j)

theorem monotone_width (hq : 0 < q) (hM : 0 < M) : Monotone (width q M) :=
  monotone_nat_of_le_succ (width_le hq hM)

private theorem height_pos (hq : 0 < q) (hM : 0 < M) (i : ℕ) : 0 < height q M i := by
  have := limit_pos hq hM i
  unfold height
  positivity

/-- Moving a single axis to one of the two row sets leaves the other unchanged. -/
def Move (l a b x y : ℕ) : Prop :=
  (x = a ∧ y ≤ b*l) ∨ (y = b ∧ x ≤ a*l)

/-- Projection of a low cut into one cell, with last low axis of length at
most H. The two estimates for a side containing that axis are simultaneous. -/
def Projection (H w a b r : ℕ) : Prop :=
  r = a ∨ (r ≤ b*H ∧ r ≤ a*w)

/-- The second branch follows from moving an axis and projecting the
three grouped factors (chosen side, opposite side, all high axes). -/
theorem project_last {F X Y D Z : Type} [Field F] [Fintype X] [Fintype Y]
    [Fintype D] [Fintype Z] (T : X → Y → D → Z → F) {H w : ℕ}
    (length : Fintype.card D ≤ H)
    (span : (Matrix.of fun z (p : (Y × D) × X) => T p.2 p.1.1 p.1.2 z).rank ≤ w) :
    Projection H w (Matrix.of fun x (p : (Y × D) × Z) => T x p.1.1 p.1.2 p.2).rank
      (Matrix.of fun y (p : D × (X × Z)) => T p.2.1 y p.1 p.2.2).rank
      (Matrix.of fun (p : Y × D) (s : X × Z) => T s.1 p.1 p.2 s.2).rank := by
  right
  exact ⟨(rank_move (fun y d (s : X × Z) => T s.1 y d s.2)).trans
    (Nat.mul_le_mul_left _ length),
    (rank_le_mul_rank (fun (p : Y × D) x z => T x p.1 p.2 z)).trans
    (Nat.mul_le_mul_left _ span)⟩

/-- The ranks of a cut are those of the two sides against their full
complements, not just against each other. `C i` ranges over all cells and
all cuts of their first `i+1` positions. In the high branch the low ranks
can come from different cells and different orderings of the low axes. -/
structure Grid (q M : ℕ) (C : ℕ → ℕ → ℕ → Prop) : Prop where
  first : ∀ {x y}, C 0 x y → min x y ≤ 1 ∧ max x y ≤ Nat.sqrt q
  move : ∀ {i x y}, C (i+1) x y → ∃ a b, C i a b ∧ Move (height q M i) a b x y
  split : ∀ {i x y}, C (i+2) x y →
    (∃ a b, C (i+1) a b ∧ Move (height q M i) a b x y) ∨
    (∃ w U, height q M i * (w-1) ≤ q * U ∧
      (∃ a b r, C i a b ∧ Projection (height q M i) w a b r ∧ U ≤ M*r) ∧
      (x ≤ U ∧ y ≤ U * height q M (i+1) ∨ y ≤ U ∧ x ≤ U * height q M (i+1)))

private theorem Move.large {l a b x y : ℕ} (h : Move l a b x y) (hl : 0 < l) :
    max x y ≤ max a b * l := by
  have ha := Nat.mul_le_mul_right l (le_max_left a b)
  have hb := Nat.mul_le_mul_right l (le_max_right a b)
  have h1 := Nat.le_mul_of_pos_right a hl
  have h2 := Nat.le_mul_of_pos_right b hl
  rcases h with h | h <;> omega

private theorem two_moves {H L a b c d x y : ℕ} (first : Move H a b c d)
    (last : Move H c d x y) (small : min a b ≤ L) (large : max a b ≤ H * L) :
    min x y ≤ H * L := by
  have ha : a ≤ L → a * H ≤ H * L := fun h => by
    rw [mul_comm H]; exact Nat.mul_le_mul_right _ h
  have hb : b ≤ L → b * H ≤ H * L := fun h => by
    rw [mul_comm H]; exact Nat.mul_le_mul_right _ h
  rcases first with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases last with h' | h' <;> omega

variable {C : ℕ → ℕ → ℕ → Prop}

/-- The simultaneous induction in Theorem 23, including the exceptional
slice in both conclusions. No earlier rank bound is a hypothesis. -/
theorem prefix_bounds (hq : 0 < q) (hM : 0 < M) (G : Grid q M C) (i : ℕ)
    {x y : ℕ} (cell : C i x y) :
    min x y ≤ limit q M i ∧ max x y ≤ width q M i * limit q M i := by
  induction i using Nat.strong_induction_on generalizing x y with
  | ind i ih =>
    match i with
    | 0 => simpa only [limit, width, mul_one] using G.first cell
    | 1 =>
      obtain ⟨a,b,ab,h⟩ := G.move cell
      have prev := (G.first ab).2
      constructor
      · rw [limit]; rcases h with h | h <;> omega
      · rw [width, limit, mul_comm]
        exact (h.large (height_pos hq hM _)).trans (Nat.mul_le_mul_right _ prev)
    | j+2 =>
      have hp := height_pos hq hM j
      have prev {a b} (hc : C j a b) : min a b ≤ limit q M j ∧
          max a b ≤ height q M j * limit q M j := by
        obtain ⟨s,l⟩ := ih j (by omega) hc
        exact ⟨s, l.trans (Nat.mul_le_mul_right _ (width_le hq hM j))⟩
      rcases G.split cell with low | high
      · obtain ⟨c,d,cd,last⟩ := low
        obtain ⟨a,b,ab,first⟩ := G.move cd
        have small := two_moves first last (prev ab).1 (prev ab).2
        have large := (ih (j+1) (by omega) cd).2
        rw [width] at large
        constructor
        · refine small.trans ?_
          rw [limit]
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
        · refine (last.large hp).trans ((Nat.mul_le_mul_right _ large).trans ?_)
          rw [width, mul_right_comm, ← pow_two]
          exact bounded_step hM q j
      · obtain ⟨w,U,tests,⟨a,b,r,ab,project,charge⟩,side⟩ := high
        obtain ⟨s,l⟩ := prev ab
        have cap : r ≤ limit q M j * (height q M j + w) := by
          rw [mul_add, mul_comm (limit q M j) (height q M j)]
          rcases project with h | h
          · omega
          · rcases min_le_iff.mp s with ha | hb
            · exact h.2.trans ((Nat.mul_le_mul_right _ ha).trans (Nat.le_add_left _ _))
            · rw [mul_comm (height q M j)]
              exact h.1.trans ((Nat.mul_le_mul_right _ hb).trans (Nat.le_add_right _ _))
        have cells := charge.trans (Nat.mul_le_mul_left _ cap)
        rw [← mul_assoc] at cells
        have u := (high_step hq hM j w U tests cells).2
        have big := Nat.mul_le_mul_right (height q M (j+1)) u
        rw [mul_comm (limit q M (j+2))] at big
        have self := Nat.le_mul_of_pos_right U (height_pos hq hM (j+1))
        rw [width]
        rcases side with h | h <;> omega

/-- Common rank budget for the zero-extended summands of any flattening. -/
theorem sum_rank_bound {F X Y A : Type} [Field F] [Fintype Y] [Fintype X]
    (s : Finset A) (B : A → Matrix X Y F) {r : ℕ} (count : s.card ≤ M)
    (cells : ∀ a ∈ s, (B a).rank ≤ r) :
    (∑ a ∈ s, B a).rank ≤ M * r := by
  classical
  refine le_trans ?_ (Nat.mul_le_mul_right r count)
  clear count
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have bound := cells a (Finset.mem_insert_self ..)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (_ * _)]
    have sum := ih fun b hb => cells b (Finset.mem_insert_of_mem hb)
    have eq : (B a + ∑ b ∈ s, B b).mulVecLin =
        (B a).mulVecLin + (∑ b ∈ s, B b).mulVecLin :=
      LinearMap.ext (Matrix.add_mulVec _ _)
    unfold Matrix.rank
    rw [eq]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add bound sum))

/-- At the full prefix the two cuts are transposes. Summing zero-extended
cells bounds the rank of the original matrix, including for an empty grid. -/
theorem grid_rank {F X Y A : Type} [Field F] [Fintype Y] [Fintype X]
    (hq : 0 < q) (hM : 0 < M) (G : Grid q M C) (i : ℕ)
    (s : Finset A) (B : A → Matrix X Y F) (count : s.card ≤ M)
    (cells : ∀ a ∈ s, C i (B a).rank (B a).transpose.rank) :
    (∑ a ∈ s, B a).rank ≤ M * limit q M i := by
  refine sum_rank_bound s B count fun a ha => ?_
  simpa only [Matrix.rank_transpose, min_self] using (prefix_bounds hq hM G i (cells a ha)).1

#check monotone_width
#print axioms monotone_width
#check sum_rank_bound
#print axioms sum_rank_bound
#check grid_rank
#print axioms grid_rank
#check project_last
#print axioms project_last
#check prefix_bounds
#print axioms prefix_bounds
end SliceCore.Block.Joint

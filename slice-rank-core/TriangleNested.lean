module

public import Family
public import PowerKaram

/-! Nested boxes for the order-three case of the analytic-rank corollary. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Karam
open Classical Block.Rectangular

variable {I J F : Type} [Field F] [Fintype I] [Nonempty I]
  {X : I → Type} [∀ i, Fintype (X i)]

private theorem pull_le {Y : I → Type} [∀ i, Fintype (Y i)]
    (U : (∀ i, X i) → F) (f : ∀ i, Y i → X i) :
    Rect.rank (fun y : ∀ i, Y i => U (fun i => f i (y i))) ≤ Rect.rank U := by
  obtain ⟨D⟩ := (Rect.has_rank U).1
  exact (Rect.has_rank _).2 _ ⟨⟨D.slot,fun j v => D.factor j (f _ v),
    fun j y => D.rest j (fun i => f i (y i)),
    fun j x y h => D.away j _ _ (fun i hi => congrArg (f i) (h i hi)),
    fun _ => D.eq_sum _⟩⟩

/-- Actual restriction and zero extension give the same ordinary partition rank. -/
theorem partitionRank_box_keep (hd : Fintype.card I = 3) (U : (∀ i, X i) → F)
    (S : ∀ i, Finset (X i)) :
    rank (ordinary_nonempty hd) (box U S ()) = rank (ordinary_nonempty hd) (Rect.keep S U) := by
  rw [partitionRank_eq _ hd, partitionRank_eq _ hd]
  apply le_antisymm
  · have h := pull_le (Rect.keep S U) (Y := fun i => S i) (fun _ v => v.val)
    simp [Rect.keep] at h
    exact h
  · rcases isEmpty_or_nonempty (∀ i, S i) with empty | inhabited
    · have eq : Rect.keep S U = 0 := by
        funext x
        have h : ¬ ∀ i, x i ∈ S i := fun hx => empty.false (fun i => ⟨x i,hx i⟩)
        simp [Rect.keep,h]
      rw [eq,zero_rank]
      exact Nat.zero_le _
    obtain ⟨y⟩ := inhabited
    let f (i : I) (v : X i) : S i := if h : v ∈ S i then ⟨v,h⟩ else y i
    let V := fun x : ∀ i, X i => box U S () (fun i => f i (x i))
    have eq : Rect.keep S V = Rect.keep S U := by
      funext x
      by_cases h : ∀ i, x i ∈ S i <;> simp [Rect.keep,h,V,box,f]
    obtain ⟨D⟩ := (Rect.has_rank V).1
    obtain ⟨D',_⟩ := Rect.masked (T := V) (slot := D.slot) ⟨D,rfl⟩ S
    rw [← eq]
    exact ((Rect.has_rank _).2 _ ⟨D'⟩).trans (pull_le (box U S ()) f)

variable [Fintype J]

private def Preserved (T : J → (∀ i, X i) → F) (q : ℕ) (S : ∀ i, Finset (X i)) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E),
    let U := fun x => ∑ j, a j * g (T j x)
    min q (Rect.rank (Rect.keep S U)) = min q (Rect.rank U)

private theorem nested_slice (T : J → (∀ i, X i) → F) (hd : Fintype.card I = 3) :
    ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * (q+1).choose 2) ∧ Preserved T q (S q) := by
  rcases isEmpty_or_nonempty J with empty | inhabited
  · refine ⟨fun _ _ => ∅, monotone_const, fun q => ⟨fun _ => by simp, ?_⟩⟩
    intro E _ g a
    have h : (fun x => ∑ j, a j * g (T j x)) = (0 : (∀ i, X i) → E) := by
      funext x
      simp
    dsimp only
    rw [h,show Rect.keep (fun _ => ∅) (0 : (∀ i, X i) → E) = 0 by funext x; simp [Rect.keep]]
  rcases isEmpty_or_nonempty (∀ i, X i) with empty | tuples
  · refine ⟨fun _ _ => ∅, monotone_const, fun q => ⟨fun _ => by simp, ?_⟩⟩
    intro E _ g a
    have eq (U : (∀ i, X i) → E) : Rect.keep (fun _ => ∅) U = U :=
      funext fun x => (empty.false x).elim
    dsimp only
    rw [eq]
  obtain ⟨x₀⟩ := tuples
  let : ∀ i, Nonempty (X i) := fun i => ⟨x₀ i⟩
  let Tail := fun n : ℕ => ∃ S : ℕ → ∀ i, Finset (X i), ∀ q, n ≤ q →
    (∀ i, (S q i).card ≤ Fintype.card J * (q+1).choose 2) ∧ Preserved T q (S q) ∧ S q ≤ S (q+1)
  let N := ∑ i, Fintype.card (X i)
  have start : Tail N := by
    refine ⟨fun _ _ => Finset.univ, fun q hq => ⟨?_, ?_, le_rfl⟩⟩
    · intro i
      rw [Finset.card_univ]
      have h : Fintype.card (X i) ≤ N := Finset.single_le_sum
        (f := fun i => Fintype.card (X i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have tri : q ≤ (q+1).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        omega
      exact (h.trans hq).trans (tri.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
    · intro E _ g a
      have full (U : (∀ i, X i) → E) : Rect.keep (fun _ => Finset.univ) U = U := by
        funext x
        simp [Rect.keep]
      dsimp only
      rw [full]
  have extend : ∀ n, Tail (n+1) → Tail n := by
    rintro n ⟨S,hs⟩
    let A := S (n+1)
    obtain ⟨D,size,hd'⟩ := Rect.family (fun j => Rect.keep A (T j)) n
    let B := fun i => A i ∩ D i
    have small (i : I) : (B i).card ≤ Fintype.card J * (n+1).choose 2 := by
      apply (Finset.card_le_card Finset.inter_subset_right).trans
      simpa [bound,hd] using size i
    have stable : Preserved T n B := by
      intro E _ g a
      let U := fun x => ∑ j, a j * g (T j x)
      have eq : (fun x => ∑ j, a j * g (Rect.keep A (T j) x)) = Rect.keep A U := by
        funext x
        by_cases h : ∀ i, x i ∈ A i <;> simp [Rect.keep,h,U]
      have both : Rect.keep D (Rect.keep A U) = Rect.keep B U := by
        funext x
        by_cases h : ∀ i, x i ∈ D i <;> simp [Rect.keep,B,forall_and,h]
      have step := (hd' E g a).2
      rw [eq,both] at step
      have prev : min (n+1) (Rect.rank (Rect.keep A U)) = min (n+1) (Rect.rank U) :=
        (hs (n+1) le_rfl).2.1 E g a
      have cut := congrArg (min n) prev
      rw [← min_assoc, ← min_assoc, min_eq_left (Nat.le_succ n)] at cut
      exact step.trans cut
    refine ⟨fun q => if q = n then B else S q, ?_⟩
    intro q hq
    rcases hq.eq_or_lt with rfl | lt
    · simp only [ite_true,Nat.succ_ne_self,ite_false]
      exact ⟨small,stable,fun _ => Finset.inter_subset_left⟩
    · simpa [lt.ne', show q+1 ≠ n by omega] using hs q lt
  have down : ∀ n, Tail n → Tail 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun h => ih (extend n h)
  obtain ⟨S,hs⟩ := down N start
  exact ⟨S, monotone_nat_of_le_succ fun q => (hs q (Nat.zero_le q)).2.2,
    fun q => ⟨(hs q (Nat.zero_le q)).1,(hs q (Nat.zero_le q)).2.1⟩⟩

/-- A single increasing sequence of physical boxes works for all extensions,
mixtures and thresholds, including zero. Empty families and sides are allowed. -/
theorem triangle_nested (T : J → (∀ i, X i) → F) (hd : Fintype.card I = 3) :
    ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * (q+1).choose 2) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (a : J → E),
        let U := fun x => ∑ j, a j * g (T j x)
        min q (rank (ordinary_nonempty hd) (box U (S q) ())) =
          min q (rank (ordinary_nonempty hd) U) := by
  obtain ⟨S,mono,hs⟩ := nested_slice T hd
  refine ⟨S,mono,fun q => ⟨(hs q).1,?_⟩⟩
  intro E _ g a U
  rw [partitionRank_box_keep hd, partitionRank_eq _ hd, partitionRank_eq _ hd]
  exact (hs q).2 E g a

#check partitionRank_box_keep
#print axioms partitionRank_box_keep
#check triangle_nested
#print axioms triangle_nested
end SliceCore.TensorTransport.Power.Karam

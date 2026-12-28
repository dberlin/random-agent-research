module

public import PivotCorrection
public import PhysicalSlices

/-! Restoration in Theorem 32, allowing empty sides. A single extension on
all valid tuples, not a separately chosen decomposition on each box. -/

@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.PivotSchedule
open Classical Finset Rect

variable {I F : Type} [Field F] [Fintype I] [Nonempty I]
  {X : I → Type} [∀ i, Fintype (X i)]

private theorem indexed {J : Type} [Fintype J] (T : (∀ i, X i) → F)
    (slot : J → I) (f : ∀ j, X (slot j) → F) (g : J → (∀ i, X i) → F)
    (away : ∀ j x y, (∀ i, i ≠ slot j → x i = y i) → g j x = g j y)
    (eq : ∀ x, T x = ∑ j, f j (x (slot j)) * g j x) :
    Rect.rank T ≤ Fintype.card J := by
  let e := (Fintype.equivFin J).symm
  refine (Rect.has_rank T).2 _ ⟨⟨fun j => slot (e j), fun j => f (e j),
    fun j => g (e j), fun j => away (e j), ?_⟩⟩
  intro x
  exact (eq x).trans (e.sum_comp (fun j => f j (x (slot j)) * g j x)).symm

theorem add_bound (T U : (∀ i, X i) → F) :
    Rect.rank (T + U) ≤ Rect.rank T + Rect.rank U := by
  obtain ⟨A⟩ := (Rect.has_rank T).1
  obtain ⟨B⟩ := (Rect.has_rank U).1
  let s := Sum.elim A.slot B.slot
  let f : ∀ j, X (s j) → F := fun j => match j with
    | .inl a => A.factor a
    | .inr b => B.factor b
  have h := indexed (T + U) s f (Sum.elim A.rest B.rest) (by
    rintro (a | b)
    · exact A.away a
    · exact B.away b) (by
    intro x
    rw [Pi.add_apply, A.eq_sum, B.eq_sum, Fintype.sum_sum_type]
    rfl)
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

/-- The cost of the telescoping correction, measured by the same minimum
as the uncorrected and recursive tables. -/
theorem correction_rank {Y : I → Type} [∀ i, Fintype (Y i)]
    (r : ∀ i, Y i → X i) (P : ∀ i, Finset (X i)) (c : ∀ i, Y i → P i → F)
    (T : (∀ i, X i) → F) :
    Rect.rank ((fun y : ∀ i, Y i => T (fun i => r i (y i))) -
      act (fun i => correct (r i) (P i) (c i)) T) ≤ ∑ i, (P i).card := by
  obtain ⟨B, away, eq⟩ := correction_slices r P c T
  have h := indexed ((fun y : ∀ i, Y i => T (fun i => r i (y i))) -
      act (fun i => correct (r i) (P i) (c i)) T)
    (fun j : Σ i, ↥(P i) => j.1) (fun j v => c j.1 v j.2)
    (fun j => B j.1 j.2) (fun j => away j.1 j.2) (by
      intro y
      rw [Fintype.sum_sigma]
      exact eq y)
  simpa only [Fintype.card_sigma, Fintype.card_coe] using h

/-- Assign each tuple outside `S` to one of its missing positions. Evaluating
at the assigned label makes the remaining factor independent of that axis. -/
theorem outside_rank (S : ∀ i, Finset (X i)) (T : (∀ i, X i) → F) :
    Rect.rank (T - keep S T) ≤ ∑ i, (univ \ S i).card := by
  let J := Σ i, ↥(univ \ S i)
  let hit (x : ∀ i, X i) (j : J) := x j.1 = j.2.val
  let pick (x : ∀ i, X i) : Option J :=
    if h : ∃ j, hit x j then some (Classical.choose h) else none
  let g (j : J) (x : ∀ i, X i) :=
    let y := Function.update x j.1 j.2.val
    if pick y = some j then T y else 0
  have h := indexed (T - keep S T) (fun j : J => j.1)
    (fun j v => if v = j.2.val then 1 else 0) g (by
      intro j x y same
      have e : Function.update x j.1 j.2.val = Function.update y j.1 j.2.val := by
        funext i
        by_cases hi : i = j.1
        · subst i; simp
        · simp only [Function.update_of_ne hi, same i hi]
      simp only [g, e]) (by
      intro x
      rw [Pi.sub_apply]
      by_cases inside : ∀ i, x i ∈ S i
      · rw [keep, ite_eq_left inside, sub_self]
        symm
        apply sum_eq_zero
        intro j _
        have ne : x j.1 ≠ j.2.val := fun e =>
          (mem_sdiff.mp j.2.property).2 (e ▸ inside j.1)
        rw [ite_eq_right ne, zero_mul]
      · have ex : ∃ j, hit x j := by
          obtain ⟨i,hi⟩ := not_forall.mp inside
          exact ⟨⟨i, x i, mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩, rfl⟩
        let j := Classical.choose ex
        have hj : x j.1 = j.2.val := Classical.choose_spec ex
        have chosen : pick x = some j := by simp only [pick, dite_eq_left ex, j]
        rw [keep, ite_eq_right inside, sub_zero, sum_eq_single j]
        · simp [g, ← hj, chosen]
        · intro k _ ne
          by_cases hk : x k.1 = k.2.val
          · simp [g, ← hk, chosen, Ne.symm ne]
          · rw [ite_eq_right hk, zero_mul]
        · exact fun hj' => (hj' (mem_univ _)).elim)
  simpa only [J, Fintype.card_sigma, Fintype.card_coe] using h

/-- Lift a single completion of the restricted table to the original alphabets. -/
theorem restore (S : ∀ i, Finset (X i)) (T : (∀ i, X i) → F)
    (valid : (∀ i, X i) → Prop) (U : (∀ i, ↥(S i)) → F)
    (agree : ∀ y : ∀ i, ↥(S i), valid (fun i => (y i).val) → U y = T (fun i => (y i).val)) :
    ∃ W : (∀ i, X i) → F, (∀ x, valid x → W x = T x) ∧
      Rect.rank W ≤ Rect.rank U + ∑ i, (univ \ S i).card := by
  let V (x : ∀ i, X i) := if h : ∀ i, x i ∈ S i then U (fun i => ⟨x i, h i⟩) else 0
  have eq : (fun y : ∀ i, ↥(S i) => V (fun i => (y i).val)) = U := by
    funext y
    simp only [V, dite_eq_left (show ∀ i, (y i).val ∈ S i from fun i => (y i).property)]
  obtain ⟨D⟩ := (Rect.has_rank U).1
  obtain ⟨E, _⟩ := (physical_iff (slot := D.slot) S V).mpr (by rw [eq]; exact ⟨D, rfl⟩)
  refine ⟨keep S V + (T - keep S T), ?_, (add_bound _ _).trans
    (Nat.add_le_add ((Rect.has_rank _).2 _ ⟨E⟩) (outside_rank S T))⟩
  intro x hx
  by_cases h : ∀ i, x i ∈ S i
  · have e : V x = T x := by
      simp only [V, dite_eq_left h]
      exact agree (fun i => ⟨x i, h i⟩) hx
    simp only [Pi.add_apply, Pi.sub_apply, keep, ite_eq_left h, e, sub_self, add_zero]
  · simp [keep, h]

#print axioms correction_rank
#print axioms outside_rank
#print axioms restore
end SliceCore.TensorTransport.PivotSchedule

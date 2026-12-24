module

public import PatternBox
public import PatternRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical
variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- One box for every extension, combination and nonempty family of allowed partitions. -/
theorem family (T : J → (∀ i, X i) → F) (q : ℕ) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      Stable T q S ∧ ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E)
        (R : Set (Pattern I)) (hr : R.Nonempty),
        let U := fun x => ∑ j, c j * g (T j x)
        min q (rank hr (Rect.keep S U)) = min q (rank hr U) := by
  obtain ⟨S, size, keep⟩ := pattern_box T q
  exact ⟨S, size, keep, fun E _ g c _ hr => truncated hr _ S q (keep E g c)⟩

/-- A single tensor of base rank k retains its exact rank over every extension. -/
theorem exact_extensions (T : (∀ i, X i) → F) {R : Set (Pattern I)} (hr : R.Nonempty) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ cost (rank hr T) (Fintype.card I - 1)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E),
        rank hr (Rect.keep S (fun x => g (T x))) = rank hr (fun x => g (T x)) := by
  obtain ⟨S, size, _, keep⟩ := family (fun _ : Unit => T) (rank hr T)
  refine ⟨S, by simpa using size, ?_⟩
  intro E _ g
  let U := fun x => g (T x)
  have h : min (rank hr T) (rank hr (Rect.keep S U)) = min (rank hr T) (rank hr U) := by
    simpa only [Fintype.sum_unique, one_mul] using keep E g (fun _ => 1) R hr
  obtain ⟨p, ok, rep⟩ := ranked hr U
  have le : rank hr (Rect.keep S U) ≤ rank hr U := rank_le hr ⟨p, ok, rep.masked S⟩
  have base : rank hr U ≤ rank hr T := map_rank_le hr T g
  rwa [min_eq_right (le.trans base), min_eq_right base] at h

theorem threshold (T : (∀ i, X i) → F) (q : ℕ) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ cost q (Fintype.card I - 1)) ∧
      ∀ (R : Set (Pattern I)) (hr : R.Nonempty), q ≤ rank hr T → q ≤ rank hr (Rect.keep S T) := by
  obtain ⟨S, size, _, keep⟩ := family (fun _ : Unit => T) q
  refine ⟨S, by simpa using size, fun R hr high => ?_⟩
  have h : min q (rank hr (Rect.keep S T)) = min q (rank hr T) := by
    simpa using keep F (RingHom.id F) (fun _ => 1) R hr
  rw [min_eq_left high] at h
  exact min_eq_left_iff.mp h

theorem high_family (T : J → (∀ i, X i) → F) (q : ℕ) {R : Set (Pattern I)} (hr : R.Nonempty)
    (high : ∀ c : J → F, c ≠ 0 → q ≤ rank hr (fun x => ∑ j, c j * T j x)) :
    ∃ S : ∀ i, Finset (X i), (∀ i, (S i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      ∀ c : J → F, c ≠ 0 → q ≤ rank hr (Rect.keep S (fun x => ∑ j, c j * T j x)) := by
  obtain ⟨S, size, _, keep⟩ := family T q
  refine ⟨S, size, fun c hc => ?_⟩
  have eq : min q (rank hr (Rect.keep S (fun x => ∑ j, c j * T j x))) =
      min q (rank hr (fun x => ∑ j, c j * T j x)) := keep F (RingHom.id F) c R hr
  rw [min_eq_left (high c hc)] at eq
  exact min_eq_left_iff.mp eq

#check family
#check exact_extensions
#check threshold
#check high_family
#print axioms family
#print axioms exact_extensions
#print axioms threshold
#print axioms high_family
end SliceCore.Block.Rectangular

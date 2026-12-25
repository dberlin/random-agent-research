module

public import JointPhysical
public import JointHighAxes
public import Generated

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m M H : ℕ} {V K : Type} [Fintype V] [Field K] {T : Fin m → ℕ}
  {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}

/-- On a cut inside `I`, raising the outside threshold only deletes columns. -/
private theorem upper_cell_cut_le (T : Fin m → ℕ) (idx : Fin m → V → ℕ)
    (f : Table (Fin m) V K) (I : Finset (Fin m)) (H : ℕ) (c : Fin m → Fin m)
    (S : Finset (Fin m)) (sub : S ⊆ I) :
    (fullCut (cellPart T idx (upperPart idx f I H) c) S).rank ≤
      (fullCut (cellPart T idx f c) S).rank := by
  let high := fun y : Fin m → V => ∀ a ∉ I, H < idx a (y a)
  let v : {y // high y} → Fin m → V := Subtype.val
  let D := fullCut (cellPart T idx (upperPart idx f I H) c) S
  let B := fullCut (cellPart T idx f c) S
  have entry (x y : Fin m → V) : D x y = if high y then B x y else 0 := by
    have cond : (∀ a ∉ I, H < idx a (if a ∈ S then x a else y a)) ↔ high y := by
      unfold high
      apply forall_congr'
      intro a
      apply forall_congr'
      intro ha
      rw [ite_eq_right (show a ∉ S from fun hs => ha (sub hs))]
    simp only [D, B, fullCut, Matrix.of_apply, cellPart, upperPart, cond]
    split_ifs <;> rfl
  have support (x y) (h : D x y ≠ 0) : x ∈ Set.range id ∧ y ∈ Set.range v := by
    refine ⟨⟨x, rfl⟩, ⟨⟨y, ?_⟩, rfl⟩⟩
    by_contra bad
    exact h ((entry x y).trans (ite_eq_right bad))
  have eq : D.submatrix id v = B.submatrix id v := by
    ext x y
    exact (entry x (v y)).trans (ite_eq_left y.property)
  rw [rank_on_support D id v support, eq]
  exact B.rank_submatrix_le _ _

/-- At any outside threshold at least `T d`, the smaller prefix rank pays
for one side of each cell and the full upper cut pays for grouping the other. -/
theorem outer_price (mono : Monotone T) (pack : Packed T idx f) (count : m^m ≤ M)
    (σ : Equiv.Perm (Fin m)) (d : Fin m) (le : T d ≤ H) (L : ℕ)
    (prev : ∀ a b, CutAt T idx f d.val a b → min a b ≤ L)
    (S : Finset (Fin m)) (sub : S ⊆ firstAxes σ (d.val+1)) :
    let I := firstAxes σ (d.val+1)
    let g := upperPart idx f I H
    (fullCut g S).rank ≤ M * (L * max (fullCut g I).rank 1) := by
  intro I g
  change S ⊆ I at sub
  let B := fun c => fullCut (cellPart T idx g c) S
  have eq : (∑ c ∈ cells T idx g, B c) = fullCut g S := by
    ext x y
    rw [Matrix.sum_apply]
    simpa only [Finset.sum_apply, B, fullCut, Matrix.of_apply] using
      congrFun (sum_cells (upper_packed pack I H)) (fun a => if a ∈ S then x a else y a)
  rw [← eq]
  refine sum_rank_bound _ B ((cells_card T idx g).trans count) ?_
  intro c hc
  have active : c ∈ cells T idx (upperPart idx f I (T d)) := by
    obtain ⟨x, hx, hit⟩ := mem_cells.mp hc
    unfold g upperPart at hx
    split at hx
    case isFalse => exact (hx rfl).elim
    case isTrue high =>
      refine mem_cells.mpr ⟨x, ?_, hit⟩
      rwa [upperPart, ite_eq_left (fun a ha => le.trans_lt (high a ha))]
  obtain ⟨orig, order, _⟩ := upper_cell mono pack σ d active
  change firstAxes (Tuple.sort c) (d.val+1) = I at order
  have small := prev _ _ ⟨d.isLt, c, orig, S, rfl, rfl⟩
  unfold sideRank at small
  rw [order, inter_eq_left.mpr sub] at small
  rcases min_le_iff.mp small with left | right
  · exact ((upper_cell_cut_le T idx f I H c S sub).trans left).trans
      (Nat.le_mul_of_pos_right L (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)))
  have disj : Disjoint S (Sᶜ ∩ I) :=
    disjoint_left.mpr fun _ ha hb => (mem_compl.mp (mem_inter.mp hb).1) ha
  have union : S ∪ (Sᶜ ∩ I) = I := by
    ext a
    by_cases ha : a ∈ S
    · simp [ha, sub ha]
    · simp [ha]
  have bound : (B c).rank ≤ (fullCut (cellPart T idx g c) (Sᶜ ∩ I)).rank *
      (fullCut (cellPart T idx g c) (S ∪ (Sᶜ ∩ I))).rank :=
    grouped_rank (cellPart T idx g c) S (Sᶜ ∩ I) disj
  rw [union] at bound
  exact bound.trans (Nat.mul_le_mul
    ((upper_cell_cut_le T idx f I H c _ inter_subset_right).trans right)
    ((cell_le T idx g c I).trans (le_max_left _ _)))

#check outer_price
#print axioms outer_price
end SliceCore.Block.Joint

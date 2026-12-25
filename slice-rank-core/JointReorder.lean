module

public import JointPhysical
public import JointHighAxes
public import JointLocal

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {T : Fin m → ℕ} {idx : ∀ a, X a → ℕ} {f : (∀ a, X a) → K} {M i : ℕ}

/-- Price a projection of the entire upper table, not merely a restriction
of one low slice. Each contributing box may have a different last low axis. -/
theorem upper_price (mono : Monotone T) (pack : Packed T idx f)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a)) (count : m^m ≤ M)
    (σ : Equiv.Perm (Fin m)) (hi : i+1 < m) (S : Finset (Fin m))
    (sub : S ⊆ firstAxes σ (i+2))
    (active : (cells T idx (upperPart idx f (firstAxes σ (i+2)) (T ⟨i+1,hi⟩))).Nonempty) :
    let I := firstAxes σ (i+2)
    let g := upperPart idx f I (T ⟨i+1,hi⟩)
    Priced (CutAt T idx f) i (T ⟨i+1,hi⟩) (fullCut g I).rank M (fullCut g S).rank := by
  intro I g
  let d : Fin m := ⟨i+1,hi⟩
  let B := fun c => fullCut (cellPart T idx g c) S
  have eq : (∑ c ∈ cells T idx g, B c) = fullCut g S := by
    ext x y
    rw [Matrix.sum_apply]
    simpa only [Finset.sum_apply, B, fullCut, Matrix.of_apply] using
      congrFun (sum_cells (upper_packed pack I (T d))) (fun a => if a ∈ S then x a else y a)
  rw [← eq]
  refine price_cells _ active B ((cells_card T idx g).trans count) ?_
  intro c hc
  obtain ⟨orig,order,same⟩ := upper_cell mono pack σ d hc
  change firstAxes (Tuple.sort c) (i+2) = I at order
  change cellPart T idx g c = cellPart T idx f c at same
  have span : (fullCut (cellPart T idx f c) (firstAxes (Tuple.sort c) (i+2))).rank ≤
      (fullCut g I).rank := by
    rw [order,← same]
    exact cell_le T idx g c I
  refine ⟨_,cell_projected orig hi S (ordered_length mono pack orig pos inj d) span,?_⟩
  unfold B sideRank
  rw [same,order,inter_eq_left.mpr sub]

/-- Both sides are priced by one and the same maximum. The largest low
subset is selected only after forming the full slice family. -/
theorem upper_step (mono : Monotone T) (pack : Packed T idx f)
    (pos : ∀ a u, 0 < idx a u) (inj : ∀ a, Function.Injective (idx a)) (count : m^m ≤ M)
    {c : Fin m → Fin m} (hc : c ∈ cells T idx f) (hi : i+1 < m) (S : Finset (Fin m))
    (high : ∀ j > (⟨i+1,hi⟩ : Fin m), ∀ u ∈ band T idx (Tuple.sort c j) (c (Tuple.sort c j)),
      T ⟨i+1,hi⟩ < idx (Tuple.sort c j) u)
    {q : ℕ} (hp : 0 < T ⟨i+1,hi⟩)
    (tests : SliceTests idx f (firstAxes (Tuple.sort c) (i+2)) (T ⟨i+1,hi⟩) q) :
    let r := sideRank (cellPart T idx f c) (Tuple.sort c) (i+2)
    ∃ w U, T ⟨i+1,hi⟩ * (w-1) ≤ q*U ∧ Priced (CutAt T idx f) i (T ⟨i+1,hi⟩) w M U ∧
      r S ≤ U ∧ r Sᶜ ≤ U := by
  intro r
  let σ := Tuple.sort c
  let d : Fin m := ⟨i+1,hi⟩
  let I := firstAxes σ (i+2)
  let g := upperPart idx f I (T d)
  have active : c ∈ cells T idx g := by
    apply upper_on_cell idx f I (T d) hc
    intro a ha
    have lt : d < σ.symm a := by
      change a ∉ firstAxes σ (d.val+1) at ha
      rw [mem_firstAxes] at ha
      omega
    rw [← σ.apply_symm_apply a]
    exact high (σ.symm a) lt
  have same : cellPart T idx g c = cellPart T idx f c := (upper_cell mono pack σ d active).2.2
  let cost := fun A => (fullCut g A).rank
  obtain ⟨A,hA,top⟩ := exists_max_image I.powerset cost ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have bound (B) (hb : B ⊆ I) : cost B ≤ cost A := top B (mem_powerset.mpr hb)
  have le (B) : r B ≤ cost A := by
    change (fullCut (cellPart T idx f c) (B ∩ I)).rank ≤ _
    rw [← same]
    exact (cell_le T idx g c _).trans (bound _ (inter_subset_right))
  exact ⟨_,cost A,tests.charge hp bound,
    upper_price mono pack pos inj count σ hi A (mem_powerset.mp hA) ⟨c,active⟩,le S,le Sᶜ⟩

#check upper_price
#print axioms upper_price
#check upper_step
#print axioms upper_step
end SliceCore.Block.Joint

module

public import JointTail
public import JointOrder

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} {K : Type} [Field K]
  {T : Fin m → ℕ} {idx : ∀ a, X a → ℕ} {f : (∀ a, X a) → K}

theorem upper_packed (pack : Packed T idx f) (I : Finset (Fin m)) (H : ℕ) :
    Packed T idx (upperPart idx f I H) := by
  intro x hx
  exact pack x fun h => hx (by simp [upperPart, h])

variable [∀ a, Fintype (X a)] {c : Fin m → Fin m}

/-- A cell meeting the upper restriction has the prescribed low axes, and
its entire box survives the restriction. -/
theorem upper_cell (mono : Monotone T) (pack : Packed T idx f)
    (σ : Equiv.Perm (Fin m)) (d : Fin m)
    (hc : c ∈ cells T idx (upperPart idx f (firstAxes σ (d.val + 1)) (T d))) :
    c ∈ cells T idx f ∧ firstAxes (Tuple.sort c) (d.val + 1) = firstAxes σ (d.val + 1) ∧
    cellPart T idx (upperPart idx f (firstAxes σ (d.val + 1)) (T d)) c = cellPart T idx f c := by
  obtain ⟨x, hx, hit⟩ := mem_cells.mp hc
  unfold upperPart at hx
  split at hx
  case isFalse => exact (hx rfl).elim
  case isTrue high =>
    refine ⟨mem_cells.mpr ⟨x, hx, hit⟩, ?_, ?_⟩
    · have tail : ∀ j > d, T d < idx (σ j) (x (σ j)) := by
        intro j hj
        exact high _ (by simp [mem_firstAxes, hj.not_ge])
      ext a
      have h := high_cell_order mono pack hx hit σ d tail ((Tuple.sort c).symm a)
      rw [Equiv.apply_symm_apply] at h
      simpa only [mem_firstAxes, Nat.lt_succ_iff, Fin.le_def] using h.symm
    · funext y
      by_cases hy : InCell T idx c y
      · have keep : ∀ a ∉ firstAxes σ (d.val + 1), T d < idx a (y a) := by
          intro a ha
          exact lt_of_not_ge fun le => (high a ha).not_ge
            ((band_le_iff mono (hit a) d).mpr ((band_le_iff mono (hy a) d).mp le))
        simp only [cellPart, ite_eq_left hy, upperPart, ite_eq_left keep]
      · simp [cellPart, hy]

#check upper_packed
#check upper_cell
#print axioms upper_packed
#print axioms upper_cell

end SliceCore.Block.Joint

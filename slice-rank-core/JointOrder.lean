module

public import JointCells

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ}

/-- The axes visited in the first `k` positions of `σ`. -/
def firstAxes (σ : Equiv.Perm (Fin m)) (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun a => (σ.symm a).val < k)

theorem mem_firstAxes {σ : Equiv.Perm (Fin m)} {k : ℕ} {a : Fin m} :
    a ∈ firstAxes σ k ↔ (σ.symm a).val < k := by
  simp [firstAxes]

theorem firstAxes_zero (σ : Equiv.Perm (Fin m)) : firstAxes σ 0 = ∅ := by
  ext a
  simp [mem_firstAxes]

theorem firstAxes_all (σ : Equiv.Perm (Fin m)) : firstAxes σ m = univ := by
  ext a
  simp [mem_firstAxes]

theorem firstAxes_succ (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    firstAxes σ (i.val + 1) = insert (σ i) (firstAxes σ i.val) := by
  ext a
  rw [mem_insert, mem_firstAxes, mem_firstAxes, Nat.lt_succ_iff, le_iff_eq_or_lt,
    ← Fin.ext_iff, Equiv.symm_apply_eq]

theorem notMem_firstAxes (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    σ i ∉ firstAxes σ i.val := by
  simp [mem_firstAxes]

theorem split_firstAxes (σ : Equiv.Perm (Fin m)) (i : Fin m) (S : Finset (Fin m)) :
    (S ∩ firstAxes σ (i.val + 1) = S ∩ firstAxes σ i.val ∧
      Sᶜ ∩ firstAxes σ (i.val + 1) = insert (σ i) (Sᶜ ∩ firstAxes σ i.val)) ∨
    (Sᶜ ∩ firstAxes σ (i.val + 1) = Sᶜ ∩ firstAxes σ i.val ∧
      S ∩ firstAxes σ (i.val + 1) = insert (σ i) (S ∩ firstAxes σ i.val)) := by
  rw [firstAxes_succ]
  by_cases ha : σ i ∈ S
  · exact Or.inr ⟨inter_insert_of_notMem (by simpa using ha), inter_insert_of_mem ha⟩
  · exact Or.inl ⟨inter_insert_of_notMem ha, inter_insert_of_mem (mem_compl.mpr ha)⟩

/-- Reordering within either side of a cut preserves its prefix. -/
theorem firstAxes_eq_of_sep (σ τ : Equiv.Perm (Fin m)) {k : ℕ}
    (h : ∀ i j : Fin m, i.val < k → k ≤ j.val → τ.symm (σ i) < τ.symm (σ j)) :
    firstAxes σ k = firstAxes τ k := by
  have size : #(firstAxes σ k) = #(firstAxes τ k) :=
    card_equiv (σ.symm.trans τ) (fun a => by simp [mem_firstAxes])
  by_cases sub : firstAxes σ k ⊆ firstAxes τ k
  · exact eq_of_subset_of_card_le sub size.ge
  obtain ⟨a, ha, ha'⟩ := not_subset.mp sub
  apply Eq.symm
  apply eq_of_subset_of_card_le _ size.le
  intro b hb
  by_contra hb'
  have hab := h (σ.symm a) (σ.symm b) (mem_firstAxes.mp ha)
    (le_of_not_gt (mt mem_firstAxes.mpr hb'))
  simp only [Equiv.apply_symm_apply] at hab
  exact ha' (mem_firstAxes.mpr (lt_trans (Fin.lt_def.mp hab) (mem_firstAxes.mp hb)))

#check firstAxes
#check mem_firstAxes
#check firstAxes_zero
#check firstAxes_all
#check firstAxes_succ
#check notMem_firstAxes
#check split_firstAxes
#check firstAxes_eq_of_sep
#print axioms mem_firstAxes
#print axioms firstAxes_zero
#print axioms firstAxes_all
#print axioms firstAxes_succ
#print axioms notMem_firstAxes
#print axioms split_firstAxes
#print axioms firstAxes_eq_of_sep

end SliceCore.Block.Joint

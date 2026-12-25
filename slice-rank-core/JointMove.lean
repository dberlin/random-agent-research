module

public import JointFlat
public import JointOrder

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {f : (∀ a, X a) → K} {S : Finset (Fin m)} {a : Fin m}

/-- The cost of moving a physical axis uses only the letters supporting the
current table. There is no nonemptiness requirement on the other axes. -/
theorem fullCut_insert (ha : a ∉ S) (s : Finset (X a))
    (supp : ∀ x, f x ≠ 0 → x a ∈ s) :
    (fullCut f (insert a S)).rank ≤ (fullCut f S).rank * Fintype.card ↥s := by
  let u (p : (∀ j, X j) × ↥s) := Function.update p.1 a p.2.val
  let v (p : ↥s × (∀ j, X j)) := Function.update p.2 a p.1.val
  have support : ∀ x y, fullCut f (insert a S) x y ≠ 0 →
      x ∈ Set.range u ∧ y ∈ Set.range id := by
    intro x y h
    have hx : x a ∈ s := by
      have e := supp (fun j => if j ∈ insert a S then x j else y j) h
      simpa only [mem_insert_self, ite_true] using e
    exact ⟨⟨(x,⟨_,hx⟩), by simp [u]⟩,y,rfl⟩
  let t (x : ∀ j, X j) (b : ↥s) (y : ∀ j, X j) := fullCut f S x (v (b,y))
  have eq : (fullCut f (insert a S)).submatrix u id =
      Matrix.of (fun p y => t p.1 p.2 y) := by
    ext p y
    change f _ = f _
    congr 1
    funext j
    by_cases hj : j = a
    · subst j
      simp [u,v,ha]
    · simp [u,v,hj]
  rw [rank_on_support _ u id support,eq]
  exact (rank_move t).trans (Nat.mul_le_mul_right _ ((fullCut f S).rank_submatrix_le id v))

def sideRank (f : (∀ a, X a) → K) (σ : Equiv.Perm (Fin m)) (k : ℕ)
    (S : Finset (Fin m)) := (fullCut f (S ∩ firstAxes σ k)).rank

theorem side_move (σ : Equiv.Perm (Fin m)) (i : Fin m) (S : Finset (Fin m))
    (s : Finset (X (σ i))) (supp : ∀ x, f x ≠ 0 → x (σ i) ∈ s)
    {H : ℕ} (size : Fintype.card ↥s ≤ H) :
    Move H (sideRank f σ i.val S) (sideRank f σ i.val Sᶜ)
      (sideRank f σ (i.val+1) S) (sideRank f σ (i.val+1) Sᶜ) := by
  have step (A : Finset (Fin m)) :
      (fullCut f (insert (σ i) (A ∩ firstAxes σ i.val))).rank ≤ sideRank f σ i.val A * H :=
    (fullCut_insert (fun h => notMem_firstAxes σ i (mem_inter.mp h).2) s supp).trans
      (Nat.mul_le_mul_left _ size)
  unfold sideRank
  rcases split_firstAxes σ i S with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r]
  · exact Or.inl ⟨rfl,step _⟩
  · exact Or.inr ⟨rfl,step _⟩

#check fullCut_insert
#print axioms fullCut_insert
#check side_move
#print axioms side_move
end SliceCore.Block.Joint

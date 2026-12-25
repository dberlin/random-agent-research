module
public import AuxiliaryPencilPack
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset Function
variable {I D B : Type} {X : I → Type} {A : Finset I} {i j : I}
local notation "Pt" => Tuple X

structure Axes (X : I → Type) (A : Finset I) (i j : I) (D B : Type) where
  fresh : i ∉ A
  other : j ∉ A
  ne : j ≠ i
  left : X i ≃ D
  right : X j ≃ B

namespace Axes
variable (U : Axes X A i j D B)

def put (z : D × B) (x : Pt) := update (update x i (U.left.symm z.1)) j (U.right.symm z.2)

theorem put_i (z : D × B) (x : Pt) : U.put z x i = U.left.symm z.1 := by
  simp [put,update_of_ne U.ne.symm]

theorem put_j (z : D × B) (x : Pt) : U.put z x j = U.right.symm z.2 := by simp [put]

theorem put_k (z : D × B) (x : Pt) (k : I) (ki : k ≠ i) (kj : k ≠ j) : U.put z x k = x k := by
  simp [put,update_of_ne kj, update_of_ne ki]

theorem old (z : D × B) (x : Pt) (k : I) (hk : k ∈ A) : U.put z x k = x k :=
  U.put_k z x k (fun e => U.fresh (e ▸ hk)) (fun e => U.other (e ▸ hk))

def layer : Layer X A (insert i (insert j A)) (D × B) where
  sub := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  get := fun x => (U.left (x i),U.right (x j))
  put := U.put
  old := U.old
  cell := by intro z x; simp [U.put_i,U.put_j]
  localGet := by
    intro x y h
    rw [h i (by simp [U.fresh]), h j (by simp [U.other])]
  localPut := by
    intro z x y k h
    by_cases ki : k = i
    · subst k; rw [U.put_i,U.put_i]
    by_cases kj : k = j
    · subst k; rw [U.put_j,U.put_j]
    rw [U.put_k _ _ _ ki kj,U.put_k _ _ _ ki kj,h]
  restrict := by
    intro z x y h k hk
    rcases mem_insert.mp hk with rfl|hk
    · rw [U.put_i,U.put_i]
    rcases mem_insert.mp hk with rfl|hk
    · rw [U.put_j,U.put_j]
    rw [U.old _ _ _ hk,U.old _ _ _ hk,h k hk]
  back := by intro x k _; simp [put]

def rowSide (d : D) : Side U.layer i j Prod.fst Prod.snd where
  first := by simp [U.fresh]
  second := by simp [U.other]
  ne := U.ne
  dp := fun _ _ h => congrArg U.left h
  dq := fun _ _ h => congrArg U.right h
  rep := fun b => (d,b)
  right := fun _ => rfl
  agree := by
    intro z x k ki
    change U.put z x k = U.put (d,z.2) x k
    by_cases kj : k = j
    · subst k; rw [U.put_j,U.put_j]
    rw [U.put_k _ _ _ ki kj,U.put_k _ _ _ ki kj]

def colSide (b : B) : Side U.layer j i Prod.snd Prod.fst where
  first := by simp [U.other]
  second := by simp [U.fresh]
  ne := U.ne.symm
  dp := fun _ _ h => congrArg U.right h
  dq := fun _ _ h => congrArg U.left h
  rep := fun d => (d,b)
  right := fun _ => rfl
  agree := by
    intro z x k kj
    change U.put z x k = U.put (z.1,b) x k
    by_cases ki : k = i
    · subst k; rw [U.put_i,U.put_i]
    rw [U.put_k _ _ _ ki kj,U.put_k _ _ _ ki kj]
end Axes
end SliceCore.Block.Joint.TwoList.AuxPencil

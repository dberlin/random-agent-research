module

public import TensorBasis
public import TensorArm
public import TensorPivots

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module
variable {m n p d h₁ h₂ g : ℕ} {F : Type} [Field F]

/-- A coordinate complement to a singleton space. A corrected coordinate uses
only itself and earlier pivot coordinates, even when the pivots are not consecutive. -/
structure AxisCut (W : Submodule F (Fin m → F)) where
  size : ℕ
  keep : Fin size ↪o Fin m
  bound : ∀ i, (keep i).val ≤ finrank F W + i.val
  out : (Fin m → F) →ₗ[F] (Fin size → F)
  ext : (Fin size → F) →ₗ[F] (Fin m → F)
  at_keep : ∀ u i, ext u (keep i) = u i
  off : ∀ u j, j ∉ Set.range keep → ext u j = 0
  err : ∀ u, u - ext (out u) ∈ W
  kill : ∀ u ∈ W, out u = 0
  right : ∀ u, out (ext u) = u
  local_zero : ∀ u i, (∀ j ≤ keep i, u j = 0) → out u i = 0

/-- Apply independent linear maps along the three axes. -/
def tripleMap {a b c : ℕ} (A : (Fin m → F) →ₗ[F] (Fin a → F))
    (B : (Fin n → F) →ₗ[F] (Fin b → F)) (C : (Fin p → F) →ₗ[F] (Fin c → F)) :
    (Grid m n p → F) →ₗ[F] (Grid a b c → F) where
  toFun T t := A (fun i => B (fun j => C (fun k => T (i,j,k)) t.2.2) t.2.1) t.1
  map_add' T U := by
    funext t
    simp only [Pi.add_apply]
    simp_rw [show ∀ i j, (fun k => T (i,j,k) + U (i,j,k)) =
      (fun k => T (i,j,k)) + (fun k => U (i,j,k)) from fun _ _ => rfl, map_add, Pi.add_apply]
    exact congrFun ((congrArg A (funext fun i => congrFun
      (map_add B (fun j => C (fun k => T (i,j,k)) t.2.2)
        (fun j => C (fun k => U (i,j,k)) t.2.2)) t.2.1)).trans (map_add A _ _)) t.1
  map_smul' r T := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply]
    simp_rw [show ∀ i j, (fun k => r • T (i,j,k)) = r • (fun k => T (i,j,k)) from
      fun _ _ => rfl, map_smul, Pi.smul_apply]
    exact congrFun ((congrArg A (funext fun i => congrFun
      (map_smul B r (fun j => C (fun k => T (i,j,k)) t.2.2)) t.2.1)).trans (map_smul A _ _)) t.1

/-- The fixed generators of the augmented system, including the target among the
full generators. The three cylinder spaces need not have independent generators. -/
structure Presentation (S U : Submodule F (Grid m n p → F)) (q : ℕ) where
  X : Submodule F (Fin m → F)
  Y : Submodule F (Fin n → F)
  Z : Submodule F (Fin p → F)
  d : ℕ
  h₁ : ℕ
  h₂ : ℕ
  g : ℕ
  P : Fin d → Fin m → Fin n → F
  Q : Fin h₁ → Fin m → Fin p → F
  R : Fin h₂ → Fin n → Fin p → F
  G : Fin g → Grid m n p → F
  budget : finrank F X + finrank F Y + finrank F Z + d + (h₁+h₂) + g ≤ q
  left : ∀ T : Grid m n p → F, (∀ j k, (fun i => T (i,j,k)) ∈ X) → T ∈ S
  middle : ∀ T : Grid m n p → F, (∀ i k, (fun j => T (i,j,k)) ∈ Y) → T ∈ S
  last : ∀ T : Grid m n p → F, (∀ i j, (fun k => T (i,j,k)) ∈ Z) → T ∈ S
  xy : ∀ l (u : Fin p → F), (fun t => P l t.1 t.2.1 * u t.2.2) ∈ S
  xz : ∀ l (v : Fin n → F), (fun t => Q l t.1 t.2.2 * v t.2.1) ∈ S
  yz : ∀ l (w : Fin m → F), (fun t => R l t.2.1 t.2.2 * w t.1) ∈ S
  cover : ∀ T ∈ U, ∃ (A B C : Grid m n p → F) (u : Fin d → Fin p → F)
      (v : Fin h₁ → Fin n → F) (w : Fin h₂ → Fin m → F) (r : Fin g → F),
    (∀ j k, (fun i => A (i,j,k)) ∈ X) ∧ (∀ i k, (fun j => B (i,j,k)) ∈ Y) ∧
    (∀ i j, (fun k => C (i,j,k)) ∈ Z) ∧ T = A+B+C +
      (∑ l, fun t => P l t.1 t.2.1 * u l t.2.2) + (∑ l, fun t => Q l t.1 t.2.2 * v l t.2.1) +
      (∑ l, fun t => R l t.2.1 t.2.2 * w l t.1) + ∑ l, r l • G l

#check tripleMap
#print axioms tripleMap
end SliceCore.Block.TensorBasis

module

public import ProbeQuotient

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical
variable {m n p a b c q : ℕ} {F : Type} [Field F]

private theorem fibre_mem (W : Submodule F (Fin m → F))
    (L : (Fin n → F) →ₗ[F] (Fin b → F)) (j : Fin b) (T : Fin m → Fin n → F)
    (h : ∀ k, (fun i => T i k) ∈ W) : (fun i => L (T i) j) ∈ W := by
  let e := Pi.basisFun F (Fin n)
  have eq : (fun i => L (T i) j) = ∑ k, L (e k) j • (fun i => T i k) := by
    funext i
    have r := congrFun (congrArg L (e.sum_repr (T i))) j
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      e, Pi.basisFun_repr, mul_comm] using r.symm
  rw [eq]
  exact W.sum_mem fun k _ => W.smul_mem _ (h k)

private theorem out_mul (L : (Fin m → F) →ₗ[F] (Fin a → F)) (u : Fin m → F) (r : F)
    (i : Fin a) : L (fun k => u k * r) i = L u i * r := by
  simp_rw [mul_comm _ r]
  exact congrFun (map_smul L r u) i

private theorem mul_out (L : (Fin m → F) →ₗ[F] (Fin a → F)) (r : F) (u : Fin m → F)
    (i : Fin a) : L (fun k => r * u k) i = r * L u i :=
  congrFun (map_smul L r u) i

variable {S U : Submodule F (Grid m n p → F)}

theorem Presentation.projected (H : Presentation S U q)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z) :
    ∃ (P : Fin H.d → Fin A.size → Fin B.size → F)
      (Q : Fin H.h₁ → Fin A.size → Fin C.size → F)
      (R : Fin H.h₂ → Fin B.size → Fin C.size → F)
      (G : Fin H.g → Fin A.size → Fin B.size → Fin C.size → F),
      (∀ T ∈ U, ∃ (u : Fin H.d → Fin C.size → F) (v : Fin H.h₁ → Fin B.size → F)
          (w : Fin H.h₂ → Fin A.size → F) (r : Fin H.g → F), ∀ i j k,
        tripleMap A.out B.out C.out T (i,j,k) =
          (∑ l, P l i j * u l k) + (∑ l, Q l i k * v l j) +
          (∑ l, R l j k * w l i) + ∑ l, G l i j k * r l) ∧
      (∀ i (u : Fin C.size → F), ∃ T ∈ S, tripleMap A.out B.out C.out T =
        fun t => P i t.1 t.2.1 * u t.2.2) ∧
      (∀ i (v : Fin B.size → F), ∃ T ∈ S, tripleMap A.out B.out C.out T =
        fun t => Q i t.1 t.2.2 * v t.2.1) ∧
      (∀ i (w : Fin A.size → F), ∃ T ∈ S, tripleMap A.out B.out C.out T =
        fun t => R i t.2.1 t.2.2 * w t.1) := by
  let O := tripleMap A.out B.out C.out
  let P := fun l i j => A.out (fun x => B.out (H.P l x) j) i
  let Q := fun l i k => A.out (fun x => C.out (H.Q l x) k) i
  let R := fun l j k => B.out (fun y => C.out (H.R l y) k) j
  have xy (l) (u : Fin p → F) : O (fun t => H.P l t.1 t.2.1 * u t.2.2) =
      fun t => P l t.1 t.2.1 * C.out u t.2.2 := by
    funext t
    dsimp [O, tripleMap, P]
    simp_rw [mul_out C.out, out_mul B.out, out_mul A.out]
  have xz (l) (v : Fin n → F) : O (fun t => H.Q l t.1 t.2.2 * v t.2.1) =
      fun t => Q l t.1 t.2.2 * B.out v t.2.1 := by
    funext t
    dsimp [O, tripleMap, Q]
    simp_rw [out_mul C.out, mul_out B.out, out_mul A.out]
  have yz (l) (w : Fin m → F) : O (fun t => H.R l t.2.1 t.2.2 * w t.1) =
      fun t => R l t.2.1 t.2.2 * A.out w t.1 := by
    funext t
    dsimp [O, tripleMap, R]
    simp_rw [out_mul C.out, out_mul B.out, mul_out A.out]
  refine ⟨P, Q, R, fun l i j k => O (H.G l) (i,j,k), ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨X, Y, Z, u, v, w, r, hx, hy, hz, rfl⟩ := H.cover T hT
    have eX : O X = 0 := by
      funext t
      exact congrFun (A.kill _ (fibre_mem H.X B.out t.2.1
        (fun i j => C.out (fun k => X (i,j,k)) t.2.2) fun j =>
          fibre_mem H.X C.out t.2.2 (fun i k => X (i,j,k)) (hx j))) t.1
    have eY : O Y = 0 := by
      funext t
      have e (i) := B.kill _ (fibre_mem H.Y C.out t.2.2 (fun j k => Y (i,j,k)) (hy i))
      dsimp [O, tripleMap]
      simp_rw [e]
      exact congrFun (map_zero A.out) t.1
    have eZ : O Z = 0 := by
      funext t
      have e (i j) := C.kill _ (hz i j)
      dsimp [O, tripleMap]
      simp_rw [e]
      change A.out (fun _ => B.out 0 t.2.1) t.1 = 0
      rw [map_zero]
      exact congrFun (map_zero A.out) t.1
    refine ⟨fun l => C.out (u l), fun l => B.out (v l), fun l => A.out (w l), r, ?_⟩
    intro i j k
    simp only [← show O = tripleMap A.out B.out C.out from rfl, map_add, map_sum,
      map_smul, eX, eY, eZ, zero_add, xy, xz, yz, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    simp only [mul_comm]
  · intro i u
    exact ⟨_, H.xy i (C.ext u), by simpa only [C.right] using xy i (C.ext u)⟩
  · intro i v
    exact ⟨_, H.xz i (B.ext v), by simpa only [B.right] using xz i (B.ext v)⟩
  · intro i w
    exact ⟨_, H.yz i (A.ext w), by simpa only [A.right] using yz i (A.ext w)⟩

#check Presentation.projected
#print axioms Presentation.projected
end SliceCore.Block.TensorBasis

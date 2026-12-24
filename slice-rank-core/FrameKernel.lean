module

public import PairKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {k t : ℕ}

/-- Kernel coordinates remain valid after applying any linear functional. -/
private theorem kernel_coordinates {E V : Type} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [AddCommGroup V] [Module F V] (L : E →ₗ[F] V)
    (surj : Function.Surjective L) (size : finrank F E - finrank F V = t) :
    ∃ b : Fin t → E, ∀ m, L m = 0 → ∃ w : Fin t → F,
      ∀ p : Dual F E, p m = ∑ i, p (b i) * w i := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top] at dim
  let b := finBasisOfFinrankEq F (LinearMap.ker L) (show finrank F (LinearMap.ker L) = t by omega)
  refine ⟨fun i => (b i).val, fun m hm => ?_⟩
  let z : LinearMap.ker L := ⟨m, hm⟩
  refine ⟨fun i => b.repr z i, fun p => ?_⟩
  have h := congrArg (p.comp (LinearMap.ker L).subtype) (b.sum_repr z).symm
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, LinearMap.comp_apply,
    Submodule.subtype_apply, z] using h

/-- Split off a fixed basis of the kernel, retaining a linear lift of the quotient. -/
private theorem strip_generators (L : (X → F) →ₗ[F] (Fin k → F))
    (surj : Function.Surjective L) (size : Fintype.card X = t + k) :
    ∃ (f : Fin t → X → F) (s : (Fin k → F) →ₗ[F] (X → F)),
      ∀ a, ∃ w : Fin t → F, ∀ x, a x = (∑ i, f i x * w i) + s (L a) x := by
  obtain ⟨f, hf⟩ := kernel_coordinates (t := t) L surj (by simp [size])
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  refine ⟨f, s, fun a => ?_⟩
  obtain ⟨w, hw⟩ := hf (a - s (L a)) (by
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self])
  exact ⟨w, fun x => sub_eq_iff_eq_add.mp (hw (LinearMap.proj x))⟩

/-- The two strip families leave a k-by-k quotient. In pivot coordinates the
frame pairing is its trace, so only k² − 1 lifted matrices are needed. -/
theorem Frame.kernel_generators (P : Frame X Y F k) (hk : 0 < k)
    (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k) :
    ∃ (f : Fin t → X → F) (g : Fin t → Y → F) (G : Fin (k*k-1) → X → Y → F),
      ∀ (T : X → Y → F), (∑ x, ∑ y, P.matrix x y * T x y) = 0 →
        ∃ (u : Fin t → Y → F) (v : Fin t → X → F) (w : Fin (k*k-1) → F), ∀ x y,
          T x y = (∑ i, f i x * u i y) + (∑ i, g i y * v i x) + ∑ i, G i x y * w i := by
  let A : (X → F) →ₗ[F] (Fin k → F) := LinearMap.pi fun i => LinearMap.proj (P.row i)
  have ha : Function.Surjective A := by
    intro a
    refine ⟨fun x => ∑ i, if P.row i = x then a i else 0, ?_⟩
    funext j
    simp [A, P.row.injective.eq_iff]
  let B := (P.matrix.submatrix P.row id).mulVecLin
  have hb : Function.Surjective B := by
    intro a
    refine ⟨fun y => ∑ j, if P.col j = y then a j else 0, ?_⟩
    funext i
    change (∑ y, P.matrix (P.row i) y * ∑ j, if P.col j = y then a j else 0) = a i
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have minor (j : Fin k) : P.matrix (P.row i) (P.col j) = if i = j then 1 else 0 := by
      simpa only [Matrix.submatrix_apply, Matrix.one_apply] using congrArg (· i j) P.minor
    simp [mul_ite, minor, ite_mul]
  obtain ⟨f, sx, hf⟩ := strip_generators A ha hx
  obtain ⟨g, sy, hg⟩ := strip_generators B hb hy
  let tr : Dual F (Fin k → Fin k → F) :=
    { toFun := fun M => ∑ i, M i i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have ht : Function.Surjective tr := by
    intro c
    refine ⟨fun i _ => if i = ⟨0, hk⟩ then c else 0, ?_⟩
    change (∑ i : Fin k, if i = ⟨0, hk⟩ then c else 0) = c
    simp
  obtain ⟨H, hH⟩ := kernel_coordinates (t := k*k-1) tr ht (by
    rw [finrank_pi_fintype]; simp)
  let lift (x : X) (y : Y) : Dual F (Fin k → Fin k → F) :=
    (LinearMap.proj x) ∘ₗ sx ∘ₗ ((LinearMap.proj y) ∘ₗ sy).compLeft (Fin k)
  refine ⟨f, g, fun i x y => lift x y (H i), fun T hT => ?_⟩
  let M (i : Fin k) := B (T (P.row i))
  have zero : tr M = 0 := by
    change (∑ i, ∑ y, P.matrix (P.row i) y * T (P.row i) y) = 0
    exact (Fintype.sum_of_injective P.row P.row.injective _
      (fun x => ∑ y, P.matrix x y * T x y) (fun x h => by simp [P.off x h])
      (fun _ => rfl)).trans hT
  obtain ⟨w, hw⟩ := hH M zero
  choose v hv using fun x => hg (T x)
  choose u hu using fun y => hf (fun x => sy (B (T x)) y)
  refine ⟨fun i y => u y i, fun i x => v x i, w, fun x y => ?_⟩
  rw [hv x y, hu y x, ← hw (lift x y), add_left_comm, ← add_assoc]
  rfl

#check Frame.kernel_generators
#print axioms Frame.kernel_generators
end SliceCore.Block.FullPair

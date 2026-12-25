module

public import FourRows

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {X Y Z F : Type} [Field F] {t k : ℕ}

/-- A basis of the image of the matrix gives paired coordinates on the two
quotients. Neither side needs a coordinate kernel or an identity minor. -/
theorem paired_quotients [Fintype X] [Fintype Y] (M : Matrix X Y F) (hr : M.rank = k) :
    ∃ (A : Matrix (Fin k) X F) (B : (Y → F) →ₗ[F] (Fin k → F)),
      Function.Surjective A.mulVecLin ∧ Function.Surjective B ∧
      ∀ x (v : Y → F), (∑ y, M x y * v y) = ∑ i, A i x * B v i := by
  let R := LinearMap.range M.mulVecLin
  let b := finBasisOfFinrankEq F R (show finrank F R = k from hr)
  let A : Matrix (Fin k) X F := Matrix.of fun i => (b i).val
  let B := b.equivFun.toLinearMap.comp M.mulVecLin.rangeRestrict
  refine ⟨A, B, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_),
    b.equivFun.surjective.comp M.mulVecLin.surjective_rangeRestrict, fun x v => ?_⟩
  · change A.rank = _
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have li : LinearIndependent F A.transpose.col :=
      b.linearIndependent.map' R.subtype R.ker_subtype
    rw [finrank_span_eq_card li, finrank_pi]
  · have h := congrArg (fun u : R => u.val x) (b.sum_equivFun (M.mulVecLin.rangeRestrict v))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Use the prescribed index set itself for a basis of a kernel. -/
private def kernelBasis {E V : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup V] [Module F V] (L : E →ₗ[F] V) (h : Function.Surjective L)
    (I : Type) [Fintype I] (size : finrank F E = Fintype.card I + finrank F V) :
    Basis I F (LinearMap.ker L) := by
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top] at dim
  exact (finBasisOfFinrankEq F (LinearMap.ker L)
    (show finrank F (LinearMap.ker L) = Fintype.card I by omega)).reindex
      (Fintype.equivFin I).symm

private theorem split_axis [Fintype X] (L : (X → F) →ₗ[F] (Fin k → F))
    (h : Function.Surjective L) (size : Fintype.card X = t+k) :
    ∃ (b : Basis (Fin t) F (LinearMap.ker L)) (s : (Fin k → F) →ₗ[F] (X → F)),
      ∀ a, ∃ u : Fin t → F, ∀ x, a x = (∑ i, (b i).val x * u i) + s (L a) x := by
  let b := kernelBasis L h (Fin t) (by simp [size])
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  refine ⟨b, s, fun a => ?_⟩
  let d : LinearMap.ker L := ⟨a - s (L a), by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩
  refine ⟨fun i => b.repr d i, fun x => sub_eq_iff_eq_add.mp ?_⟩
  have eq := congrArg (fun u : LinearMap.ker L => u.val x) (b.sum_repr d).symm
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at eq
  exact eq.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [Fintype X] [Fintype Y]

/-- Contracting the matrix in paired coordinates is taking the trace. Split
both axes and lift a basis of the trace-zero matrices through the sections. -/
theorem rank_kernel_generators (M : Matrix X Y F) (hr : M.rank = k) (hk : 0 < k)
    (hx : Fintype.card X = t+k) (hy : Fintype.card Y = t+k) :
    ∃ (f : Fin t → X → F) (g : Fin t → Y → F) (G : Fin (k*k-1) → X → Y → F),
      ∀ (T : X → Y → F), (∑ x, ∑ y, M x y * T x y) = 0 →
        ∃ (u : Fin t → Y → F) (v : Fin t → X → F) (w : Fin (k*k-1) → F), ∀ x y,
          T x y = (∑ i, f i x * u i y) + (∑ i, g i y * v i x) + ∑ i, G i x y * w i := by
  obtain ⟨A,B,ha,hb,paired⟩ := paired_quotients M hr
  obtain ⟨f,sx,hf⟩ := split_axis A.mulVecLin ha hx
  obtain ⟨g,sy,hg⟩ := split_axis B hb hy
  let tr : Dual F (Fin k → Fin k → F) :=
    { toFun := fun m => ∑ i, m i i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have ht : Function.Surjective tr := by
    intro c
    refine ⟨fun i _ => if i = ⟨0,hk⟩ then c else 0, ?_⟩
    change (∑ i : Fin k, if i = ⟨0,hk⟩ then c else 0) = c
    simp
  let b := kernelBasis tr ht (Fin (k*k-1)) (by
    rw [finrank_pi_fintype]; simp [Nat.sub_add_cancel (Nat.mul_pos hk hk)])
  let lift (x : X) (y : Y) : Dual F (Fin k → Fin k → F) :=
    (LinearMap.proj x) ∘ₗ sx ∘ₗ ((LinearMap.proj y) ∘ₗ sy).compLeft (Fin k)
  refine ⟨fun i => (f i).val, fun i => (g i).val, fun i x y => lift x y (b i).val,
    fun T hT => ?_⟩
  let m (i : Fin k) := ∑ x, A i x • B (T x)
  have hz : tr m = 0 := by
    simp_rw [paired] at hT
    rw [Finset.sum_comm] at hT
    change (∑ i, m i i) = 0
    simpa only [m, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hT
  let d : LinearMap.ker tr := ⟨m, hz⟩
  choose v hv using fun x => hg (T x)
  choose u hu using fun y => hf (fun x => sy (B (T x)) y)
  refine ⟨fun i y => u y i, fun i x => v x i, fun i => b.repr d i, fun x y => ?_⟩
  have comm : A.mulVecLin (fun x => sy (B (T x)) y) = fun i => sy (m i) y := by
    funext i
    simp only [m, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have eq : lift x y m = ∑ i, lift x y (b i).val * b.repr d i := by
    have e := congrArg ((lift x y).comp (LinearMap.ker tr).subtype) (b.sum_repr d).symm
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, LinearMap.comp_apply,
      Submodule.subtype_apply] using e
  rw [hv x y, hu y x, comm, ← eq, add_left_comm, ← add_assoc]
  rfl

/-- The nonsingular quotient pairs let one mixed slot realize a whole
batch of k vectors, using the same slot for every choice of coefficients. -/
theorem rank_pack (M : Matrix X Y F) (hr : M.rank = k) (g : Fin k → Z → F) :
    ∃ G : X → Z → F, ∀ c : Fin k → F, ∃ l : Y → F, ∀ z,
      (∑ x, ∑ y, M x y * (G x z * l y)) = ∑ i, g i z * c i := by
  obtain ⟨A,B,ha,hb,paired⟩ := paired_quotients M hr
  choose u hu using fun z => ha (fun i => g i z)
  refine ⟨fun x z => u z x, fun c => ?_⟩
  obtain ⟨l,hl⟩ := hb c
  refine ⟨l, fun z => ?_⟩
  calc
    _ = ∑ x, ∑ i, A i x * (u z x * c i) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [Pi.smul_apply, smul_eq_mul, map_smul, hl] using paired x (u z x • l)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← mul_assoc, ← Finset.sum_mul]
      exact congrArg (· * c i) (congrFun (hu z) i)

/-- Divide a basis of the third kernel into t batches of k. -/
theorem rank_tail_batches [Fintype Z] (M : Matrix X Y F) (hr : M.rank = k)
    (α : Dual F (Z → F)) (ha : α ≠ 0) (hz : Fintype.card Z = t*k+1) :
    ∃ G : Fin t → X → Z → F, ∀ d : Z → F, α d = 0 → ∃ l : Fin t → Y → F,
      ∀ z, (∑ x, ∑ y, M x y * ∑ i, G i x z * l i y) = d z := by
  let b := kernelBasis α (LinearMap.surjective_of_ne_zero ha) (Fin t × Fin k) (by simp [hz])
  choose G hg using fun i : Fin t => rank_pack M hr (fun j => (b (i,j)).val)
  refine ⟨G, fun d hd => ?_⟩
  let D : LinearMap.ker α := ⟨d,hd⟩
  choose l hl using fun i => hg i (fun j => b.repr D (i,j))
  refine ⟨l, fun z => ?_⟩
  calc
    _ = ∑ i, ∑ x, ∑ y, M x y * (G i x z * l i y) := by
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = d z := by
      simp only [hl]
      have eq := congrArg (fun u : LinearMap.ker α => u.val z) (b.sum_repr D)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm, Fintype.sum_prod_type] using eq

#check paired_quotients
#print axioms paired_quotients
#check rank_kernel_generators
#print axioms rank_kernel_generators
#check rank_pack
#print axioms rank_pack
#check rank_tail_batches
#print axioms rank_tail_batches
end SliceCore.Block.FullPair

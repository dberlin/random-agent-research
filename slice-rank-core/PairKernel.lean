module

public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {k t : ℕ}

/-- Choose independent coordinate forms on a quotient killing a prescribed list. -/
private theorem quotient_rows (f : Fin t → X → F) (size : t + k ≤ Fintype.card X) :
    ∃ a : Fin k → X → F, LinearIndependent F a ∧ ∀ i j, ∑ x, a i x * f j x = 0 := by
  let L : (X → F) →ₗ[F] (Fin t → F) :=
    { toFun := fun a j => ∑ x, a x * f j x
      map_add' := by intros; funext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum, mul_assoc] }
  have dim := L.finrank_range_add_finrank_ker
  have small := (LinearMap.range L).finrank_le
  simp only [finrank_pi, Fintype.card_fin] at dim small
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank
    (show k ≤ finrank F (LinearMap.ker L) by omega)
  refine ⟨fun i => (b i).val, ?_, fun i j => congrFun (show L (b i) = 0 from (b i).property) j⟩
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c h
  apply hb
  apply Subtype.ext
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using h

omit [Fintype X] [Fintype Y] in
/-- A nonzero coefficient matrix cannot disappear between two independent families. -/
private theorem sandwich_ne (a : Fin k → X → F) (b : Fin k → Y → F)
    (ha : LinearIndependent F a) (hb : LinearIndependent F b)
    (C : Fin k → Fin k → F) (nz : C ≠ 0) :
    (fun x y => ∑ i, a i x * (∑ j, C i j * b j y)) ≠ 0 := by
  rw [Fintype.linearIndependent_iff] at ha hb
  intro z
  apply nz
  funext i j
  apply hb (C i) _ j
  funext y
  change (∑ j, C i j • b j) y = 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply ha (fun i => ∑ j, C i j * b j y) _ i
  funext x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using
    congrFun (congrFun z x) y

/-- Any two singleton lists and fewer than k² pair generators leave a nonzero
matrix test. Its explicit k-term presentation limits every subsequent batch. -/
theorem pair_kernel {p : ℕ} (f : Fin t → X → F) (g : Fin t → Y → F)
    (G : Fin p → X → Y → F) (hx : t + k ≤ Fintype.card X)
    (hy : t + k ≤ Fintype.card Y) (hp : p < k*k) :
    ∃ (a : Fin k → X → F) (b : Fin k → Y → F),
      (fun x y => ∑ i, a i x * b i y) ≠ 0 ∧
      (∀ i j, ∑ x, a i x * f j x = 0) ∧ (∀ i j, ∑ y, b i y * g j y = 0) ∧
      ∀ l, ∑ x, ∑ y, (∑ i, a i x * b i y) * G l x y = 0 := by
  obtain ⟨a, ha, fa⟩ := quotient_rows f hx
  obtain ⟨b, hb, gb⟩ := quotient_rows g hy
  let L : (Fin k → Fin k → F) →ₗ[F] (Fin p → F) :=
    { toFun := fun C l => ∑ x, ∑ y, (∑ i, a i x * (∑ j, C i j * b j y)) * G l x y
      map_add' := by
        intros; funext; simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intros; funext
        simp only [Pi.smul_apply, RingHom.id_apply, smul_mul_assoc, ← Finset.smul_sum,
          mul_smul_comm] }
  have dim : finrank F (Fin p → F) < finrank F (Fin k → Fin k → F) := by
    rw [finrank_pi, finrank_pi_fintype]
    simpa using hp
  obtain ⟨C, hc, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) dim)
  refine ⟨a, fun i y => ∑ j, C i j * b j y, sandwich_ne a b ha hb C nz, fa, ?_,
    fun l => congrFun (show L C = 0 from hc) l⟩
  intro i j
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, gb, mul_zero, Finset.sum_const_zero]

variable {Z W : Type}

/-- A mixed generator on X and the named tail block contracts to at most k
ordinary tail generators. W can include the output row as well as free axes. -/
theorem unpack (a : Fin k → X → F) (b : Fin k → Y → F)
    (G : X → Z → F) (u : Y → W → F) (z : Z) (w : W) :
    (∑ x, ∑ y, (∑ i, a i x * b i y) * (G x z * u y w)) =
      ∑ i, (∑ x, a i x * G x z) * (∑ y, b i y * u y w) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext x
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun i _ => ?_
  exact mul_mul_mul_comm (a i x) (b i y) (G x z) (u y w)

/-- Conversely any k terms with a common support fit in one mixed generator
for a pivot frame. The same packed generator works for every output row. -/
theorem Frame.pack (P : Frame X Y F k) (g : Fin k → Z → F) (v : Fin k → W → F) :
    ∃ (G : X → Z → F) (u : Y → W → F), ∀ z w,
      (∑ x, ∑ y, P.matrix x y * (G x z * u y w)) = ∑ i, g i z * v i w := by
  let G (x : X) (z : Z) := ∑ i, if P.row i = x then g i z else 0
  let u (y : Y) (w : W) := ∑ j, if P.col j = y then v j w else 0
  refine ⟨G, u, fun z w => ?_⟩
  have inner (x : X) :
      (∑ y, P.matrix x y * (G x z * u y w)) =
        ∑ j, P.matrix x (P.col j) * (G x z * v j w) := by
    simp only [u, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite]
  simp only [inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [G, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have minor (i : Fin k) : P.matrix (P.row i) (P.col j) = if i = j then 1 else 0 := by
    simpa only [Matrix.submatrix_apply, Matrix.one_apply] using congrArg (· i j) P.minor
  simp [ite_mul, mul_ite, minor]

#check unpack
#print axioms unpack
#check Frame.pack
#print axioms Frame.pack
#check pair_kernel
#print axioms pair_kernel
end SliceCore.Block.FullPair

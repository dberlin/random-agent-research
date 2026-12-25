module

public import MultiAxisTestsFaces
public import MatrixTest

@[expose] public section
noncomputable section
namespace SliceCore.Block.MultiAxis
open Classical Module Finset

variable {F A N Z : Type} [Field F] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
  [Fintype N] {m d : ℕ}

/-- Arbitrary prescribed covectors occur as slices along any one axis. -/
private theorem realize (a : A) (b : Fin m → Dual F (Face a m → F)) :
    ∃ C : Cube A m → F, ∀ i u, (∑ y, C (insertAt a i y) * u y) = b i u := by
  let e := Equiv.piSplitAt a (fun _ => Fin m)
  refine ⟨fun p => b (e p).1 (fun y => if (e p).2 = y then 1 else 0), fun i u => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ (b i) u]
  apply sum_congr rfl
  intro y _
  dsimp only
  rw [show e (insertAt a i y) = (i,y) from e.apply_symm_apply _]
  exact mul_comm _ _

/-- Maximize all the individual detection ranks with one core. -/
theorem common_core [Infinite F] [Fintype Z]
    (U : ∀ a : A, Z → Submodule F (Face a m → F)) (small : ∀ a z, finrank F (U a z) ≤ m) :
    ∃ C : Cube A m → F, ∀ a z, ∀ u ∈ U a z,
      (∀ i, (∑ y, C (insertAt a i y) * u y) = 0) → u = 0 := by
  let D (j : A × Z) := Fin (finrank F (U j.1 j.2))
  let b (j : A × Z) : Basis (D j) F (U j.1 j.2) := Module.finBasis F _
  let M (j : A × Z) : Matrix (Fin m) (D j) (MvPolynomial (Cube A m) F) :=
    Matrix.of fun i k => ∑ y, MvPolynomial.X (insertAt j.1 i y) * MvPolynomial.C ((b j k).val y)
  have : Infinite (⊤ : Subfield F) :=
    Set.infinite_coe_iff.mpr (show ((⊤ : Subfield F) : Set F).Infinite from Set.infinite_univ)
  obtain ⟨x,hx⟩ := generic_grid (⊤ : Subfield F) M
  let c : Cube A m → F := fun p => x p
  refine ⟨c, fun a z u hu zero => ?_⟩
  let j := (a,z)
  let L := fun v => ((M j).map (MvPolynomial.eval v)).mulVecLin
  let E := (b j).equivFun.symm
  have applyL (v : Cube A m → F) (w : D j → F) (i : Fin m) :
      L v w i = ∑ y, v (insertAt a i y) * (E w).val y := by
    change (∑ k, MvPolynomial.eval v (M j i k) * w k) = _
    simp only [M, j, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sum_mul, E, Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  obtain ⟨f,hf⟩ := common_columns (U a) m (small a)
  obtain ⟨v,hv⟩ := realize a f
  have inj : LinearMap.ker (L v) = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    apply E.injective
    rw [map_zero]
    apply Subtype.ext
    apply hf z _ (E w).property
    intro i
    rw [← hv, ← applyL]
    exact congrFun (LinearMap.mem_ker.mp hw) i
  have le : finrank F (LinearMap.range (L v)) ≤ finrank F (LinearMap.range (L c)) := hx j v
  have full : LinearMap.ker (L c) = ⊥ := by
    have h := (L v).finrank_range_add_finrank_ker
    rw [inj, finrank_bot] at h
    have := (L c).finrank_range_add_finrank_ker
    exact Submodule.finrank_eq_zero.mp (by omega)
  let t : U a z := ⟨u,hu⟩
  have van : E.symm t ∈ LinearMap.ker (L c) := by
    apply LinearMap.mem_ker.mpr
    funext i
    rw [applyL, E.apply_symm_apply]
    exact zero i
  rw [full, Submodule.mem_bot] at van
  exact congrArg Subtype.val (E.symm.injective (van.trans (map_zero E.symm).symm))

abbrev Move (A Z : Type) (m : ℕ) := Cube A m ⊕ (A × Fin m × Z)

def tangent (B : N → Point X → F) (x : Param X (Letter m Z) → F) (c : Cube A m → F) :
    Move A Z m → Dual F (N → F)
  | .inl p => rows B x (low p)
  | .inr (a,i,z) => ∑ y, c (insertAt a i y) • rows B x (face a z none y)

/-- Duality in coordinates: a detecting matrix has surjective transpose. -/
theorem transpose_onto {I : Type} [Fintype I] (T : I → Dual F (N → F))
    (detect : ∀ v, (∀ i, T i v = 0) → v = 0) (w : N → F) :
    ∃ r : I → F, ∀ n, (∑ i, r i * T i (Pi.single n 1)) = w n := by
  let M := Matrix.of fun i n => T i (Pi.single n 1)
  have inj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    apply detect v
    intro i
    have e : (∑ n, T i (Pi.single n 1) * v n) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    have term (n : N) : T i (Pi.single n (v n)) = T i (Pi.single n 1) * v n := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      congr 1
      funext k
      simp [Pi.single_apply]
    simp_rw [term]
    exact e
  have full : LinearMap.range M.transpose.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.transpose.rank = _
    rw [Matrix.rank_transpose]
    exact LinearMap.finrank_range_of_inj inj
  obtain ⟨r,hr⟩ := LinearMap.range_eq_top.mp full w
  refine ⟨r, fun n => ?_⟩
  rw [← congrFun hr n]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The tangent map of the Tucker family surjects after restriction. -/
theorem tangent_onto [Infinite F] (B : N → Point X → F) (ind : LinearIndependent F B)
    (sparse : Sparse B d) (dm : d ≤ m) (pos : 0 < m) :
    ∃ (x : Param X (Letter m (Point X)) → F) (c : Cube A m → F),
      ∀ w : N → F, ∃ r : Move A (Point X) m → F,
        ∀ n, (∑ i, r i * tangent B x c i (Pi.single n 1)) = w n := by
  obtain ⟨x,hx⟩ := exists_best_rows (L := Letter m (Point X)) B
  obtain ⟨c,hc⟩ := common_core (conditional B x) (conditional_le hx sparse dm pos)
  refine ⟨x,c, fun w => transpose_onto (tangent B x c) ?_ w⟩
  intro v hv
  have cube (y) : rows B x (low y) v = 0 := hv (.inl y)
  apply best_separates hx ind v
  apply all_blocks hx sparse dm pos v cube
  intro a z y
  let R := blocks (rows B x) (face a z)
  have mem : R none v ∈ conditional B x a z := by
    refine ⟨v, mem_silent.mpr ?_, rfl⟩
    rintro (_ | i) hi
    · exact False.elim (hi rfl)
    funext t
    change rows B x (face a z (some i) t) v = 0
    rw [face_low, cube]
  apply congrFun (hc a z (R none v) mem ?_) y
  intro i
  change (∑ t, c (insertAt a i t) * rows B x (face a z none t) v) = 0
  simpa only [tangent, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hv (.inr (a,i,z))

#check common_core
#print axioms common_core
#check tangent_onto
#print axioms tangent_onto
end SliceCore.Block.MultiAxis

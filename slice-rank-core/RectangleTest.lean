module

public import MatrixTest

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y]

/-- Rectangular matrix detection with prescribed row and column budgets.
Zero row functionals pad unused slots, even when the row axis is empty. -/
theorem rectangle_test [Infinite F] (S : Submodule F (X → Y → F)) (a b : ℕ)
    (bound : finrank F S < (a + 1) * (b + 1)) :
    ∃ (row : Fin a → Dual F (X → F)) (col : Fin b → Dual F (Y → F)),
      ∀ M ∈ S, (∀ i y, row i (fun x => M x y) = 0) → (∀ j x, col j (M x) = 0) → M = 0 := by
  let R (x : X) : S →ₗ[F] (Y → F) := (LinearMap.proj x).comp S.subtype
  by_cases big : ∃ x, b + 1 ≤ finrank F (LinearMap.range (R x))
  · obtain ⟨x, hx⟩ := big
    have dim := (R x).finrank_range_add_finrank_ker
    cases a with
    | zero => rw [zero_add, one_mul] at bound; omega
    | succ a =>
      let K := (LinearMap.ker (R x)).map S.subtype
      have small : finrank F K < (a + 1) * (b + 1) := by
        rw [Submodule.finrank_map_subtype_eq]
        rw [Nat.succ_mul] at bound
        omega
      obtain ⟨row, col, detect⟩ := rectangle_test K a b small
      refine ⟨Fin.cons (LinearMap.proj x) row, col, fun M hM hr hc => detect M ?_ ?_ hc⟩
      · refine ⟨⟨M, hM⟩, ?_, rfl⟩
        change M x = 0
        funext y
        simpa only [Fin.cons_zero, LinearMap.proj_apply, Pi.zero_apply] using hr 0 y
      · intro i y
        simpa only [Fin.cons_succ] using hr i.succ y
  · obtain ⟨col, hc⟩ := common_columns (fun x => LinearMap.range (R x)) b
      (fun x => Nat.le_of_lt_succ (not_le.mp (fun h => big ⟨x, h⟩)))
    refine ⟨0, col, fun M hM _ h => funext fun x => ?_⟩
    exact hc x (M x) ⟨⟨M, hM⟩, rfl⟩ (fun i => h i x)
termination_by a

private def weights (l : Dual F (X → F)) (x : X) : F := l fun z => if x = z then 1 else 0

private theorem expand_weights (l : Dual F (X → F)) (v : X → F) :
    l v = ∑ x, weights l x * v x := by
  rw [LinearMap.pi_apply_eq_sum_univ l v]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private def family (l : Dual F (X → Y → F)) (x : X) : Y → F :=
  weights (l.comp (LinearMap.single F (fun _ : X => Y → F) x))

private theorem expand_family (l : Dual F (X → Y → F)) (v : X → Y → F) :
    l v = ∑ x, ∑ y, family l x y * v x y := by
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  exact Finset.sum_congr rfl fun x _ => expand_weights
    (l.comp (LinearMap.single F (fun _ : X => Y → F) x)) (v x)

/-- The row and column weights work simultaneously for all functionals on `S`.
Only the factors on the opposite axes depend on the functional. -/
theorem rectangle_dual [Infinite F] (S : Submodule F (X → Y → F)) (a b : ℕ)
    (bound : finrank F S < (a + 1) * (b + 1)) :
    ∃ (row : Fin a → X → F) (col : Fin b → Y → F), ∀ f : Dual F S,
      ∃ (u : Fin a → Y → F) (v : Fin b → X → F), ∀ M : S,
        f M = (∑ i, ∑ x, ∑ y, row i x * u i y * M.val x y) +
          ∑ j, ∑ x, ∑ y, v j x * col j y * M.val x y := by
  obtain ⟨row, col, detect⟩ := rectangle_test S a b bound
  let R : S →ₗ[F] (Fin a → Y → F) := LinearMap.pi fun i => LinearMap.pi fun y =>
    (row i).comp (LinearMap.pi fun x => (LinearMap.proj y).comp ((LinearMap.proj x).comp S.subtype))
  let C : S →ₗ[F] (Fin b → X → F) := LinearMap.pi fun j => LinearMap.pi fun x =>
    (col j).comp ((LinearMap.proj x).comp S.subtype)
  have inj : LinearMap.ker (R.prod C) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => Subtype.ext ?_
    change (R M, C M) = (0, 0) at hM
    exact detect M M.property (fun i y => congrFun (congrFun (congrArg Prod.fst hM) i) y)
      (fun j x => congrFun (congrFun (congrArg Prod.snd hM) j) x)
  obtain ⟨g, hg⟩ := (R.prod C).exists_leftInverse_of_injective inj
  refine ⟨fun i => weights (row i), fun j => weights (col j), fun f => ?_⟩
  let L := f.comp g
  let l := L.comp (LinearMap.inl F _ _)
  let p := L.comp (LinearMap.inr F _ _)
  refine ⟨family l, family p, fun M => ?_⟩
  have split : f M = l (R M) + p (C M) := by
    change f M = L (R M, 0) + L (0, C M)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have eq : g (R M, C M) = M := DFunLike.congr_fun hg M
    exact congrArg f eq.symm
  rw [split, expand_family l, expand_family p]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have eq : R M i y = ∑ x, weights (row i) x * M.val x y :=
      expand_weights (row i) (fun x => M.val x y)
    rw [eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_comm (family l i y)]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    have eq : C M j x = ∑ y, weights (col j) y * M.val x y := expand_weights (col j) (M.val x)
    rw [eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

#check rectangle_test
#print axioms rectangle_test
#check rectangle_dual
#print axioms rectangle_dual

end SliceCore.Block

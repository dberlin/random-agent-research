module

public import FullPair
public import MatrixTest
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {X Y Z F : Type} [Fintype X] [Fintype Y] [Fintype Z] [Field F]

/-- The uniform contraction budget in Theorem 13, without an estimated rank
as an additional hypothesis. -/
theorem sqrt_test [Infinite F] (q : ℕ) (S : Submodule F (X → Y → F))
    (dim : finrank F S ≤ q) (f : Dual F S) :
    ∃ (a : Fin (Nat.sqrt (2*q)) → X → F) (b : Fin (Nat.sqrt (2*q)) → Y → F),
      ∀ M : S, f M = ∑ i, ∑ x, ∑ y, a i x * b i y * M.val x y := by
  apply matrix_test S _ _ f
  have h := Nat.lt_succ_sqrt (2*q)
  set r := Nat.sqrt (2*q)
  have : 2*(finrank F S + 1) ≤ (r+1)*(r+2) := by nlinarith
  omega

namespace FullPair

/-- The actual output rows are a basis. Each has a rank-k probe that vanishes
on all the other rows, with a single coordinate on the third axis. -/
theorem isolated_rows {k : ℕ} (hk : 0 < k) (hx : k ≤ Fintype.card X)
    (hy : k + 1 ≤ Fintype.card Y) :
    ∃ (R : Basis (X × Y × Z) F (X × Y × Z → F))
      (P : X × Y × Z → Frame X Y F k) (z : X × Y × Z → Z),
      ∀ i j, (∑ x, ∑ y, (P i).matrix x y * R j (x, y, z i)) = if i = j then 1 else 0 := by
  obtain ⟨b, P, z, hb⟩ := exists_pair_basis (F := F) (Z := Z) hk hx hy
  let e := LinearEquiv.ofBijective (Dual.eval F (X × Y × Z → F))
    ⟨Basis.eval_injective (Pi.basisFun F (X × Y × Z)),
      LinearMap.range_eq_top.mp (Basis.eval_range (Pi.basisFun F (X × Y × Z)))⟩
  refine ⟨b.dualBasis.map e.symm, P, z, fun i j => ?_⟩
  rw [Basis.map_apply]
  change product (P i).matrix (LinearMap.proj (z i)) (e.symm (b.dualBasis j)) = _
  rw [← (hb i).2.2]
  change e (e.symm (b.dualBasis j)) (b i) = _
  rw [e.apply_symm_apply, Basis.dualBasis_apply_self]

#check isolated_rows
#print axioms isolated_rows
end FullPair
#check sqrt_test
#print axioms sqrt_test
end SliceCore.Block

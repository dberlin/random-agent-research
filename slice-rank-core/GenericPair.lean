module

public import RectangleTest
public import TangentTest
public import MixedProducts
public import PairedExtension
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module Finset

variable {X Y I J F : Type} [Field F] [Fintype X] [Fintype Y]

/-- Restriction of a sum of `m` separable tests. -/
def rankForm (S : Submodule F (X → Y → F)) {m : ℕ}
    (u : Fin m → X → F) (v : Fin m → Y → F) : Dual F S where
  toFun M := ∑ i, ∑ x, ∑ y, u i x * v i y * M.val x y
  map_add' M N := by simp [mul_add, sum_add_distrib]
  map_smul' t M := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Every nonvanishing polynomial test on `S*` can be met at rank at most
`m`. Unlike `matrix_test`, the new form need not equal the prescribed one. -/
theorem generic_pair [Infinite F] (S : Submodule F (X → Y → F)) (m : ℕ)
    (bound : finrank F S < (m+1)*(m+1)) (P : Dual F S → F) (poly : PlaneTest P)
    (f : Dual F S) (good : P f ≠ 0) :
    ∃ (u : Fin m → X → F) (v : Fin m → Y → F), P (rankForm S u v) ≠ 0 := by
  obtain ⟨A,B,onto⟩ := rectangle_dual S m m bound
  by_contra! bad
  apply good
  refine tangent_test poly (rankForm S A B) (fun g => ?_) f
  obtain ⟨u,v,h⟩ := onto g
  refine ⟨rankForm S v u, fun t => ?_⟩
  have curve : rankForm S A B + t • (g + t • rankForm S v u) =
      rankForm S (A + t • v) (B + t • u) := by
    ext M
    simp only [LinearMap.add_apply, LinearMap.smul_apply, h M, smul_eq_mul, rankForm,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, mul_add, mul_sum,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [curve, bad]

/-- Preserve the rank of any one evaluation matrix, without requiring its
entries to be preserved. Pick a nonsingular minor of the requested size. -/
theorem generic_pair_rank [Infinite F] [Fintype I] [Fintype J]
    (S : Submodule F (X → Y → F)) (M : I → J → S) (f : Dual F S) :
    ∃ (u : Fin (Nat.sqrt (finrank F S)) → X → F) (v : Fin (Nat.sqrt (finrank F S)) → Y → F),
      (Matrix.of fun i j => f (M i j)).rank ≤ (Matrix.of fun i j => rankForm S u v (M i j)).rank := by
  let A := Matrix.of fun i j => f (M i j)
  obtain ⟨K, c, hc, sc, lc⟩ := exists_linearIndependent' F A.col
  let _ := Fintype.ofInjective c hc
  let D := A.submatrix id c
  have width : A.rank = Fintype.card K := by
    rw [A.rank_eq_finrank_span_cols, ← sc, finrank_span_eq_card lc]
  have full : D.rank = Fintype.card K := by
    rw [D.rank_eq_finrank_span_cols]; exact finrank_span_eq_card lc
  obtain ⟨L, r, hr, sr, lr⟩ := exists_linearIndependent' F D.row
  let _ := Fintype.ofInjective r hr
  have height : D.rank = Fintype.card L := by
    rw [D.rank_eq_finrank_span_row, ← sr, finrank_span_eq_card lr]
  let e := Fintype.equivOfCardEq (full.symm.trans height)
  let N := fun i j => M (r (e i)) (c j)
  have good : (Matrix.of fun i j => f (N i j)).det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_row (lr.comp e e.injective)
  obtain ⟨u,v,h⟩ := generic_pair S _ (Nat.lt_succ_sqrt _) _ (plane_det N) f good
  refine ⟨u,v,width.le.trans ?_⟩
  let T := Matrix.of fun i j => rankForm S u v (M i j)
  have det : (T.submatrix (r ∘ e) c).det ≠ 0 := h
  exact (Matrix.rank_of_det_ne_zero det).symm.le.trans (Matrix.rank_submatrix_le _ _ _)

namespace Paired
variable [Fintype I] [Fintype J] {a b : ℕ}

/-- Rank of a scalar pairing of a mixed product. `S` need only contain the
entries, so it can in particular be their span. -/
theorem paired_rank [Infinite F] (A : I → Fin a → X → F) (B : J → Fin a → Y → F)
    (C : I → Fin b → Y → F) (D : J → Fin b → X → F)
    (S : Submodule F (X → Y → F)) (mem : ∀ i j, mixed A B C D i j ∈ S) (f : Dual F S) :
    (Matrix.of fun i j => f ⟨mixed A B C D i j, mem i j⟩).rank ≤
      (a+b)*Nat.sqrt (finrank F S) := by
  obtain ⟨u,v,le⟩ := generic_pair_rank S (fun i j => ⟨mixed A B C D i j, mem i j⟩) f
  exact le.trans (mixed_rank A B C D u v)

/-- Arbitrary fields and arbitrary weights. In the bound it is the dimension
of the span of the mixed entries that matters, not the ambient grid. -/
theorem weighted_rank (A : I → Fin a → X → F) (B : J → Fin a → Y → F)
    (C : I → Fin b → Y → F) (D : J → Fin b → X → F) (f : X → Y → F) :
    (Matrix.of fun i j => ∑ x, ∑ y, f x y * mixed A B C D i j x y).rank ≤
      (a+b)*Nat.sqrt (finrank F (Submodule.span F
        (Set.range fun p : I × J => mixed A B C D p.1 p.2))) := by
  apply paired_descent (mixed A B C D) f (fun n => (a+b)*Nat.sqrt n)
  intro E _ _ e
  let U := fun i k x => e (A i k x)
  let V := fun j k y => e (B j k y)
  let W := fun i k y => e (C i k y)
  let Z := fun j k x => e (D j k x)
  have changeEntry (i : I) (j : J) : (fun x y => e (mixed A B C D i j x y)) =
      mixed U V W Z i j := by
    funext x y
    simp only [mixed, map_add, map_sum, map_mul, U, V, W, Z]
  let S := Submodule.span E (Set.range fun p : I × J => mixed U V W Z p.1 p.2)
  have mem (i : I) (j : J) : mixed U V W Z i j ∈ S :=
    Submodule.subset_span ⟨(i,j),rfl⟩
  let L : Dual E S := {
    toFun T := ∑ x, ∑ y, e (f x y) * T.val x y
    map_add' T R := by simp [mul_add, sum_add_distrib]
    map_smul' t T := by
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_sum, mul_left_comm t] }
  have entry (i : I) (j : J) (x : X) (y : Y) :
      e (mixed A B C D i j x y) = mixed U V W Z i j x y :=
    congrFun (congrFun (changeEntry i j) x) y
  have family : (fun p : I × J => fun x y => e (mixed A B C D p.1 p.2 x y)) =
      (fun p : I × J => mixed U V W Z p.1 p.2) := funext fun p => changeEntry p.1 p.2
  rw [family]
  simp only [entry]
  exact paired_rank U V W Z S mem L

#check weighted_rank
#print axioms weighted_rank
#check generic_pair
#print axioms generic_pair
#check generic_pair_rank
#print axioms generic_pair_rank
#check paired_rank
#print axioms paired_rank
end Paired
end SliceCore.Block

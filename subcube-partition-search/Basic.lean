import Mathlib

/-!
# Search trees for subcube partitions: definitions

A *subcube* of the Boolean cube `{0,1}^n` is the set of points agreeing with a partial
assignment (`Term n`).  If the cube is partitioned into `m` subcubes, the search problem is:
given `x`, name a cell containing `x`.  This file contains only the definitions; the main
theorems are in `Headline.lean`.
-/

namespace SubcubeSearch

/-- A subcube of the n-cube: a partial assignment. -/
abbrev Term (n : ℕ) := Fin n → Option Bool

/-- The point `x` lies in the subcube `T`. -/
def Sat {n : ℕ} (x : Fin n → Bool) (T : Term n) : Prop :=
  ∀ i b, T i = some b → x i = b

/-- Decision trees that query one variable per node. `node i t0 t1` queries `x i`
and continues in `t0` if it is `false`, in `t1` if it is `true`. -/
inductive DTree (n : ℕ) (L : Type) : Type
  | leaf : L → DTree n L
  | node : Fin n → DTree n L → DTree n L → DTree n L

namespace DTree

/-- The label of the leaf reached on input `x`. -/
def eval {n : ℕ} {L : Type} : DTree n L → (Fin n → Bool) → L
  | leaf l, _ => l
  | node i t0 t1, x => if x i then t1.eval x else t0.eval x

/-- The number of leaves. -/
def leaves {n : ℕ} {L : Type} : DTree n L → ℕ
  | leaf _ => 1
  | node _ t0 t1 => t0.leaves + t1.leaves

/-- The depth: the largest number of queries on a root-to-leaf path. -/
def depth {n : ℕ} {L : Type} : DTree n L → ℕ
  | leaf _ => 0
  | node _ t0 t1 => max t0.depth t1.depth + 1

end DTree

/-- The product bound. -/
noncomputable def F (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 2 m, (j : ℝ) ^ (1 / ((j : ℝ) - 1))

/-- `cells` is a partition of the cube into subcubes. -/
def IsPartition {n m : ℕ} (cells : Fin m → Term n) : Prop :=
  ∀ x : Fin n → Bool, ∃! j, Sat x (cells j)

end SubcubeSearch

module

public import JointChart
public import PivotDescent
public import Mathlib.Order.PiLex

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m n : ℕ} {K : Type} [Field K]

abbrev Positions (m n : ℕ) := Fin m → Fin n
abbrev Parameters (m n : ℕ) := Fin m × Fin n × Fin n

def axisChange (x : Parameters m n → K) : Table (Fin m) (Fin n) K →ₗ[K] Table (Fin m) (Fin n) K where
  toFun u i := ∑ j : Positions m n, (∏ a, x (a,i a,j a)) * u j
  map_add' _ _ := by
    funext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_left_comm]

def positionIndex (_ : Fin m) (v : Fin n) : ℕ := v.val + 1

end SliceCore.Block.Joint

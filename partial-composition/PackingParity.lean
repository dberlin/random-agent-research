module

public import PackingSingleton
public import WeightedParity
public import SliceEdges

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset Weighted Unbounded.SliceEdge
variable {m : ℕ}

lemma parity_change (x : Cube (Fin m)) (i : Fin m) : Opposite (parity m) x (Unbounded.SliceEdge.flip x i) := by
  have edge : bit i (Unbounded.SliceEdge.flip x i) = -bit i x := by cases h : x i <;> simp [bit,Unbounded.SliceEdge.flip,sgn,h]
  have rest : (∏ j ∈ univ.erase i, bit j (Unbounded.SliceEdge.flip x i)) = ∏ j ∈ univ.erase i, bit j x :=
    prod_congr rfl fun j hj => by simp [bit,Unbounded.SliceEdge.flip,(mem_erase.mp hj).1]
  have change : sgn (parityBit m (Unbounded.SliceEdge.flip x i)) = -sgn (parityBit m x) := by
    rw [sgn_parityBit,sgn_parityBit,
      ← mul_prod_erase _ (fun j => bit j (Unbounded.SliceEdge.flip x i)) (mem_univ i),
      ← mul_prod_erase _ (fun j => bit j x) (mem_univ i),rest,edge,neg_mul]
  refine ⟨parityBit m x,parityBit m (Unbounded.SliceEdge.flip x i),rfl,rfl,?_⟩
  intro eq
  rw [eq] at change
  cases h : parityBit m x <;> norm_num [sgn,h] at change

theorem parity_cost (x : Cube (Fin m)) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    cost (ordinary _) (parity m) x a = ∑ i, a i := by
  refine singleton_optimal ha (Unbounded.SliceEdge.flip x) (parity_change x) ?_
  intro i j
  change Unbounded.SliceEdge.flip x i j ≠ x j ↔ j = i
  by_cases eq : j = i
  · subst j; simp [Unbounded.SliceEdge.flip]
  simp [Unbounded.SliceEdge.flip,eq]

/-- Even with unit physical weights, the effective outer capacity can
    be strictly smaller than the square of the inner degree. -/
theorem capacity_gap (x : Cube (Fin m)) :
    cost (ordinary _) (parity m) x (fun _ => 1) = (m:ℝ) ∧ (bdeg (parity m))^2 = m^2 := by
  rw [parity_cost x (a:=fun _ => 1) (fun _ => zero_le_one),bdeg_parity]
  simp

end PartialComposition.FractionalPacking

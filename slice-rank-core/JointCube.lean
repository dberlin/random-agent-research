module

public import JointAverage
public import JointToggle

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype J]

/-- A family of operators can lose at most `e` dimensions when mapping a
subspace into its joint support. -/
def Price (T : J → V →ₗ[F] Z) (e : ℕ) :=
  ∀ (U : Submodule F V) (B : Submodule F Z), (∀ j, U.map (T j) ≤ B) →
    finrank F U ≤ finrank F B + e

theorem cube_average (T : J → V →ₗ[F] Z) (p : Option J) (e : ℕ) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) :
    (∑ y, finrank F (LinearMap.ker (binarySum T p y))) + (if e = 0 then 0 else 1) ≤
      (∑ y, finrank F (LinearMap.range (binarySum T p y))) + Fintype.card (J → Bool) * e := by
  let K := fun y => LinearMap.ker (binarySum T p y)
  let L := fun y => LinearMap.range (binarySum T p y)
  apply average_bound K L (fun v h => joint v (binary_joint T p v
    (fun y => LinearMap.mem_ker.mp (h y)))) e
  intro N i U B hu tu hb tb
  have free (j : J) (hj : p ≠ some j) : U.map (T j) ≤ B := by
    obtain ⟨σ,h⟩ := toggle_perm T p j hj
    exact carry_best K L N i U B hu hb tb (T j) σ h
  apply price U B
  intro j
  have eq : U ⊓ B.comap (T j) = U := by
    apply tu _ inf_le_left
    apply Finset.sum_congr rfl
    intro y _
    apply congrArg (fun A : Submodule F V => finrank F A)
    apply le_antisymm (inf_le_inf_left _ inf_le_left)
    exact le_inf inf_le_left (le_inf inf_le_right
      (map_le_iff_le_comap.mp (binary_pivot T p U B free j y)))
  exact map_le_iff_le_comap.mpr (inf_eq_left.mp eq)

/-- Positive slack permits an affine cube. At zero slack the zero sample
turns the weak mean bound into a strict maximum bound. -/
theorem cube_half (T : J → V →ₗ[F] Z) (p : Option J) (e : ℕ) (price : Price T e)
    (joint : ∀ v, (∀ j, T j v = 0) → v = 0) (linear : e = 0 → p = none)
    (dim : e < finrank F V) :
    ∃ y, 2 * finrank F (LinearMap.ker (binarySum T p y)) < finrank F V + e := by
  have avg := cube_average T p e price joint
  let k := fun y => finrank F (LinearMap.ker (binarySum T p y))
  let r := fun y => finrank F (LinearMap.range (binarySum T p y))
  by_contra! fail
  have bad (y : J → Bool) (_ : y ∈ Finset.univ) : r y + e ≤ k y := by
    have eq : r y + k y = finrank F V := (binarySum T p y).finrank_range_add_finrank_ker
    have h : finrank F V + e ≤ 2 * k y := fail y
    omega
  by_cases he : e = 0
  · let y : J → Bool := fun _ => false
    have zero : binarySum T p y = 0 := by simp [binarySum, linear he, y]
    have strict : r y + e < k y := by
      unfold r k
      rw [zero, LinearMap.range_zero, LinearMap.ker_zero, finrank_bot, finrank_top, Nat.zero_add]
      exact dim
    have lt := Finset.sum_lt_sum bad ⟨y,Finset.mem_univ _,strict⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at lt
    exact lt.not_ge ((Nat.le_add_right _ _).trans avg)
  · have le := Finset.sum_le_sum bad
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at le
    rw [ite_eq_right he] at avg
    exact (Nat.not_succ_le_self _) (avg.trans le)

#check cube_average
#print axioms cube_average
#check cube_half
#print axioms cube_half
end SliceCore.Block.JointKernel

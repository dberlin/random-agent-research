module

public import JointTransfer
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype I]

theorem bounded_max {A : Type} (a : A) (f : A → ℕ) (n : ℕ) (bound : ∀ x, f x ≤ n) :
    ∃ x, ∀ y, f y ≤ f x := by
  let P := fun k => ∃ x, f x = k
  obtain ⟨x,hx⟩ := Nat.findGreatest_spec (P := P) (bound a) ⟨a,rfl⟩
  refine ⟨x, fun y => ?_⟩
  rw [hx]
  exact le_of_not_gt fun h => Nat.findGreatest_is_greatest h (bound y) ⟨y,rfl⟩

def mass (K : I → Submodule F V) (U : Submodule F V) :=
  ∑ i, finrank F (K i ⊓ U : Submodule F V)

theorem mass_bound (K : I → Submodule F V) (U : Submodule F V) :
    mass K U ≤ Fintype.card I * finrank F U := by
  simpa only [mass, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Submodule.finrank_mono (show K i ⊓ U ≤ U from inf_le_right)

def Best (K : I → Submodule F V) (N i : ℕ) (U : Submodule F V) :=
  ∀ A, N * mass K A + i * finrank F U ≤ N * mass K U + i * finrank F A

/-- Optimize the intersection sum minus a dimension price; ties are broken
by an arbitrary bounded statistic. No finiteness of the field is required. -/
theorem best_tie (K : I → Submodule F V) (N i : ℕ) (f : Submodule F V → ℕ)
    (bound : ∀ U, f U ≤ finrank F V) :
    ∃ U, Best K N i U ∧ ∀ A, Best K N i A → f A ≤ f U := by
  let D := finrank F V
  let score := fun U : Submodule F V => N * mass K U + i * (D - finrank F U)
  have le (U : Submodule F V) : finrank F U ≤ D := U.finrank_le
  obtain ⟨U,hu⟩ := bounded_max ⊥ score (N * (Fintype.card I * D) + i * D)
    (fun A => Nat.add_le_add (Nat.mul_le_mul_left _ ((mass_bound K A).trans
      (Nat.mul_le_mul_left _ (le A)))) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have best : Best K N i U := by
    intro A
    have h := hu A
    have eq (B : Submodule F V) : i * (D - finrank F B) + i * finrank F B = i * D := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le B)]
    unfold score at h
    have := eq A
    have := eq U
    omega
  obtain ⟨M,hm⟩ := bounded_max (⟨U,best⟩ : {A // Best K N i A}) (fun A => f A.val)
    D (fun A => bound A.val)
  exact ⟨M.val,M.property,fun A h => hm ⟨A,h⟩⟩

theorem min_best (K : I → Submodule F V) (N i : ℕ) :
    ∃ U, Best K N i U ∧ ∀ A ≤ U, mass K A = mass K U → A = U := by
  obtain ⟨U,h,tie⟩ := best_tie K N i (fun A => finrank F V - finrank F A)
    (fun _ => Nat.sub_le _ _)
  refine ⟨U,h,fun A sub eq => Submodule.eq_of_le_of_finrank_le sub ?_⟩
  have better : Best K N i A := by
    intro B
    rw [eq]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left i (Submodule.finrank_mono sub)) _) (h B)
  have t := tie A better
  have := U.finrank_le
  omega

theorem max_best (K : I → Submodule F V) (N i : ℕ) :
    ∃ U, Best K N i U ∧ ∀ A, Best K N i A → finrank F A ≤ finrank F U :=
  best_tie K N i (fun A => finrank F A) (fun A => A.finrank_le)

/-- A map carrying each kernel to a permuted image carries the optimizer
for the kernels into a maximal optimizer for the images. -/
theorem carry_best (K : I → Submodule F V) (L : I → Submodule F Z) (N i : ℕ)
    (U : Submodule F V) (B : Submodule F Z) (hu : Best K N i U) (hb : Best L N i B)
    (tie : ∀ C, Best L N i C → finrank F C ≤ finrank F B)
    (T : V →ₗ[F] Z) (σ : Equiv.Perm I) (h : ∀ y, (K y).map T ≤ L (σ y)) : U.map T ≤ B := by
  let A := U ⊓ B.comap T
  let C := B ⊔ U.map T
  have gain : mass K U + mass L B ≤ mass K A + mass L C := by
    unfold mass
    rw [← Equiv.sum_comp σ (fun j => finrank F (L j ⊓ B : Submodule F Z)),
        ← Equiv.sum_comp σ (fun j => finrank F (L j ⊓ C : Submodule F Z)),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => inter_gain T U (K y) B (L (σ y)) (h y)
  have dim : finrank F U + finrank F B = finrank F A + finrank F C := transfer_dim T U B
  have sum := Nat.mul_le_mul_left N gain
  have cost := congrArg (i * ·) dim
  simp only [Nat.mul_add] at sum cost
  have better : Best L N i C := by
    intro D
    have := hu A
    have := hb D
    omega
  have eq : B = C := Submodule.eq_of_le_of_finrank_le le_sup_left (tie C better)
  exact (show U.map T ≤ C from le_sup_right).trans eq.ge

#check carry_best
#print axioms carry_best
#check min_best
#print axioms min_best
#check max_best
#print axioms max_best
end SliceCore.Block.JointKernel

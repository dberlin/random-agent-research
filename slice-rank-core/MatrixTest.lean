module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F X Y : Type} [Field F]

/-- One map to `F^m` is injective on each of a finite family of spaces. At each
step avoid the annihilator of one nonzero vector from every nonzero space. -/
theorem common_columns [Infinite F] [Finite X] {V : Type} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : X → Submodule F V) (m : ℕ)
    (bound : ∀ x, finrank F (S x) ≤ m) :
    ∃ b : Fin m → Dual F V, ∀ x, ∀ v ∈ S x, (∀ i, b i v = 0) → v = 0 := by
  induction m generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun x v hv _ => ?_⟩
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (bound x)),
      Submodule.mem_bot] at hv
  | succ m ih =>
    choose u hu nu using fun x : {x // S x ≠ ⊥} =>
      Submodule.exists_mem_ne_zero_of_ne_bot x.property
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := F) u nu
    have small (x : X) : finrank F (S x ⊓ LinearMap.ker f : Submodule F V) ≤ m := by
      by_cases h : S x = ⊥
      · have hz : S x ⊓ LinearMap.ker f = ⊥ := eq_bot_iff.mpr (inf_le_left.trans h.le)
        exact (Submodule.finrank_eq_zero.mpr hz).le.trans (Nat.zero_le m)
      have lt : S x ⊓ LinearMap.ker f < S x := by
        refine lt_of_le_not_ge inf_le_left fun le => ?_
        exact hf ⟨x, h⟩ (le (hu ⟨x, h⟩)).2
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le (bound x))
    obtain ⟨b, hb⟩ := ih (fun x => S x ⊓ LinearMap.ker f) small
    refine ⟨Fin.cons f b, fun x v hv h => hb x v ⟨hv, ?_⟩ fun i => ?_⟩
    · change f v = 0
      simpa only [Fin.cons_zero] using h 0
    · simpa only [Fin.cons_succ] using h i.succ

variable [Fintype X] [Fintype Y]

/-- Theorem 13, matrix detection. The row tests can even be coordinate rows.
The same tests work for the entire space, independently of the functional. -/
theorem matrix_contractions [Infinite F] (S : Submodule F (X → Y → F)) (m : ℕ)
    (bound : finrank F S < (m + 1) * (m + 2) / 2) :
    ∃ r c : ℕ, r + c = m ∧ ∃ (row : Fin r → X) (col : Fin c → Dual F (Y → F)),
      ∀ M ∈ S, (∀ i, M (row i) = 0) → (∀ i x, col i (M x) = 0) → M = 0 := by
  induction m generalizing S with
  | zero =>
    refine ⟨0, 0, rfl, Fin.elim0, Fin.elim0, fun M hM _ _ => ?_⟩
    rwa [Submodule.finrank_eq_zero.mp (show finrank F S = 0 by omega), Submodule.mem_bot] at hM
  | succ m ih =>
    let R (x : X) : S →ₗ[F] (Y → F) := (LinearMap.proj x).comp S.subtype
    by_cases big : ∃ x, m + 2 ≤ finrank F (LinearMap.range (R x))
    · obtain ⟨x, hx⟩ := big
      let K := (LinearMap.ker (R x)).map S.subtype
      have small : finrank F K < (m + 1) * (m + 2) / 2 := by
        rw [Submodule.finrank_map_subtype_eq]
        have dim := (R x).finrank_range_add_finrank_ker
        have step : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by
          rw [Nat.mul_add (m + 2) (m + 1) 2, Nat.mul_comm (m + 2) (m + 1), Nat.mul_comm (m + 2) 2]
        rw [step] at bound
        omega
      obtain ⟨r, c, size, row, col, detect⟩ := ih K small
      refine ⟨r + 1, c, by omega, Fin.cons x row, col, fun M hM hr hc => detect M ?_ ?_ hc⟩
      · refine ⟨⟨M, hM⟩, ?_, rfl⟩
        change M x = 0
        simpa only [Fin.cons_zero] using hr 0
      · intro i
        simpa only [Fin.cons_succ] using hr i.succ
    · obtain ⟨col, hcol⟩ := common_columns (fun x => LinearMap.range (R x)) (m + 1)
        (fun x => Nat.le_of_lt_succ (not_le.mp (fun h => big ⟨x, h⟩)))
      refine ⟨0, m + 1, Nat.zero_add _, Fin.elim0, col, fun M hM _ hc => funext fun x => ?_⟩
      exact hcol x (M x) ⟨⟨M, hM⟩, rfl⟩ (fun i => hc i x)

private theorem dual_coefficients (f : Dual F (X → F)) :
    ∃ a : X → F, ∀ v, f v = ∑ x, a x * v x := by
  refine ⟨fun x => f fun z => if x = z then 1 else 0, fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ f v]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private theorem grid_coefficients (f : Dual F (X → Y → F)) :
    ∃ a : X → Y → F, ∀ M, f M = ∑ x, ∑ y, a x y * M x y := by
  choose a ha using fun x : X => dual_coefficients
    (f.comp (LinearMap.single F (fun _ : X => Y → F) x))
  refine ⟨a, fun M => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single M, map_sum]
  exact Finset.sum_congr rfl fun x _ => ha x (M x)

/-- Theorem 13, low-rank matrix tests. Every functional on the subspace agrees
there with a sum of at most `m` separable functionals (zero terms allowed). -/
theorem matrix_test [Infinite F] (S : Submodule F (X → Y → F)) (m : ℕ)
    (bound : finrank F S < (m + 1) * (m + 2) / 2) (f : Dual F S) :
    ∃ (a : Fin m → X → F) (b : Fin m → Y → F), ∀ M : S,
      f M = ∑ i, ∑ x, ∑ y, a i x * b i y * M.val x y := by
  obtain ⟨r, c, size, row, col, detect⟩ := matrix_contractions S m bound
  subst m
  let R : S →ₗ[F] (Fin r → Y → F) := LinearMap.pi fun i =>
    (LinearMap.proj (row i)).comp S.subtype
  let C : S →ₗ[F] (Fin c → X → F) := LinearMap.pi fun i => LinearMap.pi fun x =>
    (col i).comp ((LinearMap.proj x).comp S.subtype)
  have inj : LinearMap.ker (R.prod C) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => Subtype.ext ?_
    change (R M, C M) = (0, 0) at hM
    exact detect M M.property (fun i => congrFun (congrArg Prod.fst hM) i)
      (fun i x => congrFun (congrFun (congrArg Prod.snd hM) i) x)
  obtain ⟨g, hg⟩ := (R.prod C).exists_leftInverse_of_injective inj
  let L := f.comp g
  obtain ⟨b, hb⟩ := grid_coefficients (L.comp (LinearMap.inl F _ _))
  obtain ⟨a, ha⟩ := grid_coefficients (L.comp (LinearMap.inr F _ _))
  choose d hd using fun i => dual_coefficients (col i)
  let e (i : Fin r) (x : X) : F := if row i = x then 1 else 0
  refine ⟨Fin.append e a, Fin.append b d, fun M => ?_⟩
  have split : f M = (∑ i, ∑ y, b i y * R M i y) + ∑ i, ∑ x, a i x * C M i x := by
    rw [← hb, ← ha]
    change f M = L (R M, 0) + L (0, C M)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have eq : g (R M, C M) = M := DFunLike.congr_fun hg M
    exact congrArg f eq.symm
  rw [split, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
  congr 1
  · simp [e, ite_mul, R]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      congrArg (a i x * ·) (hd i (M.val x))

#check common_columns
#print axioms common_columns
#check matrix_contractions
#print axioms matrix_contractions
#check matrix_test
#print axioms matrix_test
end SliceCore.Block

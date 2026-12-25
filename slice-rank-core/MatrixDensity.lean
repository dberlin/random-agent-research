module

public import GenericPair
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F X Y N : Type} [Field F] [Fintype X] [Fintype Y]

/-- Polynomial tests in the values of a functional on a family of vectors. -/
theorem plane_polynomial {V : Type} [AddCommGroup V] [Module F V]
    (b : N → V) (p : MvPolynomial N F) :
    PlaneTest (fun f : Dual F V => MvPolynomial.eval (fun i => f (b i)) p) := by
  intro a v w
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C (Polynomial.C c), fun s t => by simp⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨u,hu⟩ := hq
    exact ⟨r+u, fun s t => by simp [hr,hu]⟩
  | mul_X p i hp =>
    obtain ⟨r,hr⟩ := hp
    open Polynomial in
      refine ⟨r * (C (C (a (b i))) + X * C (C (v (b i)) + X * C (w (b i)))), fun s t => ?_⟩
    simp [hr, smul_eq_mul]
    exact Or.inl (by ring)

def matrixForm (S : Submodule F (X → Y → F)) (M : Matrix X Y F) : Dual F S where
  toFun A := ∑ x, ∑ y, M x y * A.val x y
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

/-- Theorem 19: density for every nonzero polynomial in basis coordinates,
with the rank measured on the actual testing matrix. -/
theorem matrix_density [Infinite F] (S : Submodule F (X → Y → F)) (b : Basis N F S)
    (p : MvPolynomial N F) (hp : p ≠ 0) :
    ∃ M : Matrix X Y F, M.rank ≤ Nat.sqrt (finrank F S) ∧
      MvPolynomial.eval (fun i => matrixForm S M (b i)) p ≠ 0 := by
  obtain ⟨c,hc⟩ : ∃ c : N → F, MvPolynomial.eval c p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun c => (h c).trans (map_zero _).symm)
  let f := b.constr F c
  obtain ⟨u,v,h⟩ := generic_pair S _ (Nat.lt_succ_sqrt _) _ (plane_polynomial b p) f
    (by simpa [f] using hc)
  let L := Matrix.of fun x i => u i x
  let R := Matrix.of v
  refine ⟨L * R, (Matrix.rank_mul_le_left _ _).trans
    (L.rank_le_card_width.trans (Fintype.card_fin _).le), ?_⟩
  have eq : matrixForm S (L * R) = rankForm S u v := by
    ext A
    simp only [matrixForm, rankForm, LinearMap.coe_mk, AddHom.coe_mk, L, R,
      Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    conv_lhs => enter [2,x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [eq]
  exact h

/-- A nonzero polynomial in the weights of a full square vanishes on every
smaller rank. On matrix units these weights are exactly the dual coordinates. -/
theorem square_obstruction (F : Type) [Field F] (n : ℕ) :
    ∃ p : MvPolynomial (Fin n × Fin n) F, p ≠ 0 ∧
      ∀ M : Matrix (Fin n) (Fin n) F, M.rank < n →
        MvPolynomial.eval (fun z => M z.1 z.2) p = 0 := by
  let D := Matrix.of fun i j : Fin n => MvPolynomial.X (i,j) (R := F)
  have eval (M : Matrix (Fin n) (Fin n) F) :
      MvPolynomial.eval (fun z : Fin n × Fin n => M z.1 z.2) D.det = M.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [D]
  refine ⟨D.det, fun h => ?_, fun M h => ?_⟩
  · have z := eval 1
    rw [h, map_zero, Matrix.det_one] at z
    exact zero_ne_one z
  · rw [eval]
    by_contra ne
    exact h.ne ((Matrix.rank_of_det_ne_zero ne).trans (Fintype.card_fin _))

namespace Paired
variable {I J : Type} [Fintype I] [Fintype J] {a b : ℕ}

/-- The functional is given only on the span; extend it once and read its weights. -/
theorem functional_rank (A : I → Fin a → X → F) (B : J → Fin a → Y → F)
    (C : I → Fin b → Y → F) (D : J → Fin b → X → F)
    (S : Submodule F (X → Y → F)) (mem : ∀ i j, mixed A B C D i j ∈ S) (f : Dual F S) :
    (Matrix.of fun i j => f ⟨mixed A B C D i j, mem i j⟩).rank ≤
      (a+b)*Nat.sqrt (finrank F (Submodule.span F
        (Set.range fun p : I × J => mixed A B C D p.1 p.2))) := by
  obtain ⟨g,hg⟩ := f.exists_extend
  let l := fun x => g.comp (LinearMap.single F (fun _ : X => Y → F) x)
  let w := fun x y => l x (fun z => if y = z then 1 else 0)
  have expand (M : S) : f M = ∑ x, ∑ y, w x y * M.val x y := by
    rw [← show g M.val = f M from DFunLike.congr_fun hg M]
    conv_lhs => rw [← Finset.univ_sum_single M.val, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change l x (M.val x) = _
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [expand]
  exact weighted_rank A B C D w

/-- With one product per entry, evaluating the matrix units at trace
attains the full square-root bound in every characteristic. -/
theorem trace_sharp (F : Type) [Field F] (n : ℕ) :
    let U := fun i : Fin n => fun _ : Fin 1 => (Pi.single i 1 : Fin n → F)
    let M := mixed U U (fun _ : Fin n => fun _ : Fin 0 => (0 : Fin n → F))
      (fun _ : Fin n => fun _ : Fin 0 => (0 : Fin n → F))
    (Matrix.of fun i j => ∑ x, M i j x x).rank = n ∧
      Nat.sqrt (finrank F (Submodule.span F (Set.range fun z : Fin n × Fin n => M z.1 z.2))) = n := by
  intro U M
  have eq : (Matrix.of fun i j => ∑ x, M i j x x) = 1 := by
    ext i j
    simp [M,U,mixed,Pi.single_apply,Matrix.one_apply,eq_comm]
  have rank := congrArg Matrix.rank eq
  rw [Matrix.rank_one, Fintype.card_fin] at rank
  refine ⟨rank, le_antisymm ?_ ?_⟩
  · have bound : finrank F (Submodule.span F (Set.range fun z : Fin n × Fin n => M z.1 z.2)) ≤
        Fintype.card (Fin n × Fin n) := finrank_range_le_card _
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.sqrt_eq] using Nat.sqrt_le_sqrt bound
  · have h := weighted_rank U U (fun _ : Fin n => fun _ : Fin 0 => (0 : Fin n → F))
      (fun _ : Fin n => fun _ : Fin 0 => (0 : Fin n → F)) (fun x y => if x = y then 1 else 0)
    apply rank.ge.trans
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Nat.add_zero] at h
    exact h

#check functional_rank
#print axioms functional_rank
#check trace_sharp
#print axioms trace_sharp
end Paired
#check matrix_density
#print axioms matrix_density
#check square_obstruction
#print axioms square_obstruction
end SliceCore.Block

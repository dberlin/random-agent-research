module

public import RankProduct
public import AnfSupport

@[expose] public section

namespace VectorScores

open Finset
open scoped Classical

variable {X Y I B : Type*} [Fintype Y]

private theorem rank_add_le (M N : Matrix X Y (ZMod 2)) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add, ← Submodule.finrank_sup_add_finrank_inf_eq]
  refine le_trans (Submodule.finrank_mono ?_) (Nat.le_add_right _ _)
  rintro _ ⟨z, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨z, rfl⟩, _, ⟨z, rfl⟩, rfl⟩

/-- Start with the constant coefficient matrix, then multiply entrywise. -/
private theorem monomial_rank_le (A : I → Matrix X Y (ZMod 2)) (h : ∀ i, (A i).rank ≤ 2)
    (a : ZMod 2) (T : Finset I) :
    (Matrix.of fun x y => a * ∏ i ∈ T, A i x y).rank ≤ 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simpa [Matrix.vecMulVec, Matrix.of] using
      Matrix.rank_vecMulVec_le (fun _ : X => a) (fun _ : Y => (1 : ZMod 2))
  | @insert i T hi ih =>
    let M := Matrix.of fun x y => a * ∏ j ∈ T, A j x y
    have eq : (Matrix.of fun x y => a * ∏ j ∈ insert i T, A j x y) = M.hadamard (A i) := by
      ext x y
      simp only [M, Matrix.of_apply, Matrix.hadamard_apply, prod_insert hi]
      ac_rfl
    rw [eq, card_insert_of_notMem hi, pow_succ]
    exact (hadamard_rank_le M (A i)).trans (Nat.mul_le_mul ih (h i))

variable [Fintype I] (v : I → B → ZMod 2)

/-- Rank budget for the independent monomials, including the empty product. -/
noncomputable def independentCost : ℕ :=
  ∑ T ∈ (univ : Finset I).powerset with LinearIndependent (ZMod 2) (fun i : ↥(T : Finset I) => v i),
    2 ^ T.card

/-- A binary vector equality test on rank-two inputs costs at most the weighted
sum over independent supports of its vector weights. -/
theorem anf_rank_le [Fintype B] (c : B → ZMod 2) (A : I → Matrix X Y (ZMod 2))
    (h : ∀ i, (A i).rank ≤ 2) :
    (Matrix.of fun x y => if ∑ i, (A i x y) • v i = c then (1 : ZMod 2) else 0).rank ≤
      independentCost v := by
  let S := (univ : Finset I).powerset.filter fun T : Finset I =>
    LinearIndependent (ZMod 2) (fun i : T => v i)
  let M (T : Finset I) := Matrix.of fun x y => anfCoeff v c T * ∏ i ∈ T, A i x y
  have eq : (Matrix.of fun x y => if ∑ i, (A i x y) • v i = c then (1 : ZMod 2) else 0) =
      ∑ T ∈ S, M T := by
    ext x y
    rw [Matrix.of_apply, Matrix.sum_apply]
    exact independent_support_anf v c (fun i => A i x y)
  rw [eq]
  change (∑ T ∈ S, M T).rank ≤ ∑ T ∈ S, 2 ^ T.card
  induction S using Finset.induction_on with
  | empty => simp
  | @insert T S hT ih =>
    rw [sum_insert hT, sum_insert hT]
    exact (rank_add_le _ _).trans (Nat.add_le_add (monomial_rank_le A h (anfCoeff v c T) T) ih)

end VectorScores

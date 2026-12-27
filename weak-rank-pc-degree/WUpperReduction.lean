module

public import WRank

@[expose] public section

/-! Reduction to a right inverse on independent rows, shared between the
Polynomial Calculus and Nullstellensatz upper bounds. -/

namespace WeakRank.Upper
open Finset MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {m r s : ℕ}

/-- Select independent rows of `A`. Surjectivity gives the columns of a right
inverse directly, without having to specify their supports. -/
theorem independent_rows (A : Matrix (Fin m) (Fin m) K) (ha : r < A.rank) :
    ∃ I : Fin (r + 1) → Fin m, LinearIndependent K (A.row ∘ I) := by
  obtain ⟨κ, a, hai, hspan, hli⟩ := exists_linearIndependent' K A.row
  let _ := Fintype.ofInjective a hai
  rw [A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli] at ha
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (r + 1)) ≤ Fintype.card κ by simpa using ha)
  exact ⟨a ∘ e, hli.comp e e.injective⟩

/-- Taking an arbitrary vector of prescribed right-hand sides allows us to
select each unit column on the independent row set. -/
theorem right_inverse (A : Matrix (Fin m) (Fin m) K) (I : Fin s → Fin m)
    (hi : LinearIndependent K (A.row ∘ I)) (v : Fin s → K) :
    ∃ b : Fin m → K, ∀ i, ∑ j, A (I i) j * b j = v i := by
  let B : Matrix (Fin s) (Fin m) K := A.submatrix I id
  have hB : LinearIndependent K B.row := hi
  obtain ⟨b,hb⟩ := LinearIndependent.mulVec_surjective (M := B) hB v
  exact ⟨b, fun i => congrFun hb i⟩

def linY (b : Fin m → K) (k : Fin r) : Poly K m r := ∑ j, C (b j) * y K k j

def reduced (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (b : Fin m → K) (i : Fin m) : Poly K m r :=
  ∑ j, C (b j) * eqn A r i j

theorem eqn_degree (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (i j : Fin m) :
    (eqn A r i j).totalDegree ≤ 2 := by
  apply (totalDegree_sub_C_le _ _).trans
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (by simp [x, y])

theorem reduced_degree (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (b : Fin m → K) (i : Fin m) :
    (reduced A r b i).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact eqn_degree _ _ _ _

theorem reduced_eq (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (b : Fin m → K) (i : Fin m) :
    reduced A r b i = (∑ k : Fin r, x K i k * linY b k) - C (∑ j, A i j * b j) := by
  simp only [reduced, eqn, gram, linY, mul_sub, mul_sum, sum_sub_distrib, map_sum, map_mul]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => mul_comm _ _

end
end WeakRank.Upper

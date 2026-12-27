module

public import RankDual
public import RankSchurMixed

@[expose] public section
noncomputable section
namespace PartitionRank.Output
open Classical Finset Matrix Cube MvPolynomial

variable {I J L H Z X F : Type*} [Field F] [Fintype L] [Fintype J] [DecidableEq J]
  [DecidableEq H] [Fintype H] [Fintype X] [Fintype Z]

abbrev Samples (H : Type*) (Δ : Finset F) := Finset H × Δ

def sample (Δ : Finset F) (z : H → Z → F) (M : Matrix I X (Poly H Z F))
    (y : Samples H Δ) (i : I) (x : X) := (ray z y.1 (M i x)).eval y.2.val

def remainder (z : H → Z → F) (M : Matrix I X (Poly H Z F)) (D : Matrix L X (Poly H Z F))
    (u : J → I) (v : J → X) (l : L) (x : X) :=
  jet z univ.toList (Drop.cleared (M.submatrix u v) (M.submatrix u id) (D.submatrix id v) D l x)

/-- Cleared-denominator output interpolation with a single coordinate
pivot. The equations in the conclusion constrain only the released input.
The projection and representation are chosen after restriction to a box. -/
theorem interpolate (z : H → Z → F) (M : Matrix I X (Poly H Z F)) (D : Matrix L X (Poly H Z F))
    (u : J → I) (v : J → X) (Δ : Finset F) (n : ℕ)
    (unit : eval 0 (M.submatrix u v).det ≠ 0)
    (dm : ∀ t i x, (ray z t (M i x)).natDegree ≤ Fintype.card H)
    (dd : ∀ t l x, (ray z t (D l x)).natDegree ≤ Fintype.card H)
    (small : ∀ y, Outer (sample Δ z M y) (Fintype.card J))
    (budget : (Fintype.card J + (n+1)) * Fintype.card H < Δ.card * (n+1)) :
    ∃ (K : Type) (_ : Fintype K) (B : K → X → F),
      Fintype.card K ≤ 2^Fintype.card H * (2^Fintype.card H * n) ∧
      ∀ a, applyRow B a = 0 → ∃ w : Samples H Δ → X → F,
        (∀ y, applyRow (sample Δ z M y) (w y) = 0) ∧
        ∑ y, applyRow (sample Δ z D y) (w y) = applyRow (remainder z M D u v) a := by
  let m := sample Δ z M
  let d := sample Δ z D
  let P := project m d
  let Q := P.map (C : F →+* Poly H Z F)
  let T := Q * D
  let N := fromBlocks (M.submatrix u v) (M.submatrix u id) (T.submatrix id v) T
  have deg (t i x) : (ray z t (T i x)).natDegree ≤ Fintype.card H := by
    simp only [T,Matrix.mul_apply,map_sum,map_mul,Q,map_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l _
    apply Polynomial.natDegree_mul_le.trans
    have eq : ray z t (C (P i l)) = Polynomial.C (P i l) := by simp [ray]
    rw [eq,Polynomial.natDegree_C,zero_add]
    exact dd t l x
  have degree (t i j) : (ray z t (N i j)).natDegree ≤ Fintype.card H := by
    cases i with
    | inl i => cases j with
      | inl j => exact dm t (u i) (v j)
      | inr j => exact dm t (u i) j
    | inr i => cases j with
      | inl j => exact deg t i (v j)
      | inr j => exact deg t i j
  have low (t a) (ha : a ∈ Δ) :
      Outer (fun i j => (ray z t (N i j)).eval a) (Fintype.card J) := by
    let y : Samples H Δ := (t,⟨a,ha⟩)
    let V := P * Matrix.of (d y)
    have val (i x) : (ray z t (T i x)).eval a = V i x := by
      simp [V,T,Q,Matrix.mul_apply,map_sum,Polynomial.eval_finsetSum,ray,d,sample,y]
    have e : (fun i j => (ray z t (N i j)).eval a) =
        fun i j => fromBlocks ((Matrix.of (m y)).submatrix u v) ((Matrix.of (m y)).submatrix u id)
          (V.submatrix id v) V i j := by
      funext i j
      rcases i with (i|i) <;> rcases j with (j|j)
      · rfl
      · rfl
      · exact val i (v j)
      · exact val i j
    rw [e]
    exact stack m d y u v (small y)
  have rank := mixed_schur z (M.submatrix u v) (M.submatrix u id) (T.submatrix id v) T
    Δ n unit degree low budget
  unfold T at rank
  rw [clear_project] at rank
  apply represent
  have eq (f : Dual m d) (x : X) :
      jet z univ.toList ((Q * Drop.cleared (M.submatrix u v) (M.submatrix u id)
        (D.submatrix id v) D) f x) = f.val (fun l => remainder z M D u v l x) :=
    jet_project z univ.toList _ f.val x
  simp only [eq] at rank
  exact rank

end PartitionRank.Output
end

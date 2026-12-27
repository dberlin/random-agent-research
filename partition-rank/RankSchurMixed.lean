module

public import RankSchur
public import RankRays

@[expose] public section
noncomputable section
namespace PartitionRank.Cube
open Classical Finset Matrix MvPolynomial

variable {I J L H X F : Type*} [DecidableEq H] [Field F]

theorem difference_coeff (f : Finset H → Polynomial F) (s : List H) (B : Finset H) (n : ℕ) :
    diff s (fun t => (f t).coeff n) B = (diff s f B).coeff n := by
  induction s generalizing B with
  | nil => rfl
  | cons i s ih => simp only [diff,Polynomial.coeff_sub,ih]

theorem ray_zero (z : H → X → F) (t : Finset H) (p : Poly H X F) :
    (ray z t p).eval 0 = eval 0 p := by
  have e : (Polynomial.evalRingHom 0).comp (ray z t) = eval 0 := by
    ext i <;> simp [ray]
    split <;> simp
  exact DFunLike.congr_fun e p

variable [Fintype H] [Fintype X] [Fintype I] [DecidableEq I]

/-- The same coordinate pivot is used along all subset directions. Only
its value at the common center is required to be a unit. -/
theorem mixed_schur (z : H → X → F)
    (A : Matrix I I (Poly H X F)) (B : Matrix I J (Poly H X F))
    (C : Matrix L I (Poly H X F)) (D : Matrix L J (Poly H X F))
    (Δ : Finset F) (n : ℕ) (unit : eval 0 A.det ≠ 0)
    (degree : ∀ t i j, (ray z t (fromBlocks A B C D i j)).natDegree ≤ Fintype.card H)
    (small : ∀ t a, a ∈ Δ → Outer (fun i j => (ray z t (fromBlocks A B C D i j)).eval a)
      (Fintype.card I))
    (budget : (Fintype.card I + (n+1)) * Fintype.card H < Δ.card * (n+1)) :
    Outer (fun i j => jet z univ.toList (Drop.cleared A B C D i j))
      (2^Fintype.card H * (2^Fintype.card H * n)) := by
  let P := Drop.cleared A B C D
  let h := Fintype.card H
  let f := fun t i j => (ray z t (P i j)).coeff h
  have bound (t) : Outer (f t) (2^h * n) := by
    let φ := ray z t
    have ne : (A.map φ).det ≠ 0 := by
      change (φ.mapMatrix A).det ≠ 0
      rw [← RingHom.map_det]
      intro hz
      apply unit
      rw [← ray_zero z t,show ray z t A.det = 0 from hz,Polynomial.eval_zero]
    have e : fromBlocks (A.map φ) (B.map φ) (C.map φ) (D.map φ) = (fromBlocks A B C D).map φ := by
      ext (i|i) (j|j) <;> rfl
    have go := Drop.schur (A.map φ) (B.map φ) (C.map φ) (D.map φ) Δ h n ne
      (by rw [e]; exact degree t) (by rw [e]; exact small t) budget
    rw [← Drop.natural] at go
    exact go
  have res := rank (univ : Finset H).toList ∅ f _ bound
  have eq (i : L) (j : J) : diff (univ : Finset H).toList (fun t => f t i j) ∅ =
      jet z univ.toList (P i j) := by
    unfold f
    rw [difference_coeff (fun t => ray z t (P i j)),jets _ _ _ (nodup_toList _)
      _ (by simp) _ (by simp [h]),ite_eq_left (by simp [h])]
  simp only [eq,length_toList,card_univ] at res
  exact res

end PartitionRank.Cube
end

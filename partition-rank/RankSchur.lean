module

public import RankDrop
public import RankCoefficient

@[expose] public section
noncomputable section
namespace PartitionRank.Drop
open Classical Matrix Polynomial

variable {I J L : Type*} [Fintype I] [DecidableEq I]
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]

def cleared (A : Matrix I I R) (B : Matrix I J R) (C : Matrix L I R) (D : Matrix L J R) :=
  A.det • D - C * A.adjugate * B

theorem natural (A : Matrix I I R) (B : Matrix I J R) (C : Matrix L I R) (D : Matrix L J R)
    (φ : R →+* S) : (cleared A B C D).map φ = cleared (A.map φ) (B.map φ) (C.map φ) (D.map φ) := by
  have hd : φ A.det = (A.map φ).det := RingHom.map_det φ A
  have ha : A.adjugate.map φ = (A.map φ).adjugate := RingHom.map_adjugate φ A
  unfold cleared
  rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul,ha]
  congr 1
  ext i j; simp [hd]
  exact map_sub φ

theorem det_stack [Fintype J] [DecidableEq J] (A : Matrix I I F) (B : Matrix I J F)
    (C : Matrix J I F) (D : Matrix J J F) (unit : IsUnit A.det)
    (ne : (cleared A B C D).det ≠ 0) : (fromBlocks A B C D).det ≠ 0 := by
  let _ : Invertible A := ⟨A⁻¹,nonsing_inv_mul A unit,mul_nonsing_inv A unit⟩
  rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  apply mul_ne_zero unit.ne_zero
  intro eq
  have adj : A.det • A⁻¹ = A.adjugate := by
    have eq : A.det * ↑unit.unit⁻¹ = (1 : F) := unit.unit.val_inv
    rw [nonsing_inv_apply A unit,smul_smul,eq,one_smul]
  apply ne
  rw [cleared,← adj,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,det_smul,eq,mul_zero]


/-- The differential estimate on one line. Only the center pivot must be
nonsingular; the stack may lose rank at any other interpolation point. -/
theorem schur (A : Matrix I I (Polynomial F)) (B : Matrix I J (Polynomial F))
    (C : Matrix L I (Polynomial F)) (D : Matrix L J (Polynomial F))
    (Δ : Finset F) (h n : ℕ) (unit : A.det ≠ 0)
    (hd : ∀ i j, ((fromBlocks A B C D) i j).natDegree ≤ h)
    (small : ∀ a ∈ Δ, Outer (fun i j => ((fromBlocks A B C D) i j).eval a) (Fintype.card I))
    (budget : (Fintype.card I + (n+1))*h < Δ.card*(n+1)) :
    Outer (fun i j => ((cleared A B C D) i j).coeff h) (2^h * n) := by
  apply coefficient (P := fun i j => cleared A B C D i j)
  by_contra bad
  obtain ⟨u,v,det⟩ := Outer.minor bad
  let U := Sum.map (id : I → I) u
  let V := Sum.map (id : I → I) v
  let M := (fromBlocks A B C D).submatrix U V
  have ne : M.det ≠ 0 := by
    have hu : IsUnit (A.map (embed F)).det := by
      change IsUnit ((embed F).mapMatrix A).det
      rw [← RingHom.map_det]
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (injective F)).mpr unit)
    let P := B.submatrix id v
    let Q := C.submatrix u id
    let T := D.submatrix u v
    have eq : (Matrix.of fun i j => generic (fun i j => cleared A B C D i j) (u i) (v j)) =
        (cleared A P Q T).map (embed F) := by ext; rfl
    rw [eq,natural] at det
    have nz := det_stack _ _ _ _ hu det
    have he : M.map (embed F) = fromBlocks (A.map (embed F)) (P.map (embed F))
        (Q.map (embed F)) (T.map (embed F)) := by ext (i|i) (j|j) <;> rfl
    rw [← he] at nz
    intro e
    exact nz ((RingHom.map_det (embed F) M).symm.trans (by rw [e,map_zero]))
  have sample (a : F) (ha : a ∈ Δ) : (M.map (evalRingHom a)).rank ≤ Fintype.card I := by
    have box : Rectangle (fun i j => ((fromBlocks A B C D) i j).eval a)
        Set.univ Set.univ (Fintype.card I) := ⟨_,small a ha,fun _ _ _ _ => rfl⟩
    exact box.rank_le U V (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  have le := estimate M h _ Δ ne (fun i j => hd (U i) (V j)) sample
  rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_cancel_left] at le
  exact (not_lt_of_ge le) budget

end PartitionRank.Drop
end

module

public import RankProfile

@[expose] public section
noncomputable section
namespace PartitionRank.Chart
open Classical Finset Matrix

variable {J X F : Type*} [Field F] {n : ℕ}

def pivot (M : J → X → F) (u : Fin n → J) (v : Fin n → X) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => M (u i) (v j)

/-- A maximal nonsingular minor controls every further entry by its
Schur complement, including an empty pivot. -/
theorem interpolate {M : J → X → F} {A : Set X} (h : Rectangle M Set.univ A n)
    (u : Fin n → J) (v : Fin n → X) (hv : ∀ i, v i ∈ A) (det : (pivot M u v).det ≠ 0)
    (j : J) (x : X) (hx : x ∈ A) :
    M j x = ∑ l, (∑ i, M j (v i) * (pivot M u v)⁻¹ i l) * M (u l) x := by
  let a := Sum.elim u (fun _ : Unit => j)
  let b := Sum.elim v (fun _ : Unit => x)
  have hb : ∀ i, b i ∈ A := by rintro (i|i); exact hv i; exact hx
  have le := h.rank_le a b (fun _ => Set.mem_univ _) hb
  let P := pivot M u v
  let B : Matrix (Fin n) Unit F := Matrix.of (fun i _ => M (u i) x)
  let C : Matrix Unit (Fin n) F := Matrix.of (fun _ i => M j (v i))
  let D : Matrix Unit Unit F := Matrix.of (fun _ _ => M j x)
  have eq : (Matrix.of fun i k => M (a i) (b k)) = fromBlocks P B C D := by
    ext (i|i) (l|l) <;> rfl
  rw [eq] at le
  have zero : (fromBlocks P B C D).det = 0 := by
    by_contra hn
    let S := fromBlocks P B C D
    have h := (Matrix.rank_mul_le_left S S⁻¹).trans le
    rw [Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hn),Matrix.rank_one,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_unit] at h
    omega
  let _ : Invertible P := ⟨P⁻¹,Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr det),
    Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr det)⟩
  rw [Matrix.det_fromBlocks₁₁,invOf_eq_nonsing_inv] at zero
  have z := (mul_eq_zero.mp zero).resolve_left det
  rw [Matrix.det_unique,Matrix.sub_apply,sub_eq_zero] at z
  simpa only [Matrix.mul_apply,Matrix.of_apply,P,B,C,D] using z

/-- The selected rows suffice for a vector supported on the enlarged side. -/
theorem close [Fintype X] {M : J → X → F} {A : Set X} (h : Rectangle M Set.univ A n)
    (u : Fin n → J) (v : Fin n → X) (hv : ∀ i, v i ∈ A) (det : (pivot M u v).det ≠ 0)
    (z : X → F) (hz : ∀ x, x ∉ A → z x = 0) (zero : ∀ i, ∑ x, M (u i) x * z x = 0) :
    ∀ j, ∑ x, M j x * z x = 0 := by
  intro j
  let c (l : Fin n) := ∑ i, M j (v i) * (pivot M u v)⁻¹ i l
  calc
    _ = ∑ x, ∑ l, c l * (M (u l) x * z x) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ A
      · rw [interpolate h u v hv det j x hx,sum_mul]
        simp only [c,mul_assoc]
      · simp [hz x hx]
    _ = 0 := by rw [sum_comm]; simp only [← mul_sum,zero,mul_zero,sum_const_zero]

end PartitionRank.Chart
end

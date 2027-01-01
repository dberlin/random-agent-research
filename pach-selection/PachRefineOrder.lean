module

public import PachRefineGrouped

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix
open scoped MatrixOrder
variable {d : ℕ}

lemma factor {A : Fin d → Mat d} (pa : ∀ i, (A i).PosSemidef) :
    ∃ v : Fin d → Fin d → Vec d, ∀ i, A i = ∑ j, vecMulVec (v i j) (v i j) := by
  choose v eq using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pa i).nonneg
  refine ⟨fun i j => v i j,fun i => ?_⟩
  rw [eq i]
  ext a b
  simp [Matrix.sum_apply,Matrix.mul_apply,star_eq_conjTranspose,vecMulVec_apply]

theorem mixed_mono {A B : Fin d → Mat d} (pa : ∀ i, (A i).PosSemidef)
    (dom : ∀ i, (B i-A i).PosSemidef) : mixed A ≤ mixed B := by
  obtain ⟨v,va⟩ := factor pa
  obtain ⟨u,ua⟩ := factor (A := fun i => B i-A i) dom
  let V (i : Fin d) : Fin d ⊕ Fin d → Vec d := Sum.elim (v i) (u i)
  let w (_ : Fin d) : Fin d ⊕ Fin d → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  let z (_ : Fin d) (_ : Fin d ⊕ Fin d) := (1:ℝ)
  have a : A = rowMoment w V := by
    funext i
    simp [rowMoment,Fintype.sum_sum_type,w,V,va i]
  have b : B = rowMoment z V := by
    funext i
    simp only [rowMoment,Fintype.sum_sum_type,z,V,one_smul,Sum.elim_inl,Sum.elim_inr]
    rw [← va i,← ua i,add_comm,sub_add_cancel]
  rw [mixed,mixed,a,b,momentPencil_coefficient,momentPencil_coefficient]
  refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have range (i : Fin d) (j : Fin d ⊕ Fin d) : w i j ∈ Set.Icc 0 (z i j) := by
    cases j <;> simp [z,w]
  exact prod_le_prod₀ (fun i _ => (range i (J i)).1) fun i _ => (range i (J i)).2

theorem mixed_smul {A : Fin d → Mat d} (pa : ∀ i, (A i).PosSemidef) (s : Vec d) :
    mixed (fun i => s i • A i) = (∏ i, s i)*mixed A := by
  obtain ⟨v,va⟩ := factor pa
  have a : A = rowMoment (fun _ _ => 1) v := by funext i; simp [rowMoment,va i]
  have b : (fun i => s i • A i) = rowMoment (fun i _ => s i) v := by
    funext i
    simp only [va i,Finset.smul_sum,rowMoment]
  rw [b,a,mixed,mixed,momentPencil_coefficient,momentPencil_coefficient,mul_sum]
  simp

end PachSelection.Refine

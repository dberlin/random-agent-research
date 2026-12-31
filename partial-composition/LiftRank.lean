module

public import LiftEnergy
public import LiftColumns

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Finset ProductLaw
open scoped Classical
variable {I B D : Type} [Fintype I] [Fintype B] [Fintype D]
  {f : Promise (Cube I)} {α η : ℝ} {R : Matrix (Alice I B) (Bob I B) ℝ}

lemma unit_energy {X : Type} [Fintype X] {p : X → ℝ} (h : ∀ x, |p x| ≤ 1) :
    (∑ x, p x ^ 2) ≤ (Fintype.card X : ℝ) := by
  have u (x : X) (_ : x ∈ (univ : Finset X)) : p x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h x)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum u

theorem rank_bound (hη : 0 < η) (ha : η < α) (hf : ∃ z b, f z = some b)
    (k : 0 < Fintype.card B) (v : Valid f α R) :
    (loss α η)^2 * (Fintype.card B:ℝ)^degreeAt f η ≤ (R.rank:ℝ) := by
  -- Match the enumeration used by energy for the abstract cube on I × B.
  let _ : DecidableEq (I × B) := fun x y => Classical.propDecidable (x = y)
  obtain ⟨n,rfl',U,W,h,hu,hw⟩ := columns R
  have N := card_cube_pos (I × B)
  have l (a : I → B) : energy (restrict W a) ≤ (Fintype.card (Alice I B):ℝ) := by
    apply energy_le
    intro z
    unfold restrict
    rw [hw]
    exact unit_energy fun x => v.1 x _
  refine (lifting_energy hη ha hf k v (U:=U) (W:=W) h N.le l).trans ?_
  rw [energy,unifAvg,smul_eq_mul,sum_comm]
  simp only [hu,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,rfl']
  rw [mul_comm _ (Fintype.card (Alice I B):ℝ),← mul_assoc,mul_inv_cancel₀ N.ne',one_mul]

/-- The right side bounds the product of the two maximum Euclidean row
    norms. There is no restriction on the finite factorization dimension. -/
theorem factor_bound (hη : 0 < η) (ha : η < α) (hf : ∃ z b, f z = some b)
    (k : 0 < Fintype.card B) (v : Valid f α R) {U : D → Alice I B → ℝ} {W : D → Bob I B → ℝ}
    (h : Factors R U W) {A C : ℝ} (pa : 0 ≤ A) (pc : 0 ≤ C)
    (hu : ∀ x, ∑ t, (U t x)^2 ≤ A^2) (hw : ∀ y, ∑ t, (W t y)^2 ≤ C^2) :
    loss α η * Real.sqrt ((Fintype.card B:ℝ)^degreeAt f η) ≤ A*C := by
  have l (a : I → B) : energy (restrict W a) ≤ C^2 := energy_le (fun z => hw (a,z))
  have q := (lifting_energy hη ha hf k v h (sq_nonneg C) l).trans
    (mul_le_mul_of_nonneg_right (energy_le hu) (sq_nonneg C))
  apply le_of_sq_le_sq _ (mul_nonneg pa pc)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow]
  exact q

end PartialComposition.Pattern

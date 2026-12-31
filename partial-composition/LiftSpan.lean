module

public import LiftPattern

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open Metric WithLp
open scoped RealInnerProductSpace

abbrev RowSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitRow (n : ℕ) := ↥(closedBall (0 : RowSpace n) 1)

lemma row_inner {n : ℕ} (x y : RowSpace n) : ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply,mul_comm]

lemma row_le {n : ℕ} (x : UnitRow n) : ‖x.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.property

/-- Includes zero radii: in that case the original row is zero. -/
lemma normalize_rows {n : ℕ} {X : Type} (U : Fin n → X → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x, (∑ t, (U t x)^2) ≤ A^2) :
    ∃ u : X → UnitRow n, ∀ x, (toLp 2 (fun t => U t x) : RowSpace n) = A • (u x).val := by
  let v (x : X) : RowSpace n := toLp 2 (fun t => U t x)
  have bound (x) : ‖v x‖ ≤ A := by
    apply le_of_sq_le_sq _ ha
    rw [EuclideanSpace.real_norm_sq_eq]
    exact h x
  rcases ha.eq_or_lt with e|p
  · subst A
    refine ⟨fun _ => ⟨0,mem_closedBall_self zero_le_one⟩,fun x => ?_⟩
    rw [zero_smul]
    exact norm_le_zero_iff.mp (bound x)
  have unit (x) : A⁻¹ • v x ∈ closedBall (0 : RowSpace n) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      inv_mul_le_iff₀ p,mul_one]
    exact bound x
  exact ⟨fun x => ⟨_,unit x⟩,fun x => (smul_inv_smul₀ p.ne' (v x)).symm⟩

/-- The span of *both* lists has dimension bounded by their total size.
    Coordinates in this span preserve all pairings, even at rank zero. -/
theorem compress_rows {n : ℕ} {J : Type} [Fintype J] (v : J → UnitRow n) :
    ∃ d : Fin (Fintype.card J + 1), ∃ w : J → UnitRow d.val,
      ∀ i j, ⟪(w i).val,(w j).val⟫ = ⟪(v i).val,(v j).val⟫ := by
  let u (j) := (v j).val
  let S := Submodule.span ℝ (Set.range u)
  let z (j) : S := ⟨u j,Submodule.subset_span (Set.mem_range_self j)⟩
  let b := stdOrthonormalBasis ℝ S
  have size : Module.finrank ℝ S ≤ Fintype.card J := finrank_range_le_card (R:=ℝ) u
  have inside (j) : b.repr (z j) ∈ closedBall (0 : RowSpace (Module.finrank ℝ S)) 1 := by
    rw [mem_closedBall,dist_zero_right,b.repr.norm_map]
    exact row_le (v j)
  exact ⟨⟨_,Nat.lt_succ_of_le size⟩,fun j => ⟨_,inside j⟩,fun i j => b.repr.inner_map_map (z i) (z j)⟩

end PartialComposition.Pattern

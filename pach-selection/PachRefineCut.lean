module

public import PachRefineFree

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Module Finset Real
open scoped MatrixOrder
variable {d : ℕ}

abbrev Plane (d : ℕ) := Submodule ℝ (Space d)

def admissible (T : Fin d → Mat d) (budget : ℝ) (L : Plane d) : Prop :=
  ∀ u ∈ L, ‖u‖ = 1 → ∑ i, log (u.ofLp ⬝ᵥ T i *ᵥ u.ofLp) ≤ budget

lemma admissible.restrict {T : Fin d → Mat d} {budget : ℝ} {L W : Plane d}
    (h : admissible T budget L) (sub : W ≤ L) : admissible T budget W :=
  fun u hu => h u (sub hu)

lemma trace_nonneg {A B : Mat d} (pa : A.PosSemidef) (pb : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  obtain ⟨V,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pa.nonneg
  have p := (pb.mul_mul_conjTranspose_same V).trace_nonneg
  rw [trace_mul_cycle,← star_eq_conjTranspose,← h] at p
  exact p

lemma proj_psd (L : Plane d) : (subspaceProjector L).PosSemidef := by
  have p := subspaceProjector_isStarProjection L
  have h := posSemidef_conjTranspose_mul_self (subspaceProjector L)
  rwa [← star_eq_conjTranspose,p.isSelfAdjoint.star_eq,p.isIdempotentElem.eq] at h

lemma proj_difference {L W : Plane d} (sub : W ≤ L) :
    (subspaceProjector L-subspaceProjector W).PosSemidef := by
  let P := subspaceProjector L
  let Q := subspaceProjector W
  have p := subspaceProjector_isStarProjection L
  have q := subspaceProjector_isStarProjection W
  have eq : Q*P = Q := by
    have inj : Function.Injective (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
      (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
    apply inj
    unfold P Q
    rw [map_mul,toEuclideanCLM_subspaceProjector,toEuclideanCLM_subspaceProjector]
    exact Submodule.starProjection_comp_starProjection_of_le sub
  have flip := congrArg star eq
  rw [star_mul,show star P = P from p.isSelfAdjoint.star_eq,
    show star Q = Q from q.isSelfAdjoint.star_eq] at flip
  have h := (proj_psd L).mul_mul_conjTranspose_same (1-Q)
  change ((1-Q)*P*(1-Q)ᴴ).PosSemidef at h
  rw [← star_eq_conjTranspose,show star (1-Q) = 1-Q from q.one_sub.isSelfAdjoint.star_eq,
    sub_mul,one_mul,eq,mul_sub,mul_one,sub_mul,flip,show Q*Q = Q from q.isIdempotentElem.eq,
    sub_self,sub_zero] at h
  exact h

def residual (B : Fin d → Mat d) (J : Finset (Fin d)) (L : Plane d) :=
  (subspaceProjector L * ∑ i ∈ univ \ J, B i).trace

lemma cut_loss {B : Fin d → Mat d} (pos : ∀ i, (B i).PosSemidef)
    (iso : (1 - ∑ i, B i).PosSemidef) (J : Finset (Fin d)) (L V : Plane d) :
    residual B J L ≤ residual B J (L ⊓ Vᗮ) + finrank ℝ V := by
  have p : (∑ i ∈ J, B i).PosSemidef := posSemidef_sum _ fun i _ => pos i
  have cap : (1 - ∑ i ∈ univ \ J, B i).PosSemidef := by
    rw [← sum_sdiff (subset_univ J) (f := B),← sub_sub] at iso
    simpa only [sub_add_cancel] using iso.add p
  have price := trace_nonneg (proj_difference (show L ⊓ Vᗮ ≤ L from inf_le_left)) cap
  rw [mul_sub,mul_one,sub_mul,trace_sub,trace_sub,trace_sub] at price
  have dim := availableSpace_trace_loss (subspaceProjector_isStarProjection L)
    (subspaceProjector_isStarProjection V)
  rw [availableSpace,range_subspaceProjector,range_subspaceProjector,trace_subspaceProjector V] at dim
  unfold residual
  linarith only [price,dim]

lemma stopping {B T : Fin d → Mat d} {budget cap : ℝ} (pos : ∀ i, (B i).PosSemidef)
    (iso : (1 - ∑ i, B i).PosSemidef) (J : Finset (Fin d)) (V : Plane d)
    (stop : ∀ W : Plane d, admissible T budget W → W ≤ Vᗮ → residual B J W ≤ cap)
    (L : Plane d) (h : admissible T budget L) : residual B J L ≤ cap + finrank ℝ V :=
  (cut_loss pos iso J L V).trans (add_le_add (stop _ (h.restrict inf_le_left) inf_le_right) le_rfl)

end PachSelection.Refine

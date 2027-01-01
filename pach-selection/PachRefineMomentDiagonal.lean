module

public import PachRefineMomentEllipsoid
public import PachRefineMomentCoordinates

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
open scoped MatrixOrder
variable {d : ℕ} {C U : Mat d}

lemma psd_hadamard (psd : C.PosSemidef) : C.det ≤ ∏ i, C i i := by
  obtain ⟨R,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp psd.nonneg
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at e
  have eq : (rowGram Rᵀ univ).det = C.det := by
    rw [rowGram_univ_det,e,det_mul,det_transpose,sq]
  let Y := fun i => toLp 2 (Rᵀ i)
  have inj : Set.InjOn Fin.val (↑(univ : Finset (Fin d)) : Set (Fin d)) := fun _ _ _ _ h => Fin.ext h
  rw [← eq]
  change (rowGram (fun i j => R j i) univ).det ≤ _
  rw [rowGram_eq_gramOn,det_gramOn_eq_prod _ inj]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  have le := (sp Y (prev Fin.val univ i))ᗮ.norm_starProjection_apply_le (Y i)
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq,e]
  unfold Y
  rw [EuclideanSpace.inner_toLp_toLp,star_trivial]
  rfl

lemma diag_log (pos : C.PosDef) (unit : U*Uᴴ = 1) :
    log C.det ≤ ∑ i, log ((Uᴴ*C*U) i i) := by
  have eq : (Uᴴ*C*U).det = C.det := by
    have h := congrArg Matrix.det unit
    rw [det_mul,det_one] at h
    rw [det_mul,det_mul,mul_comm _ U.det,← mul_assoc,h,one_mul]
  have psd := pos.posSemidef.conjTranspose_mul_mul_same U
  have bound := psd_hadamard psd
  rw [eq] at bound
  have hp := pos.det_pos.trans_le bound
  have ne : ∀ i ∈ univ, (Uᴴ*C*U) i i ≠ 0 := (prod_ne_zero_iff.mp hp.ne')
  exact (log_le_log pos.det_pos bound).trans_eq (log_prod ne)

lemma basis_price (pos : C.PosDef) (unit : U*Uᴴ = 1) (σ : Equiv.Perm (Fin d)) :
    log C.det ≤ ∑ i, log ((Uᴴ*C*U) (σ i) (σ i)) :=
  (diag_log pos unit).trans_eq (Equiv.sum_comp σ (fun i => log ((Uᴴ*C*U) i i))).symm

end PachSelection.Refine

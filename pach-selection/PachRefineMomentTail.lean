module

public import PachRefineMomentCoordinates

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
variable {d : ℕ} {A : Mat d}

def bottom (h : A.IsHermitian) (a : ℝ) := univ.filter fun i => sorted h i < a

def lowPlane (h : A.IsHermitian) (a : ℝ) := LinearMap.range (thinProjector h a).toEuclideanLin

lemma low_proj (h : A.PosSemidef) (a : ℝ) :
    subspaceProjector (lowPlane h.isHermitian a) = thinProjector h.isHermitian a := by
  obtain ⟨p,id,_,_⟩ := thinProjector_spec h a
  have proj : IsStarProjection (thinProjector h.isHermitian a) := ⟨id,p.isHermitian.eq⟩
  have inj : Function.Injective (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  apply inj
  rw [toEuclideanCLM_subspaceProjector,projector_eq_starProjection proj,lowPlane]

lemma tail_eq (h : A.PosSemidef) (a : ℝ) (B : Fin d → Mat d) (J : Finset (Fin d)) :
    tailLoad (coords h.isHermitian B) (bottom h.isHermitian a) J =
      residual B J (lowPlane h.isHermitian a) := by
  let e := h.isHermitian.eigenvalues
  let U : Mat d := h.isHermitian.eigenvectorUnitary
  let f := fun i => if e i < a then (1:ℝ) else 0
  have swap (g : Fin d → Fin d → ℝ) :
      (∑ i ∈ bottom h.isHermitian a, ∑ j ∈ univ \ J, g i j) =
      ∑ j ∈ univ \ J, ∑ i ∈ bottom h.isHermitian a, g i j := Finset.sum_comm
  rw [residual,low_proj h,Matrix.mul_sum,trace_sum,tailLoad,
    swap (fun i j => coords h.isHermitian B i j)]
  refine sum_congr rfl fun j _ => ?_
  change _ = (U * diagonal f * Uᴴ * B j).trace
  rw [Matrix.mul_assoc (U * diagonal f),trace_mul_cycle,Matrix.trace,
    ← Equiv.sum_comp (Tuple.sort e),bottom,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply,Matrix.mul_diagonal,f,coords,sorted,basisWeights,U,e]

lemma low_order (h : A.IsHermitian) (a : ℝ) :
    (a • thinProjector h a - A * thinProjector h a).PosSemidef := by
  let U : Mat d := h.eigenvectorUnitary
  let e := h.eigenvalues
  let f := fun i => if e i < a then (1:ℝ) else 0
  have hu : Uᴴ*U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have eq : U*diagonal e*Uᴴ = A := by
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] at hs
    exact hs.symm
  have price : (a • diagonal f-diagonal e * diagonal f).PosSemidef := by
    rw [← diagonal_smul,diagonal_mul_diagonal,diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    change 0 ≤ a*f i-e i*f i
    by_cases t : e i < a
    · simpa [f,t] using sub_nonneg.mpr t.le
    simp [f,t]
  have p := price.mul_mul_conjTranspose_same U
  rw [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul] at p
  have prod : A * thinProjector h a = U * (diagonal e * diagonal f) * Uᴴ := by
    change A * (U * diagonal f * Uᴴ) = _
    rw [← eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,hu,mul_one,
      Matrix.mul_assoc U]
  rw [prod]
  exact p

lemma low_cap (h : A.PosSemidef) (a : ℝ) (v : Space d) (hv : v ∈ lowPlane h.isHermitian a)
    (one : ‖v‖ = 1) : quad A v ≤ a := by
  have p := low_order h.isHermitian a
  have eq : thinProjector h.isHermitian a *ᵥ v.ofLp = v.ofLp := by
    obtain ⟨w,rfl⟩ := hv
    let E := thinProjector h.isHermitian a
    change E *ᵥ (E *ᵥ w.ofLp) = E *ᵥ w.ofLp
    rw [mulVec_mulVec,(thinProjector_spec h a).2.1]
  have cap := p.dotProduct_mulVec_nonneg v.ofLp
  have zn : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have t := quad_one v
    rwa [quad,one_mulVec,one,one_pow] at t
  rw [star_trivial,sub_mulVec,smul_mulVec,← mulVec_mulVec,eq,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,zn,mul_one,sub_nonneg] at cap
  exact cap

end PachSelection.Refine

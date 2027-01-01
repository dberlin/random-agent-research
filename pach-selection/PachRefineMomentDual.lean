module

public import PachRefineSchur

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real WithLp
open scoped MatrixOrder InnerProductSpace
variable {d : ℕ}

lemma quad_one (u : Space d) : quad 1 u = ‖u‖^2 := by
  rw [quad,one_mulVec,EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct,sq]

lemma quad_le {A B : Mat d} (le : (B-A).PosSemidef) (x : Space d) : quad A x ≤ quad B x := by
  have h := le.dotProduct_mulVec_nonneg x.ofLp
  rwa [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg] at h

lemma quad_smul (a : ℝ) (A : Mat d) (u : Space d) : quad (a • A) u = a*quad A u := by
  rw [quad,quad,smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma quad_add (A B : Mat d) (u : Space d) : quad (A+B) u = quad A u+quad B u := by
  rw [quad,quad,quad,add_mulVec,dotProduct_add]

lemma root_map {M : Mat d} (pm : M.PosSemidef) :
    ∃ P : Map d, ∀ v : Space d, ‖P v‖^2 = quad M v := by
  obtain ⟨A,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pm.nonneg
  refine ⟨A.toEuclideanLin,fun v => ?_⟩
  change ‖toLp 2 (A *ᵥ v.ofLp)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_toLp_toLp,star_trivial,quad,eq,
    star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]

lemma dual_bound {T M : Mat d} (pt : T.PosDef) (eq : T*M = 1) (u v : Space d) :
    ⟪u,v⟫_ℝ^2 ≤ quad T u * quad M v := by
  by_cases zero : u = 0
  · simp [zero,quad]
  have ne : u.ofLp ≠ 0 := by
    intro h
    exact zero (by rw [← toLp_ofLp (p := 2) u,h,toLp_zero])
  have pos : 0 < quad T u := by simpa only [star_trivial,quad] using pt.dotProduct_mulVec_pos ne
  let a := u.ofLp ⬝ᵥ v.ofLp
  let b := quad T u
  let y := M *ᵥ v.ofLp
  have ty : T *ᵥ y = v.ofLp := by unfold y; rw [mulVec_mulVec,eq,one_mulVec]
  have cross : y ⬝ᵥ T *ᵥ u.ofLp = a := by
    rw [dotProduct_mulVec,← mulVec_transpose,pt.isHermitian.isSymm.eq,ty,dotProduct_comm]
  have sq : y ⬝ᵥ v.ofLp = quad M v := dotProduct_comm _ _
  have raw := pt.posSemidef.dotProduct_mulVec_nonneg (b • y - a • u.ofLp)
  rw [star_trivial,mulVec_sub,mulVec_smul,mulVec_smul,ty,dotProduct_sub,sub_dotProduct,
    sub_dotProduct] at raw
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,cross,sq] at raw
  unfold a b quad at raw
  have inner_eq : ⟪u,v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
    change ⟪toLp 2 u.ofLp,toLp 2 v.ofLp⟫_ℝ = _
    rw [EuclideanSpace.inner_toLp_toLp,star_trivial,dotProduct_comm]
  rw [inner_eq]
  apply le_of_mul_le_mul_left _ pos
  unfold quad
  linarith only [raw]

lemma dual_of_inverse {T M : Mat d} (pt : T.PosDef) (pm : M.PosSemidef) (eq : T*M = 1)
    (lo : (M-1).PosSemidef) : ∃ P : Map d, Dual T P ∧ ∀ v, ‖P v‖^2 = quad M v := by
  obtain ⟨P,hp⟩ := root_map pm
  refine ⟨P,⟨?_,?_,?_⟩,hp⟩
  · intro u unit
    have nz : u.ofLp ≠ 0 := by
      intro h
      rw [← toLp_ofLp (p := 2) u,h,toLp_zero,norm_zero] at unit
      exact zero_ne_one unit
    simpa only [quad,star_trivial] using pt.dotProduct_mulVec_pos nz
  · intro u v
    rw [hp]
    exact dual_bound pt eq u v
  intro v
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hp,← quad_one]
  exact quad_le lo v

end PachSelection.Refine

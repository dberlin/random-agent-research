module

public import FaceStarFactors
public import FaceStarDecrease

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star.Axes
open Finset Real Spherical FacetSimplex Matrix
variable {ι : Type} [DecidableEq ι] {i j k l : ι} {P : Model} (A : Axes P)

def cov (i j l : ι) (v : ThreeVec) (d : ℝ) := Spherical.gram (A.extRows i j l v d)

lemma cov_symm (i j l : ι) (v : ThreeVec) (d : ℝ) (r s : ι) :
    A.cov i j l v d r s = A.cov i j l v d s r := by
  unfold cov Spherical.gram
  exact dotProduct_comm _ _

lemma triple_diag (i j r : ι) : A.triple i j r ⬝ᵥ A.triple i j r = 1 := by
  unfold triple
  split_ifs
  · exact A.first_unit
  · exact A.second_unit
  exact A.third_unit

lemma cov_diag {v : ThreeVec} {d : ℝ} (hd : d*d+v ⬝ᵥ v = 1) (i j l r : ι) : A.cov i j l v d r r = 1 := by
  unfold cov Spherical.gram extRows
  split_ifs
  · rw [cons_dot,hd]
  rw [cons_dot,zero_mul,zero_add,A.triple_diag]

lemma isotropic (h : Distinct i j k l) :
    let B := A.cov i j l 0 1
    B i j = -P.M ∧ B i k = -P.w ∧ B j k = P.w ∧ B i l = 0 ∧ B j l = 0 ∧ B k l = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := A.triple_eq h
  simp only [cov,Spherical.gram,extRows,ite_true,ite_eq_right h.li.symm,
    ite_eq_right h.lj.symm,ite_eq_right h.lk.symm,h₁,h₂,h₃,cons_dot,zero_mul,zero_add,dotProduct_zero,
    A.pair₁₂,A.pair₁₃,A.pair₂₃,and_self]

lemma initial_positive (h : Distinct i j k l) : Positive {i,j,k,l} (A.cov i j l 0 1) :=
  positive_of_solve (A.ext_solve h 0 zero_lt_one)

lemma initial_diag (i j l r : ι) : A.cov i j l 0 1 r r = 1 := A.cov_diag (by simp) i j l r

lemma final_positive (h : Distinct i j k l) {x y z : ℝ} (hq : P.M^2*P.q x y z < 0.465) :
    Positive {i,j,k,l} (A.cov i j l (A.shift x y z) (noise (P := P) x y z)) :=
  positive_of_solve (A.ext_solve h _ (Real.sqrt_pos.mpr (by linarith only [hq])))

lemma final_diag {x y z : ℝ} (hq : P.M^2*P.q x y z < 0.465) (i j l r : ι) :
    A.cov i j l (A.shift x y z) (noise (P := P) x y z) r r = 1 := by
  apply A.cov_diag
  rw [← sq,noise,Real.sq_sqrt (by linarith only [hq]),A.shift_norm,sub_add_cancel]

variable {M w : ℝ}

theorem stationary (B : Axes (model M w)) (h : Distinct i j k l) (hm : M ≤ 0.374)
    (hw : 0 ≤ w) (hw' : w ≤ M) {x y z : ℝ}
    (he : (model M w).a*x+(model M w).b*y+(model M w).c*z = 0)
    (hq : M^2*(model M w).q x y z < 0.465) :
    let C := B.cov i j l 0 1
    let D := B.cov i j l (B.shift x y z) (noise (P := model M w) x y z)
    HasDerivAt (fun t => ratio {i,j,k,l} (segment C D t)) 0 0 := by
  let C := B.cov i j l 0 1
  let D := B.cov i j l (B.shift x y z) (noise (P := model M w) x y z)
  let I : Finset ι := {i,j,k,l}
  have hp := B.initial_positive h
  have hd (r : ι) : C r r = D r r := (B.initial_diag i j l r).trans (B.final_diag hq i j l r).symm
  have h₀ := plackett ι I C D hp (B.final_positive h hq) (fun r _ => hd r) 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hh := edgeSum_four h.ij h.ki h.kj h.fresh (show I = _ from rfl)
    (B.cov_symm i j l 0 1) (B.cov_symm i j l _ _) (B.cov_symm i j l 0 1) hd
  obtain ⟨hij,hik,hjk,hil,hjl,hkl⟩ := B.isotropic h
  obtain ⟨h₁,h₂,h₃⟩ := independent_coeffs h rfl hp (B.initial_diag i j l) (B.cov_symm i j l 0 1)
    hil hjl hkl hm hw hw' hij hik hjk
  obtain ⟨_,_,_,_,a,b,c,d,e,f⟩ := B.entries h hq
  change C i j = -M at hij
  change C i k = -w at hik
  change C j k = w at hjk
  change C i l = 0 at hil
  change C j l = 0 at hjl
  change C k l = 0 at hkl
  change factor I C i l = _ at h₁
  change factor I C j l = _ at h₂
  change factor I C k l = _ at h₃
  change D i j = -M at a
  change D i k = -w at b
  change D i l = -(M*x) at c
  change D j k = w at d
  change D j l = -(M*y) at e
  change D k l = -(M*z) at f
  change -edgeSum I C D C / 2 = (C i j-D i j)*factor I C i j + (C i k-D i k)*factor I C i k +
    (C j k-D j k)*factor I C j k + (C i l-D i l)*factor I C i l + (C j l-D j l)*factor I C j l +
    (C k l-D k l)*factor I C k l at hh
  rw [a,b,c,d,e,f,hij,hik,hjk,hil,hjl,hkl,h₁,h₂,h₃] at hh
  have hz : edgeSum I C D C = 0 := by
    linarith only [hh,congrArg (fun s => M*(2/π)*s) he]
  rw [show segment C D 0 = C by funext a b; simp [segment],hz,zero_div] at h₀
  exact h₀

end PachSelection.Orthant.Star.Axes

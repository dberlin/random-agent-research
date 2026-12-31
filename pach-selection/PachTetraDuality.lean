module

public import PachTetraStationary

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Orthant Real Finset
variable {i j k l : Index} {A D : Table}

/-- A common algebraic condition for the inverse of a positive definite
matrix and the outer square of a kernel vector at the rank-three boundary. -/
structure Reciprocal (A D : Table) : Prop where
  symm : ∀ i j, D i j = D j i
  pos : ∀ i, 0 < D i i
  orthogonal : ∀ i j, i ≠ j → ∑ k, A i k * D k j = 0

lemma conditional_pivot_left (hs : ∀ i j, A i j = A j i) (hp : 0 < pairDet A i j) (k : Index) :
    conditional A i j k i = 0 := by
  rw [conditional,correction_eq (hs i j),mul_comm (regress A i j k),mul_comm (regress A j i k),
    regress_eq (hs i j) hp.ne',sub_self]

lemma conditional_pivot_right (hs : ∀ i j, A i j = A j i) (hp : 0 < pairDet A j i) (k : Index) :
    conditional A i j k j = 0 := by
  rw [conditional,correction_eq (hs i j),mul_comm (regress A i j k),mul_comm (regress A j i k),
    add_comm,regress_eq (hs j i) hp.ne',sub_self]

lemma conditional_orthogonal (hs : ∀ i j, A i j = A j i) (hp : 0 < pairDet A i j)
    (hp' : 0 < pairDet A j i) (h : Reciprocal A D) (p : Paired i j k l) :
    conditional A i j k k * D k l + conditional A i j k l * D l l = 0 := by
  have he : (∑ a, conditional A i j k a * D a l) = 0 := by
    calc
      _ = (∑ a, A k a*D a l) - regress A i j k*(∑ a, A i a*D a l) -
          regress A j i k*(∑ a, A j a*D a l) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [conditional,correction_eq (hs i j),hs a i,hs a j]
        ring
      _ = 0 := by rw [h.orthogonal k l p.kl,h.orthogonal i l p.li.symm,
        h.orthogonal j l p.lj.symm]; ring
  simpa only [p.all,sum_insert (show i ∉ ({j,k,l} : Finset Index) by simp [p.ij,p.ki.symm,p.li.symm]),
    sum_insert (show j ∉ ({k,l} : Finset Index) by simp [p.kj.symm,p.lj.symm]),
    sum_insert (show k ∉ ({l} : Finset Index) by simp [p.kl]),sum_singleton,
    conditional_pivot_left hs hp,conditional_pivot_right hs hp',zero_mul,zero_add] using he

lemma reciprocal_corr {a b c d x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : a*y + x*d = 0) (h₂ : b*y+x*c = 0) : -(x/√(a*b)) = y/√(c*d) := by
  have he : (a*b)*y^2 = (c*d)*x^2 := by
    linear_combination b*y*h₁ - x*d*h₂
  have hs : (-(x/√(a*b)))^2 = (y/√(c*d))^2 := by
    rw [neg_sq,div_pow,div_pow,sq_sqrt (mul_pos ha hb).le,sq_sqrt (mul_pos hc hd).le,
      div_eq_div_iff (mul_pos ha hb).ne' (mul_pos hc hd).ne']
    linarith only [he]
  rcases le_total 0 y with hy|hy
  · have hx : x ≤ 0 := le_of_mul_le_mul_right (by linarith only [h₁,mul_nonneg ha.le hy]) hd
    exact (sq_eq_sq₀ (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hx (sqrt_nonneg _)))
      (div_nonneg hy (sqrt_nonneg _))).mp hs
  · have hx : 0 ≤ x := le_of_mul_le_mul_right (by linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos ha.le hy]) hd
    have hz := (sq_eq_sq₀ (div_nonneg hx (sqrt_nonneg (a*b)))
      (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hy (sqrt_nonneg (c*d))))).mp
      (by simpa only [neg_sq] using hs)
    exact neg_eq_iff_eq_neg.mpr hz

/-- The same identity holds at a two-plus-two kernel by replacing the
inverse with `a aᵀ`. No continuity of the inverse is being asserted. -/
theorem theta_reciprocal {u : Frame} (h : Essential u) (hd : Reciprocal (gram u) D)
    (p : Paired i j k l) : theta (gram u) i j = arccos (corr D k l) := by
  have hs := gram_symmetric u
  have hp := pair_positive h p.ij
  have hp' := pair_positive h p.ij.symm
  have h₁ := conditional_orthogonal hs hp hp' hd p
  have h₂ := conditional_orthogonal hs hp hp' hd p.swap.flip.swap
  rw [hd.symm l k,show conditional (gram u) i j l k = conditional (gram u) i j k l by
    rw [conditional,conditional,hs l k,correction_symm (gram u) i j l k]] at h₂
  rw [theta_pair hs p,supplement,corr,corr]
  exact congrArg arccos (reciprocal_corr (conditional_diag h p.ij p.ki p.kj)
    (conditional_diag h p.ij p.li p.lj) (hd.pos k) (hd.pos l) h₁ h₂)

end PachSelection.Spherical.Tetra

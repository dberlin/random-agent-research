module

public import PachPolarTransfer

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Matrix Finset Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

def augment (M : Matrix (Fin m) (Fin m) ℝ) : Matrix ι ι ℝ :=
  Matrix.of (Fin.cons (Fin.cons (1:ℝ) (fun _ => 0)) (fun i => Fin.cons (0:ℝ) (M i)))

lemma augment_det (M : Matrix (Fin m) (Fin m) ℝ) : (augment M).det = M.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  · have he : (augment M).submatrix Fin.succ (Fin.succAbove (0 : ι)) = M := by
      ext i j; simp [augment]
    rw [he]; simp [augment]
  · intro j _ hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp [augment]
  · intro h; exact (h (mem_univ _)).elim

def pyramid (L : Change m) : Matrix ι ι ℝ := Matrix.of fun i => Fin.cons (1:ℝ) (shape L i).ofLp

def sectionGram (L : Change m) : Matrix ι ι ℝ := Matrix.of fun i j =>
  1 + ⟪shape L i,shape L j⟫

lemma pyramid_gram (L : Change m) : pyramid L * (pyramid L)ᵀ = sectionGram L := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [pyramid,sectionGram,transpose_apply,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,one_mul,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  exact congrArg (fun x => 1+x) (sum_congr rfl fun k _ => mul_comm _ _)

lemma pyramid_scale (L : Change m) :
    (pyramid L).det = (pyramid (LinearEquiv.refl ℝ (V m))).det * LinearMap.det L.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let M := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  let E := LinearEquiv.refl ℝ (V m)
  have hr (z : V m) : (⇑(b.toBasis.repr z)) = z.ofLp := by
    funext i; exact b.coe_toBasis_repr_apply z i
  have hm (x : V m) : M *ᵥ x.ofLp = (L x).ofLp := by
    have h := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis L.toLinearMap x
    rw [hr,hr] at h; exact h
  have he : pyramid E * (augment M)ᵀ = pyramid L := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [pyramid,augment]
    | succ j =>
      simp only [pyramid,augment,transpose_apply,Matrix.of_apply,Fin.cons_succ,Fin.cons_zero,
        one_mul,zero_add,shape,E,LinearEquiv.refl_apply]
      have h := congrFun (hm (w i)) j
      exact (sum_congr rfl fun k _ => mul_comm _ _).trans h
  rw [← he,Matrix.det_mul,Matrix.det_transpose,augment_det]
  unfold M; rw [LinearMap.det_toMatrix]

lemma sectionGram_det (L : Change m) :
    (sectionGram L).det = (pyramid (LinearEquiv.refl ℝ (V m))).det^2 * |LinearMap.det L.toLinearMap|^2 := by
  rw [← pyramid_gram,Matrix.det_mul,Matrix.det_transpose,pyramid_scale,sq_abs]; ring

lemma section_volume_strict {L M : Change m} (h : (sectionGram M).det < (sectionGram L).det) :
    volume.real (simplex (shape (opposite L))) < volume.real (simplex (shape (opposite M))) := by
  rw [sectionGram_det,sectionGram_det] at h
  have h₁ : |LinearMap.det M.toLinearMap| < |LinearMap.det L.toLinearMap| := by
    by_contra! hn
    exact h.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hn 2) (sq_nonneg _))
  have h₂ : volume.real (simplex (shape M)) < volume.real (simplex (shape L)) := by
    rw [shape_volume,shape_volume]; exact mul_lt_mul_of_pos_right h₁ (model_positive m)
  by_contra! hn
  have h₃ := (mul_lt_mul_of_pos_right h₂ (shape_positive (opposite M))).trans_le
    (mul_le_mul_of_nonneg_left hn (shape_positive L).le)
  rw [polar_volume_product,polar_volume_product] at h₃
  exact lt_irrefl _ h₃

end PachSelection.PolarComparison

module

public import FaceCutFrame

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset Matrix Spherical Orthant Real MeasureTheory

variable {ι : Type}

def radius3 (x : ThreeVec) := √(x ⬝ᵥ x)

def angularPart (I : Finset ι) (r : ι → ThreeVec) (k : Fin 3) (x : ThreeVec) :=
  mask I r x * (x k/radius3 x)

/-- The unnormalized angular centroid in three dimensions. The independent
Gaussian gives uniform direction; the positive cone is left unnormalized
because only signs of pairings with this centroid matter. -/
def cutCentroid (I : Finset ι) (r : ι → ThreeVec) : ThreeVec := fun k =>
  ∫ x, angularPart I r k x ∂iid (Fin 3)

lemma radius_coord (x : ThreeVec) (k : Fin 3) : |x k| ≤ radius3 x := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sq]
  exact single_le_sum (f := fun i => x i*x i) (fun i _ => mul_self_nonneg _) (mem_univ k)

lemma angular_integrable (I : Finset ι) (r : ι → ThreeVec) (k : Fin 3) :
    Integrable (angularPart I r k) (iid (Fin 3)) := by
  have hm : Measurable (angularPart I r k) := by
    unfold angularPart
    exact (mask_measurable _ _).mul (by unfold radius3 dotProduct; fun_prop)
  apply (mask_integrable I r).mono hm.aestronglyMeasurable
  filter_upwards with x
  rw [angularPart,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0 ≤ radius3 x from sqrt_nonneg _)]
  rcases (show 0 ≤ radius3 x from sqrt_nonneg _).eq_or_lt with h|h
  · rw [← h,div_zero]; exact zero_le_one
  exact (div_le_one h).mpr (radius_coord x k)

lemma centroid_pair (I : Finset ι) (r : ι → ThreeVec) (v : ThreeVec) :
    v ⬝ᵥ cutCentroid I r = ∫ x, ∑ k, v k*angularPart I r k x ∂iid (Fin 3) := by
  rw [integral_finsetSum _ (fun k _ => (angular_integrable I r k).const_mul (v k))]
  exact sum_congr rfl fun k _ => (integral_const_mul (v k) (angularPart I r k)).symm

lemma pair_integrand (I : Finset ι) (r : ι → ThreeVec) (v x : ThreeVec) :
    (∑ k, v k*angularPart I r k x) = mask I r x * ((v ⬝ᵥ x)/radius3 x) := by
  rw [dotProduct,sum_div,mul_sum]
  exact sum_congr rfl fun k _ => by unfold angularPart; ring

lemma centroid_positive (I : Finset ι) (r : ι → ThreeVec)
    (hs : ∃ x, ∀ i ∈ I, 0 < r i ⬝ᵥ x) (i : ι) (hi : i ∈ I) : 0 < r i ⬝ᵥ cutCentroid I r := by
  let C : Set ThreeVec := {x | ∀ j ∈ I, 0 < r j ⬝ᵥ x}
  have ho : IsOpen C := by
    have he : C = {x | ∀ j : ↥I, 0 < r j.val ⬝ᵥ x} := by ext; simp [C]
    rw [he]; exact positive_region (fun j : ↥I => r j.val)
  have hm : 0 < iid (Fin 3) C := iid_full_support ho hs
  let f (x : ThreeVec) := ∑ k, r i k*angularPart I r k x
  have hpos (x : ThreeVec) (hx : x ∈ C) : 0 < f x := by
    have h : mask I r x = 1 := prod_eq_one fun j hj => ite_eq_left (hx j hj)
    have hp : 0 < radius3 x := by
      apply Real.sqrt_pos.mpr
      apply lt_of_le_of_ne (sum_nonneg fun k _ => mul_self_nonneg (x k))
      intro he
      have hz : x = 0 := dotProduct_self_eq_zero.mp he.symm
      have hp := hx i hi
      rw [hz,dotProduct_zero] at hp
      exact lt_irrefl _ hp
    unfold f; rw [pair_integrand,h,one_mul]
    exact div_pos (hx i hi) hp
  have hf : Integrable f (iid (Fin 3)) := integrable_finsetSum _ fun k _ =>
    (angular_integrable I r k).const_mul (r i k)
  have hn (x : ThreeVec) : 0 ≤ f x := by
    by_cases hx : x ∈ C
    · exact (hpos x hx).le
    change ¬∀ j ∈ I, 0 < r j ⬝ᵥ x at hx
    push Not at hx
    obtain ⟨j,hj,hj'⟩ := hx
    have h : mask I r x = 0 := prod_eq_zero hj (ite_eq_right hj'.not_gt)
    unfold f; rw [pair_integrand,h,zero_mul]
  rw [centroid_pair]
  exact (integral_pos_iff_support_of_nonneg hn hf).mpr (hm.trans_le
    (measure_mono fun x hx => (hpos x hx).ne'))

end PachSelection.FacetSimplex

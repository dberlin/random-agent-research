module

public import FaceProjectedRows
public import FaceProjectedArc

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Real Finset Orthant.Needle
variable {ι : Type} [Fintype ι] {X : ι → ι → ℝ} {σ : ℝ}

def remainder (X : ι → ι → ℝ) (σ : ℝ) (i j : ι) := arcsin (X i j/σ)-X i j/σ

lemma spectral.entry (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (i j : ι) :
    |X i j/σ| ≤ 1 := by
  rw [abs_div,abs_of_pos hσ,div_le_one hσ]
  apply le_of_sq_le_sq _ hσ.le
  rw [sq_abs]
  exact (single_le_sum (f := fun j => X i j^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans (h.row hs hσ i)

lemma spectral.remainder_row (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (i : ι) :
    (∑ j, |remainder X σ i j|) ≤ π/2-1 := by
  have he (j : ι) := abs_le.mp (h.entry hs hσ i j)
  refine (sum_le_sum (s := univ) fun j _ => arc_remainder (he j).1 (he j).2).trans ?_
  rw [← mul_sum]
  apply mul_le_of_le_one_right (by linarith only [pi_gt_three])
  simp only [div_pow,← Finset.sum_div]
  exact (div_le_one (sq_pos_of_pos hσ)).mpr (h.row hs hσ i)

lemma spectral.remainder_bound (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (v : ι → ℝ) :
    bilinear (remainder X σ) v v ≤ (π/2-1)*squareNorm v :=
  absolute_row_bound (fun i j => by unfold remainder; rw [hs i j]) (h.remainder_row hs hσ) v

variable [DecidableEq ι]

def corr (X : ι → ι → ℝ) (σ : ℝ) (i j : ι) := (if i = j then (1:ℝ) else 0)+X i j/σ

def kernel (X : ι → ι → ℝ) (σ : ℝ) (i j : ι) := 2/π*arcsin (corr X σ i j)

lemma bilinear_split (X : ι → ι → ℝ) (σ : ℝ) (v : ι → ℝ) :
    bilinear (corr X σ) v v = squareNorm v + bilinear X v v/σ := by
  rw [bilinear,squareNorm,bilinear,Finset.sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : v i^2 = ∑ j, if i = j then v i^2 else 0 := by simp
  rw [he,Finset.sum_div,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold corr; split_ifs with h <;> first | subst j; ring | ring

lemma spectral.corr_psd (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) :
    (Matrix.of (corr X σ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => ?_) fun v => ?_
  · simp [corr,hs i j,eq_comm (a := i) (b := j)]
  rw [star_trivial]
  have he : v ⬝ᵥ (Matrix.of (corr X σ)).mulVec v = bilinear (corr X σ) v v := by
    simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,bilinear,mul_sum,mul_assoc]
  rw [he,bilinear_split]
  have hb : -squareNorm v ≤ bilinear X v v/σ := by
    rw [le_div_iff₀ hσ,neg_mul,mul_comm]
    exact (abs_le.mp (h v)).1
  linarith only [hb]

lemma spectral.kernel_bound (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hσ : 0 < σ) (v : ι → ℝ) : bilinear (kernel X σ) v v ≤ 2*squareNorm v := by
  have he : (π/2)*bilinear (kernel X σ) v v =
      (π/2)*squareNorm v + bilinear X v v/σ + bilinear (remainder X σ) v v := by
    rw [bilinear,bilinear,bilinear,squareNorm,mul_sum,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he₀ : π/2*v i^2 = ∑ j, if i = j then π/2*v i^2 else 0 := by simp
    rw [he₀,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [kernel,corr,remainder,hd,ite_true,zero_div,add_zero,arcsin_one,arcsin_zero]
      field_simp; ring
    simp only [kernel,corr,remainder,ite_eq_right hij,zero_add]
    field_simp; ring
  have hu : bilinear X v v/σ ≤ squareNorm v := by
    rw [div_le_iff₀ hσ,mul_comm]; exact (abs_le.mp (h v)).2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < π/2)
  linarith only [he,hu,h.remainder_bound hs hσ v]

end PachSelection.GramLift.Rounding

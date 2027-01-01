module

public import FaceRoundProjection

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] {X : ι → ι → ℝ} {σ : ℝ}

def spectral (X : ι → ι → ℝ) (σ : ℝ) := ∀ v, |bilinear X v v| ≤ σ*(∑ i, v i^2)

def squareNorm (v : ι → ℝ) := ∑ i, v i^2

def act (X : ι → ι → ℝ) (v : ι → ℝ) (i : ι) := ∑ j, X i j*v j

lemma pair_shift (hs : ∀ i j, X i j = X j i) (x y : ι → ℝ) :
    bilinear X (x+y) (x+y) = bilinear X x x + 2*bilinear X x y + bilinear X y y := by
  rw [bilinear_add,bilinear_symm hs x,bilinear_symm hs y,bilinear_add,bilinear_add,bilinear_symm hs y x]
  ring

lemma spectral.pair (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (x y : ι → ℝ) :
    2*bilinear X x y ≤ σ*(squareNorm x+squareNorm y) := by
  have h₁ := (abs_le.mp (h (x+y))).2
  have h₂ := (abs_le.mp (h (x-y))).1
  rw [pair_shift hs] at h₁
  rw [bilinear_sub,bilinear_symm hs x,bilinear_symm hs y,bilinear_sub,bilinear_sub,bilinear_symm hs y x] at h₂
  have he : (∑ i, (x+y) i^2)+(∑ i, (x-y) i^2) = 2*(squareNorm x+squareNorm y) := by
    rw [squareNorm,squareNorm,← sum_add_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.add_apply,Pi.sub_apply]; ring
  linarith only [h₁,h₂,congrArg (σ * ·) he]

lemma spectral.action (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (x : ι → ℝ) :
    squareNorm (act X x) ≤ σ^2*squareNorm x := by
  have hh := h.pair hs (act X x) (σ • x)
  have he : bilinear X (act X x) (σ • x) = σ*squareNorm (act X x) := by
    rw [bilinear_symm hs,bilinear_scale,bilinear_symm hs x]
    apply congrArg (σ * ·)
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_assoc,← mul_sum,sq,act]
  have ht : squareNorm (σ • x) = σ^2*squareNorm x := by
    simp only [squareNorm,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  rw [he,ht] at hh
  apply le_of_mul_le_mul_left _ hσ
  linarith only [hh]

lemma spectral.row (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (i : ι) :
    (∑ j, X i j^2) ≤ σ^2 := by
  classical
  have hh := h.action hs hσ (oneAt i)
  have he : act X (oneAt i) = X i := by
    funext j
    simp [act,oneAt,mul_ite,hs j i]
  have ht : squareNorm (oneAt i) = 1 := by simp [squareNorm,oneAt,ite_pow]
  rw [he,ht,mul_one] at hh
  exact hh

lemma absolute_row_bound (hs : ∀ i j, X i j = X j i) (h : ∀ i, (∑ j, |X i j|) ≤ σ) (v : ι → ℝ) :
    bilinear X v v ≤ σ*squareNorm v := by
  have he (i j : ι) : 2*(v i*X i j*v j) ≤ |X i j| * v i^2 + |X i j| * v j^2 := by
    have ht := le_abs_self (v i*X i j*v j)
    rw [abs_mul,abs_mul] at ht
    have hu := mul_nonneg (abs_nonneg (X i j)) (sq_nonneg (|v i| - |v j|))
    rw [sub_sq,sq_abs,sq_abs] at hu
    linarith only [ht,hu]
  have ha := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  have hb : (∑ i, ∑ j, |X i j| * v j^2) = ∑ i, ∑ j, |X i j| * v i^2 := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have hc : (∑ i, ∑ j, |X i j| * v i^2) ≤ σ*squareNorm v := by
    rw [squareNorm,mul_sum]
    exact sum_le_sum fun i _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  simp only [sum_add_distrib,← mul_sum] at ha
  rw [hb] at ha
  unfold bilinear; linarith only [ha,hc]

end PachSelection.GramLift.Rounding

module

public import FaceProjectedRows

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [Fintype ι] [Nonempty ι] {X : ι → ι → ℝ} {σ : ℝ}

def ones (ι : Type) := fun _ : ι => (1:ℝ)
def avg (x : ι → ℝ) := (∑ i, x i)/(Fintype.card ι:ℝ)
def center (x : ι → ℝ) := x-avg x • ones ι
def correction (X : ι → ι → ℝ) := (2:ℝ) • act X (ones ι)-avg (act X (ones ι)) • ones ι

lemma avg_card (x : ι → ℝ) : avg x*(Fintype.card ι:ℝ) = ∑ i, x i := div_mul_cancel₀ _ (by positivity)

lemma center_sum (x : ι → ℝ) : (∑ i, center x i) = 0 := by
  simp only [center,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ones,mul_one,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_comm _ (avg x),avg_card,sub_self]

lemma center_bound {x : ι → ℝ} (h : ∀ i, x i = 1 ∨ x i = -1) (i : ι) : |center x i| ≤ 2 := by
  have hb (j : ι) : |x j| = 1 := by rcases h j with hj|hj <;> simp [hj]
  have hm : |avg x| ≤ 1 := by
    have hc : |(Fintype.card ι:ℝ)| = (Fintype.card ι:ℝ) := abs_of_nonneg (by positivity)
    rw [avg,abs_div,hc,div_le_one (by positivity)]
    exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [hb])
  change |x i-avg x*1| ≤ 2
  rw [mul_one]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [hb,abs_neg]; linarith only [hm])

lemma correction_size (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) :
    squareNorm (correction X) ≤ 4*σ^2*(Fintype.card ι:ℝ) := by
  let d := act X (ones ι)
  have hh : squareNorm (correction X) = 4*squareNorm d-3*(Fintype.card ι:ℝ)*(avg d)^2 := by
    have he (i : ι) : correction X i ^2 = 4*(d i)^2-4*avg d*d i+(avg d)^2 := by
      change (2*d i-avg d*1)^2 = _
      ring
    simp only [squareNorm,he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ]
    linarith only [congrArg (fun x => x*avg d) (avg_card d)]
  have ht : squareNorm d ≤ σ^2*(Fintype.card ι:ℝ) := by
    simpa [d,squareNorm,ones] using h.action hs hσ (ones ι)
  linarith only [hh,ht,mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _) (sq_nonneg (avg d))]

omit [Nonempty ι] in
lemma pair_unit (X : ι → ι → ℝ) (v : ι → ℝ) : bilinear X v (ones ι) = v ⬝ᵥ act X (ones ι) := by
  simp only [bilinear,dotProduct,act,mul_sum,mul_assoc]

lemma center_energy (hs : ∀ i j, X i j = X j i) (v : ι → ℝ) :
    bilinear X v v = bilinear X (center v) (center v)+avg v*(v ⬝ᵥ correction X) := by
  let d := act X (ones ι)
  have he : bilinear X (ones ι) (ones ι) = avg d*Fintype.card ι := by
    rw [avg_card,pair_unit]; simp [dotProduct,ones,d]
  have hv : v ⬝ᵥ ones ι = avg v*Fintype.card ι := by rw [avg_card]; simp [dotProduct,ones]
  rw [center,bilinear_sub,bilinear_symm hs v (v-_),bilinear_symm hs (_ • _) (v-_),
    bilinear_sub,bilinear_sub,bilinear_scale,bilinear_scale,bilinear_symm hs v (_ • _),
    bilinear_scale,bilinear_symm hs (ones ι) v,bilinear_symm hs (ones ι) (_ • _),bilinear_scale,he,
    pair_unit,correction,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,hv]
  unfold d; ring

lemma centered_test (hs : ∀ i j, X i j = X j i) (hσ : 0 < σ) (v : ι → ℝ) :
    (Fintype.card ι:ℝ)*bilinear X v v-σ*(v ⬝ᵥ ones ι)^2-(v ⬝ᵥ correction X)^2/(4*σ) ≤
      (Fintype.card ι:ℝ)*bilinear X (center v) (center v) := by
  have he : v ⬝ᵥ ones ι = avg v*Fintype.card ι := by rw [avg_card]; simp [dotProduct,ones]
  rw [center_energy hs v]
  have h := sq_nonneg (2*σ*(v ⬝ᵥ ones ι)-v ⬝ᵥ correction X)
  rw [he] at h ⊢
  field_simp
  linarith only [h]

end PachSelection.GramLift.Rounding

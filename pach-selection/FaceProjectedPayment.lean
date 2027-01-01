module

public import FaceProjectedCenter
public import FaceProjectedExpectation

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Real Finset
variable {ι : Type} [Fintype ι] {X : ι → ι → ℝ} {σ : ℝ}

/-- Young's inequality for the centered rank-two correction is applied
before integration. Its cost can then be read directly from the sign law. -/
def testMatrix (X : ι → ι → ℝ) (σ : ℝ) (i j : ι) :=
  (Fintype.card ι:ℝ)*X i j-σ*(ones ι i*ones ι j)-(correction X i*correction X j)/(4*σ)

lemma test_identity (X : ι → ι → ℝ) (σ : ℝ) (K : ι → ι → ℝ) :
    (∑ i, ∑ j, testMatrix X σ i j*K i j) = (Fintype.card ι:ℝ)*(∑ i, ∑ j, X i j*K i j)-
      σ*bilinear K (ones ι) (ones ι)-bilinear K (correction X) (correction X)/(4*σ) := by
  simp only [bilinear,mul_sum,Finset.sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold testMatrix; ring

lemma test_vector (X : ι → ι → ℝ) (σ : ℝ) (v : ι → ℝ) :
    bilinear (testMatrix X σ) v v = (Fintype.card ι:ℝ)*bilinear X v v-
      σ*(v ⬝ᵥ ones ι)^2-(v ⬝ᵥ correction X)^2/(4*σ) := by
  simp only [dotProduct,sq,Finset.sum_mul_sum]
  simp only [bilinear,mul_sum,Finset.sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold testMatrix; ring

theorem projected_payment [Nonempty ι] (h : spectral X σ) (hs : ∀ i j, X i j = X j i)
    (hd : ∀ i, X i i = 0) (hσ : 0 < σ) {b : ℝ}
    (hb : ∀ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) → bilinear X (center v) (center v) ≤ b) :
    2*(∑ i, ∑ j, X i j^2) ≤ σ*π*(b+4*σ) := by
  classical
  let N := (Fintype.card ι:ℝ)
  have hN : 0 < N := by unfold N; positivity
  have ht := h.test hs hd hσ (testMatrix X σ) (b := N*b) (by
    intro v hv
    rw [test_vector]
    exact (centered_test hs hσ v).trans (mul_le_mul_of_nonneg_left (hb v hv) hN.le))
  rw [test_identity] at ht
  have hu : bilinear (kernel X σ) (ones ι) (ones ι) ≤ 2*N := by
    simpa [squareNorm,ones,N] using h.kernel_bound hs hd hσ (ones ι)
  have hw : bilinear (kernel X σ) (correction X) (correction X)/(4*σ) ≤ 2*σ*N := by
    rw [div_le_iff₀ (by positivity)]
    refine (h.kernel_bound hs hd hσ _).trans ?_
    unfold N
    linarith only [correction_size h hs hσ]
  refine (h.payment hs hd hσ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply le_of_mul_le_mul_left _ hN
  unfold N at *
  linarith only [ht,hw,mul_le_mul_of_nonneg_left hu hσ.le]

end PachSelection.GramLift.Rounding

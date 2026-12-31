module

public import TensorUniform

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset Real
open scoped Classical
variable {G : ℕ} {I : Fin G → Type} [∀ g, Fintype (I g)] {d B : ℝ}

lemma nonnegative {w : ∀ g, I g → ℝ} {D : Fin G → ℕ}
    {A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ} (hd : 0 < d) (h : Works d w D B A) :
    0 ≤ B := by
  have e := (h (fun _ => 0) (fun _ _ => by simp [evalMulti])
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)).1
  rw [← mul_le_mul_iff_left₀ hd,zero_mul]
  simpa [tensorApply,wdeg] using e

lemma price_to_log {K : ℝ} (hk : 1 ≤ K) (hB : 0 ≤ B)
    (h : K ≤ (2:ℝ)^(27:ℕ)*(B+1)*(2:ℝ)^B) : log (2*K) ≤ 28 + 2*B := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  have e := log_le_log hp h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_rpow (by norm_num)] at e
  have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [log_mul (by norm_num) hp.ne']
  norm_num at e
  linarith only [e,l,mul_le_mul_of_nonneg_left l hB,log_le_sub_one_of_pos (by positivity : 0 < B+1)]

lemma lower (hd : 0 < d) (w : ∀ g, I g → ℝ)
    (hw : ∀ g i, d*(2:ℝ)⁻¹^(g.val+1) < w g i ∧ w g i ≤ d*(2:ℝ)⁻¹^g.val)
    (D : Fin G → ℕ) (hD : ∀ g, D g ≤ Fintype.card (I g) ∧ D g ≤ 2^(g.val+1))
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ) (h : Works d w D B A) :
    log (2*envelope D) ≤ 28+2*B := by
  apply price_to_log (envelope_one D) (nonnegative hd h)
  simpa only [envelope,WeightedRounding.decay,one_div] using filterLower hd w hw D hD A h

/-- For every admissible family with sufficiently large envelope, one
    family works at the upper price and every family pays the lower price. -/
theorem matching (hd : 0 < d) (w : ∀ g, I g → ℝ)
    (hw : ∀ g i, d*(2:ℝ)⁻¹^(g.val+1) < w g i ∧ w g i ≤ d*(2:ℝ)⁻¹^g.val)
    (D : Fin G → ℕ) (hD : ∀ g, D g ≤ Fintype.card (I g) ∧ D g ≤ 2^(g.val+1))
    (large : 56 ≤ log (2*envelope D)) :
    (∃ A, Works d w D (constantFactor * log (2*envelope D)) A) ∧
    (∀ b A, Works d w D b A → log (2*envelope D)/4 ≤ b) := by
  refine ⟨uniform hd w hw D,fun b A h => ?_⟩
  linarith only [large,lower hd w hw D hD A h]

end PartialComposition.TensorUpper

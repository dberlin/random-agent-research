module

public import FaceProjectedKernel

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Real Finset MeasureTheory Orthant Spherical Spherical.Arc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → ι → ℝ} {σ : ℝ}

lemma spectral.test (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hσ : 0 < σ) (Y : ι → ι → ℝ) {b : ℝ}
    (hb : ∀ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) → bilinear Y s s ≤ b) :
    (∑ i, ∑ j, Y i j * kernel X σ i j) ≤ b := by
  have _ : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance
  obtain ⟨w,hw,he⟩ := realize_signs (h.corr_psd hs hσ) (fun i => by simp [corr,hd])
  let f (i j : ι) (x : ι → ℝ) := Y i j * (spin (w i) x * spin (w j) x)
  have hi (i j : ι) : Integrable (f i j) (iid ι) := (spin_integrable (hw i) (hw j)).const_mul _
  have hi' (i : ι) : Integrable (fun x => ∑ j, f i j x) (iid ι) :=
    integrable_finsetSum _ fun j _ => hi i j
  have hi'' : Integrable (fun x => ∑ i, ∑ j, f i j x) (iid ι) := integrable_finsetSum _ fun i _ => hi' i
  have h₁ (x : ι → ℝ) : (∑ i, ∑ j, f i j x) ≤ b := by
    refine le_trans (le_of_eq ?_) (hb (fun i => spin (w i) x) (fun i => by unfold spin; split <;> simp))
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f; ring
  have h₂ := integral_mono hi'' (integrable_const b) h₁
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi' i)] at h₂
  refine le_trans (le_of_eq ?_) h₂
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul]
  congr 1
  have hh := spin_correlation (hw i) (hw j)
  rw [he,Matrix.of_apply] at hh
  rw [kernel,div_mul_eq_mul_div,div_eq_iff pi_pos.ne',mul_comm _ π]
  exact hh.symm

lemma spectral.payment (h : spectral X σ) (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hσ : 0 < σ) : 2*(∑ i, ∑ j, X i j^2) ≤ σ*π*(∑ i, ∑ j, X i j*kernel X σ i j) := by
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · subst j; simp [hd]
  have he := abs_le.mp (h.entry hs hσ i j)
  have hx := arcsin_payment he.1 he.2
  rw [kernel,corr,ite_eq_right e,zero_add]
  refine le_trans ?_ (le_of_eq (show 2*σ^2*(X i j/σ*arcsin (X i j/σ)) = _ by field_simp))
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*σ^2))

end PachSelection.GramLift.Rounding

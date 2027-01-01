module

public import FaceSectionInputs

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Real Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

lemma det_frobenius (h : A.PosDef) (hd : ∀ i, A i i = 1)
    (hl : ∀ v : ι → ℝ, 0.998*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    -(∑ i, ∑ j, (A i j-(1 : Matrix ι ι ℝ) i j)^2) ≤ log A.det := by
  have hh : (1 : Matrix ι ι ℝ).IsHermitian := by rw [IsHermitian,conjTranspose_one]
  have he (v : ι → ℝ) : 0.998*(v ⬝ᵥ v) ≤ v ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ v := by
    rw [one_mulVec]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)
  have ht := log_det_support h.isHermitian hh (by norm_num : (0:ℝ) < 0.998) hl he
    (Matrix.one_mul (1 : Matrix ι ι ℝ))
  have hz : (A-1).trace = 0 := by simp [trace,hd]
  rw [transpose_one,Matrix.mul_one,hz,det_one,log_one] at ht
  have hp : 0 ≤ ∑ i, ∑ j, (A i j-(1 : Matrix ι ι ℝ) i j)^2 := by positivity
  rw [zero_sub,sub_zero] at ht
  refine le_trans (neg_le_neg ?_) ht
  exact div_le_self hp (by norm_num)

theorem variable_trial [Nonempty ι] {A₀ : Matrix ι ι ℝ} (h : A.PosDef) (hd : ∀ i, A i i = 1)
    (hl : ∀ v : ι → ℝ, 0.998*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (h₀ : A₀.PosDef) (hd₀ : ∀ i, A₀ i i = 1) {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (he : (1:ι → ℝ) ⬝ᵥ A₀ *ᵥ (1:ι → ℝ) = (Fintype.card ι:ℝ)*r)
    (hg : (∑ i, ∑ j, (A i j-(1 : Matrix ι ι ℝ) i j)^2) < (Fintype.card ι:ℝ)*r-t ⬝ᵥ A *ᵥ t) :
    trial A₀ 1 < trial A t := by
  have hq : (0:ℝ) < Fintype.card ι := by positivity
  have hu (i : ι) : 1 ≤ (1 : ι → ℝ) i := le_rfl
  have hs := trial_pos h ht
  have hdet := det_frobenius h hd hl
  have hreg := Real.log_nonpos h₀.det_pos.le (det_unit h₀.posSemidef hd₀)
  have hb : 0 ≤ log (∏ i, t i^2) := by
    apply Real.log_nonneg
    simpa only [prod_const_one] using prod_le_prod₀ (s := univ) (f := fun _ : ι => (1:ℝ))
      (g := fun i => t i^2) (fun _ _ => zero_le_one) (fun i _ => one_le_pow₀ (ht i))
  have hh := tangent hq (energy_pos h ht) hr
  have hl' : (Fintype.card ι:ℝ)*r-t ⬝ᵥ A *ᵥ t ≤ ((Fintype.card ι:ℝ)*r-t ⬝ᵥ A *ᵥ t)/r :=
    (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (le_trans (by positivity) hg.le) hr')
  have hk : log (trial A₀ 1) < log (trial A t) := by
    rw [trial_log h₀ hu,trial_log h ht,he,mul_div_cancel_left₀ _ hq.ne']
    simp only [Pi.one_apply,one_pow,prod_const_one,Real.log_one]
    linarith only [hg,hdet,hh,hb,hreg,hl']
  exact lt_of_not_ge fun h' => hk.not_ge (Real.log_le_log hs h')

end PachSelection.GramLift

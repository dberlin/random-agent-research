module

public import PachRefineMomentTail

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Finset
variable {d : ℕ} {τ γ z : ℝ}

def clipped (τ γ z : ℝ) := max τ (min 1 (z/γ))

def deficit (τ γ z : ℝ) := -log (clipped τ γ z)

lemma clipped_pos (tp : 0 < τ) (γ z : ℝ) : 0 < clipped τ γ z := tp.trans_le (le_max_left _ _)

lemma deficit_bounds (tp : 0 < τ) (tu : τ ≤ 1) (γ z : ℝ) :
    0 ≤ deficit τ γ z ∧ deficit τ γ z ≤ -log τ := by
  have upper : clipped τ γ z ≤ 1 := max_le tu (min_le_left _ _)
  exact ⟨neg_nonneg.mpr (log_nonpos (clipped_pos tp _ _).le upper),
    neg_le_neg (log_le_log tp (le_max_left _ _))⟩

lemma deficit_large (tu : τ ≤ 1) (gp : 0 < γ) (big : γ ≤ z) : deficit τ γ z = 0 := by
  rw [deficit,clipped,min_eq_left ((one_le_div gp).mpr big),max_eq_right tu,log_one,neg_zero]

lemma deficit_small (gp : 0 < γ) (zp : 0 < z) (small : z ≤ γ) (τ : ℝ) :
    deficit τ γ z ≤ log γ-log z := by
  have le : z/γ ≤ clipped τ γ z := by rw [clipped,min_eq_right ((div_le_one gp).mpr small)]; exact le_max_right _ _
  have h := log_le_log (div_pos zp gp) le
  rw [log_div zp.ne' gp.ne'] at h
  unfold deficit
  linarith only [h]

lemma test_one {T H : ℝ} (hn : 0 ≤ H) (zl : 0 ≤ z) (gp : 0 < γ) (tp : 0 < τ)
    (unit : T ≤ 1) (smooth : T ≤ H+2*τ) : clipped τ γ z*T ≤ z/γ*H+2*τ := by
  rcases le_total (min 1 (z/γ)) τ with low | high
  · rw [clipped,max_eq_left low]
    linarith only [mul_le_mul_of_nonneg_left unit tp.le,tp,mul_nonneg (div_nonneg zl gp.le) hn]
  rw [clipped,max_eq_right high]
  have pos := tp.le.trans high
  exact (mul_le_mul_of_nonneg_left smooth pos).trans (by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hn)
      (mul_le_of_le_one_left (by positivity) (min_le_left _ _)))

lemma test_log (hd : 0 < d) (tp : 0 < τ) {z T : Vec d} (pos : ∀ i, 0 < T i)
    (price : ∑ i, clipped τ γ (z i)*T i ≤ (d:ℝ)*(4*τ)) :
    (∑ i, log (T i)) ≤ d*log (4*τ)+∑ i, deficit τ γ (z i) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have pos' i := mul_pos (clipped_pos tp γ (z i)) (pos i)
  have sum : ∑ _i : Fin d, (d:ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ dp.ne']
  have cap : ∑ i, (d:ℝ)⁻¹*(clipped τ γ (z i)*T i) ≤ 4*τ := by
    rw [← Finset.mul_sum,inv_mul_le_iff₀ dp]
    exact price
  have h := weighted_log (fun _ => (inv_pos.mpr dp).le) sum pos' cap
  rw [← Finset.mul_sum,inv_mul_le_iff₀ dp] at h
  simp_rw [fun i => log_mul (clipped_pos tp γ (z i)).ne' (pos i).ne'] at h
  rw [sum_add_distrib] at h
  unfold deficit
  rw [sum_neg_distrib]
  linarith only [h]

end PachSelection.Refine

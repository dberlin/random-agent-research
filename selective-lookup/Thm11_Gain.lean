module

public import Thm11_Uniform
public import Thm11_Odd

/-! The logarithmic gain of the first forward bit. The natural-log error on
the doubled moment ratio is uniformly bounded by a constant plus B²/M in
the sparse range. For the remaining values of B, the all-positive table
alone suffices. -/

@[expose] public section
namespace SelectiveLookup.FirstBit
open Finset Real Moments
noncomputable section

private theorem sign_lower (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : ℕ) :
    1 / (2 : ℝ) ^ Fintype.card ι ≤ signMoment ι B := by
  classical
  have h0 : signMean (0 : Vec ι) = 1 := by
    have hm : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    simp [signMean, sgn_zero, hm]
  have h : 1 ≤ ∑ g : Vec ι, |signMean g| ^ B := by
    simpa [h0] using (single_le_sum (s := univ) (f := fun g : Vec ι => |signMean g| ^ B)
      (fun g _ => by positivity) (mem_univ 0))
  have hcard : (Fintype.card (Vec ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Vec, ZMod.card]
  rw [signMoment, hcard]
  exact div_le_div_of_nonneg_right h (by positivity)

private theorem moment_log (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : ℕ) :
    log (signMoment ι B) = log (raw ι B) - B * log (Fintype.card ι) - log (raw ι 0) := by
  classical
  have h0 : raw ι 0 = Fintype.card (Vec ι) := by simp [raw]
  have h : signMoment ι B = raw ι B / (Fintype.card ι : ℝ) ^ B / raw ι 0 := by
    rw [signMoment, h0, raw, sum_div (s := univ) (f := fun g : Vec ι => |total g| ^ B)]
    simp only [signMean, total, abs_div, Nat.abs_cast, div_pow]
  have h1 := raw_pos ι B
  rw [h, log_div (by positivity) (raw_pos ι 0).ne', log_div h1.ne' (by positivity), log_pow]

private theorem gain_small {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hl : √y / (4 * √3) ≤ z) (hu : z ≤ √(2 * y)) {B : ℕ} {D : ℝ}
    (h : |log y - 2 * log x - B * log 2| ≤ 7 + 2 * D) (hD : 0 ≤ D) :
    |Real.logb 2 (z / x) - (B : ℝ) / 2| ≤ 32 * (1 + D) := by
  have hz : 0 < z := lt_of_lt_of_le (by positivity) hl
  have l := log_le_log (by positivity) hl
  have u := log_le_log hz hu
  have h2 : 1 / 2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    linarith
  have ha : log (4 * √3) ≤ 7 := by
    have ht := log_le_sub_one_of_pos (show (0 : ℝ) < 4 * √3 by positivity)
    have h3 : √(3 : ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
    linarith
  rw [log_div (by positivity) (by positivity), log_sqrt hy.le] at l
  rw [log_sqrt (by positivity), log_mul (by norm_num) hy.ne'] at u
  rw [abs_le] at h
  rw [Real.logb, log_div hz.ne' hx.ne', abs_le]
  have hp : 0 < log 2 := by linarith
  have hu2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr h2)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_nonneg hD (sub_nonneg.mpr h2)]

/-- Uniform independent addresses, no private probes, no feedback. The
constant in the additive error does not depend on either cardinality. -/
theorem theorem11_uniform_gain (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (B : ℕ) :
    0 < optCorr (uniformLaw ι B) oddVec 0 0 ∧
    0 < optCorr (uniformLaw ι B) oddVec 1 0 ∧
    |Real.logb 2 (optCorr (uniformLaw ι B) oddVec 1 0 / optCorr (uniformLaw ι B) oddVec 0 0) -
      (B : ℝ) / 2| ≤ 32 * (1 + (B : ℝ) ^ 2 / Fintype.card ι) := by
  obtain ⟨hz,hl,hu⟩ := uniform_protocols (ι := ι) B
  have h0 := sign_lower ι B
  have h1 : 0 < signMoment ι B := lt_of_lt_of_le (by positivity) h0
  have h2 : 0 < signMoment ι (2 * B) := lt_of_lt_of_le (by positivity) (sign_lower ι _)
  rw [hz]
  refine ⟨h1, lt_of_lt_of_le (by positivity) hl, ?_⟩
  by_cases hs : 4 * B ≤ Fintype.card ι
  · apply gain_small h1 h2 hl hu _ (by positivity)
    rw [moment_log, moment_log]
    have hd := defect_bound ι B hs
    unfold defect at hd
    push_cast
    convert hd using 2 <;> ring
  · let z := optCorr (uniformLaw ι B) oddVec 1 0
    have hm : 0 < (Fintype.card ι : ℝ) := by positivity
    have hμ : ∀ e, 0 ≤ uniformLaw ι B e := fun _ => by unfold uniformLaw; positivity
    have hu1 := uniform_sum (ι := ι) B
    have hone : z ≤ 1 := by
      refine csSup_le ⟨_, .leaf (fun _ => 0), by simp [Proto.fwd], le_rfl, rfl⟩ ?_
      rintro _ ⟨P,_,_,rfl⟩
      exact corr_le_one _ hμ hu1 _ P
    have hz' : signMoment ι B ≤ z := by
      rw [← hz]
      refine csSup_le ⟨_, .leaf (fun _ => 0), le_rfl, le_rfl, rfl⟩ ?_
      rintro _ ⟨P,hf,hb,rfl⟩
      exact le_csSup (optCorr_bddAbove _ hμ hu1 oddVec 1 0) ⟨P, by omega, hb, rfl⟩
    have hlr : 1 ≤ z / signMoment ι B := (le_div_iff₀ h1).mpr (by simpa using hz')
    have hur : z / signMoment ι B ≤ 2 ^ Fintype.card ι := by
      rw [div_le_iff₀ h1, mul_comm]
      exact hone.trans ((div_le_iff₀ (by positivity)).mp h0)
    have hlog := log_le_log (by linarith : 0 < z / signMoment ι B) hur
    rw [log_pow] at hlog
    have hi : 0 < log 2 := log_pos (by norm_num)
    have hlo : 0 ≤ Real.logb 2 (z / signMoment ι B) := div_nonneg (log_nonneg hlr) hi.le
    have hup : Real.logb 2 (z / signMoment ι B) ≤ Fintype.card ι := (div_le_iff₀ hi).mpr hlog
    have hb : (Fintype.card ι : ℝ) ≤ 4 * B := by exact_mod_cast le_of_not_ge hs
    have hd : (B : ℝ) ≤ 4 * ((B : ℝ) ^ 2 / Fintype.card ι) := by
      rw [← mul_div_assoc, le_div_iff₀ hm]
      nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) B)]
    change |Real.logb 2 (z / signMoment ι B) - (B : ℝ) / 2| ≤ _
    rw [abs_le]
    constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) B)]

end
end SelectiveLookup.FirstBit

#print axioms SelectiveLookup.FirstBit.uniform_energy
#print axioms SelectiveLookup.FirstBit.uniform_protocols
#print axioms SelectiveLookup.FirstBit.theorem11_uniform_gain

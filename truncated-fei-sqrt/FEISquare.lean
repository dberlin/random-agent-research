module

public import FEIBudget
public import FEIConstants

/-! Theorem 2, with the constant and vanishing remainders. -/

@[expose] public section
namespace FEI
noncomputable section
open Real Finset
variable {n : ℕ}

theorem sqrt_nats (bb : BonamiBeckner) (f : Cube n → Bool) {M : ℝ} (hm : 0 ≤ M)
    (hcap : capped (spectrum f) M) :
    entropy (spectrum f) ≤ (√(2*M)+1) * influence (spectrum f) ∧
    (0 < M → entropy (spectrum f) ≤ (√(2*M)+1.8446 / √M) * influence (spectrum f)) := by
  have hi := influence_nonneg (law f)
  by_cases h : M ≤ 2
  · have he := elementary_cap (law f) hm hcap
    have hs : M ≤ √(2*M) := (le_sqrt hm (by positivity)).mpr (by nlinarith)
    constructor
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hi)
    intro hp
    have h1 : 1 ≤ 1.8446 / √M := by
      rw [le_div_iff₀ (by positivity : 0 < √M),one_mul]
      exact (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hi)
  obtain ⟨x,hx,hx',hc,hk,hu⟩ := large_constants (lt_of_not_ge h)
  have he := (entropy_envelope bb f hx hx' (by linarith : 0 < M) hcap hc hk).trans
    (mul_le_mul_of_nonneg_right hu hi)
  exact ⟨he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left _ _)) hi),
    fun _ => he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right _ _)) hi)⟩

def entropyBits (p : Spectrum n) : ℝ := entropy p / log 2

def capBits (p : Spectrum n) (M : ℝ) : Prop := ∀ S, 0 < p S → info (p S) / log 2 ≤ M

theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem convert_lead (M : ℝ) : √(2*(M*log 2)) / log 2 = √(2/log 2*M) := by
  conv_lhs => rhs; rw [← sqrt_sq log2_pos.le]
  rw [← sqrt_div' _ (sq_nonneg _)]
  congr 1
  field_simp [log2_pos.ne']

private theorem convert_remainder {M : ℝ} (hm : 0 < M) :
    1.8446 / √(M*log 2) / log 2 ≤ 3.20 / √M := by
  have hl := log2_pos
  have h1 : 0.8325 ≤ √(log 2) := (le_sqrt (by norm_num) hl.le).mpr (by linarith [log_two_gt_d9])
  have h2 : 1.8446 ≤ 3.20 * √(log 2) * log 2 := by
    have := mul_le_mul h1 log_two_gt_d9.le (by norm_num) (sqrt_nonneg _)
    linarith
  rw [sqrt_mul hm.le,div_le_iff₀ hl,div_le_iff₀ (by positivity : 0 < √M * √(log 2))]
  convert h2 using 1
  field_simp

/-- Both statements hold for every admissible cap, including caps strictly
larger than the maximum information on the support. -/
theorem sqrt_bits (bb : BonamiBeckner) (f : Cube n → Bool) {M : ℝ} (hm : 0 ≤ M)
    (hcap : capBits (spectrum f) M) :
    entropyBits (spectrum f) ≤ (√(2/log 2*M)+1/log 2) * influence (spectrum f) ∧
    (0 < M → entropyBits (spectrum f) ≤ (√(2/log 2*M)+3.20 / √M) * influence (spectrum f)) := by
  have hl := log2_pos
  obtain ⟨hu,hv⟩ := sqrt_nats bb f (mul_nonneg hm hl.le)
    (fun S hS => (div_le_iff₀ hl).mp (hcap S hS))
  constructor
  · have hb := div_le_div_of_nonneg_right hu hl.le
    rw [mul_div_right_comm,add_div,convert_lead] at hb
    exact hb
  intro hp
  have hb := div_le_div_of_nonneg_right (hv (mul_pos hp hl)) hl.le
  rw [mul_div_right_comm,add_div,convert_lead] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (convert_remainder hp))
    (influence_nonneg (law f)))

end
end FEI

#print axioms FEI.sqrt_nats
#print axioms FEI.sqrt_bits

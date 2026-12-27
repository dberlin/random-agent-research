module

public import FEISquare
public import FEITruncated
public import FEIParity
public import FEISparse

/-! The stated base-two bounds, directly at each upper cap. -/

@[expose] public section
namespace FEI
open Finset Real
noncomputable section
variable {n : ℕ}

private theorem half_bound (t : ℝ) :
    ((1+(1/2:ℝ))/(1-1/2)*log (1/(1/2))*(t-1)+2+2/((1-1/2)*exp 1))/log 2 ≤
      3*(t-1)+5.00835 := by
  have hl := log2_pos
  have he := exp_pos 1
  have h : 2 + 4 / exp 1 ≤ 5.00835 * log 2 := by
    have hb : 4 / exp 1 ≤ 4 / 2.7182818283 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) exp_one_gt_d9.le
    linarith [log_two_gt_d9]
  rw [show (1/(1/2) : ℝ) = 2 by norm_num, div_le_iff₀ hl,
    show (2:ℝ)/((1-1/2)*exp 1) = 4 / exp 1 by field_simp; ring]
  linarith

theorem truncated_parameter (bb : BonamiBeckner) (f : Cube n → Bool) {t δ : ℝ}
    (ht : 1 ≤ t) (hd : 0 < δ) (hd1 : δ < 1) :
    lowEntropy (spectrum f) t / log 2 ≤
      ((1+δ)/(1-δ)*(log (1/δ)/log 2)*(t-1)+2/log 2+2/((1-δ)*exp 1*log 2)) *
        influence (spectrum f) := by
  refine (div_le_div_of_nonneg_right (truncated bb f ht hd hd1) log2_pos.le).trans_eq ?_
  have h := sub_pos.mpr hd1
  have hl := log2_pos
  field_simp

theorem truncated_bits (bb : BonamiBeckner) (f : Cube n → Bool) {t : ℝ} (ht : 1 ≤ t) :
    lowEntropy (spectrum f) t / log 2 ≤ (3*(t-1)+5.00835) * influence (spectrum f) := by
  have h := div_le_div_of_nonneg_right (truncated bb f ht (by norm_num : (0:ℝ)<1/2)
    (by norm_num)) log2_pos.le
  rw [mul_div_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (half_bound t) (influence_nonneg (law f)))

theorem tail_bits (bb : BonamiBeckner) (f : Cube n → Bool) {t : ℝ} (ht : 1 ≤ t) :
    let p := spectrum f
    let B := (3*(t-1)+5.00835) * influence p
    let R := ∑ i, highMarginal p t i * (log (exp 1 / highMarginal p t i) / log 2)
    entropyBits p ≤ B + R ∧ B + R ≤ (3*t+2.00835)*influence p +
      highInfluence p t * (log (exp 1 * n / highInfluence p t) / log 2) := by
  obtain ⟨hu,hv⟩ := highTail bb f ht (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have h := div_le_div_of_nonneg_right hu log2_pos.le
  rw [add_div,mul_div_right_comm] at h
  have hi := mul_le_mul_of_nonneg_right (half_bound t) (influence_nonneg (law f))
  intro p B R
  have hr : R = (∑ i, highMarginal p t i * log (exp 1 / highMarginal p t i)) / log 2 := by
    simp only [R,← mul_div_assoc,sum_div]
  rw [hr]
  refine ⟨h.trans (add_le_add hi le_rfl),?_⟩
  rw [show 3*t+2.00835 = 3*(t-1)+5.00835 by ring,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (le_of_add_le_add_left hv) log2_pos.le)

/-- A granularity upper bound suffices; no minimality hypothesis. -/
def Granular (f : Cube n → Bool) (g : ℕ) : Prop :=
  ∀ S, ∃ z : ℤ, (2:ℝ)^g * coeff f S = (z:ℝ)

theorem granular_cap {f : Cube n → Bool} {g : ℕ} (hg : Granular f g) :
    capBits (spectrum f) (2*g) := by
  intro S hS
  obtain ⟨z,hz⟩ := hg S
  have hz' : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at hz
    have hc := (mul_eq_zero.mp hz).resolve_left (by positivity)
    simp [spectrum,hc] at hS
  have hl : 1 ≤ (z:ℝ)^2 := by
    rw [one_le_sq_iff_one_le_abs]
    have ha : 0 < |z| := abs_pos.mpr hz'
    exact_mod_cast (show (1:ℤ) ≤ |z| by omega)
  rw [← hz,mul_pow] at hl
  have he := log_nonneg hl
  change 0 ≤ log (((2:ℝ)^g)^2 * spectrum f S) at he
  rw [log_mul (by positivity) hS.ne',log_pow,log_pow] at he
  rw [div_le_iff₀ log2_pos,info]
  push_cast at he
  linarith

def GranularBounds (f : Cube n → Bool) (g : ℕ) : Prop :=
  entropyBits (spectrum f) ≤ (2/√(log 2)*√g+1/log 2)*influence (spectrum f) ∧
  (0 < g → entropyBits (spectrum f) ≤ (2/√(log 2)*√g+2.27/√g)*influence (spectrum f))

theorem granular (bb : BonamiBeckner) (f : Cube n → Bool) (g : ℕ) (hg : Granular f g) :
    GranularBounds f g := by
  have hl := log2_pos
  have hs : √(2/log 2*(2*g)) = 2/√(log 2)*√g := by
    rw [show 2/log 2*(2*g) = 2^2/log 2*g by ring,sqrt_mul (by positivity),
      sqrt_div (by norm_num),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨hu,hv⟩ := sqrt_bits bb f (by positivity : (0:ℝ) ≤ 2*g) (granular_cap hg)
  rw [hs] at hu hv
  refine ⟨hu,fun h => (hv (by positivity)).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (influence_nonneg (law f)))⟩
  have h2 : (1.41:ℝ) ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

theorem parity_bound (bb : BonamiBeckner) (t : ParityTree n) {D : ℕ} (hd : t.depth ≤ D) :
    GranularBounds t.eval (D-1) := granular bb _ _ (parity_granular t rfl hd)

theorem sparse_bound (bb : BonamiBeckner) (f : Cube n → Bool) (g : ℕ)
    (hs : (univ.filter fun S => coeff f S ≠ 0).card ≤ 2^(g+1)) : GranularBounds f g :=
  granular bb _ _ (sparse_granular g f hs)

theorem sparse_clog (bb : BonamiBeckner) (f : Cube n → Bool) {s : ℕ} (hs : 2 ≤ s)
    (hc : (univ.filter fun S => coeff f S ≠ 0).card ≤ s) :
    GranularBounds f (Nat.clog 2 s - 1) := by
  apply sparse_bound bb
  rw [Nat.sub_add_cancel (Nat.clog_pos (by decide : 1 < 2) hs)]
  exact hc.trans (Nat.le_pow_clog (by decide) s)

theorem singleton_entropy (f : Cube n → Bool)
    (hs : (univ.filter fun S => coeff f S ≠ 0).card = 1) : entropyBits (spectrum f) = 0 := by
  obtain ⟨T,hT⟩ := card_eq_one.mp hs
  have hz (S) (h : S ≠ T) : spectrum f S = 0 := by
    have h0 : coeff f S = 0 := by
      by_contra hn
      have hm : S ∈ univ.filter (fun U => coeff f U ≠ 0) := mem_filter.mpr ⟨mem_univ S,hn⟩
      rw [hT,mem_singleton] at hm
      exact h hm
    simp [spectrum,h0]
  have ht := (law f).2
  rw [sum_eq_single T (fun S _ => hz S) (by simp)] at ht
  unfold entropyBits entropy
  rw [sum_eq_single T _ (by simp)]
  · simp [ht,info]
  · intro S _ h; simp [hz S h]

theorem cap_decimal (M : ℝ) :
    √(2/log 2*M)+1/log 2 ≤ 1.6987*√M+1.4427 := by
  have hl := log2_pos
  have h : √(2/log 2) ≤ 1.6987 := by
    refine (sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hl).mpr ?_⟩)
    linarith [log_two_gt_d9]
  rw [sqrt_mul (by positivity : 0 ≤ 2/log 2)]
  exact add_le_add (mul_le_mul_of_nonneg_right h (sqrt_nonneg _))
    ((div_le_iff₀ hl).mpr (by linarith [log_two_gt_d9]))

theorem granular_decimal (g : ℕ) :
    2/√(log 2)*√g+1/log 2 ≤ 2.4023*√g+1.4427 := by
  have hl := log2_pos
  have h : (0.83255:ℝ) ≤ √(log 2) :=
    (le_sqrt (by norm_num) hl.le).mpr (by linarith [log_two_gt_d9])
  have he : 2/√(log 2) ≤ 2.4023 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_right he (sqrt_nonneg _))
    ((div_le_iff₀ hl).mpr (by linarith [log_two_gt_d9]))

end
end FEI

#print axioms FEI.truncated_bits
#print axioms FEI.tail_bits
#print axioms FEI.granular
#print axioms FEI.parity_bound
#print axioms FEI.sparse_bound

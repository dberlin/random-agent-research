module

public import FEISize
public import FEIGibbs
public import FEIEnvelope

/-! The cap is an upper bound, not necessarily the exact maximum. We do not
assume positive influence for the entropy estimate. -/

@[expose] public section
namespace FEI
open Finset Real
noncomputable section
variable {n : ℕ}

theorem influence_nonneg {p : Spectrum n} (hp : Law p) : 0 ≤ influence p := by
  rw [influence_size]
  exact sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp.1 S)

private theorem empty_cost {x : ℝ} (hx : 0 ≤ x) : x * info x ≤ 1 - x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr h)) hx
  rwa [log_inv,mul_sub,mul_inv_cancel₀ h.ne',mul_one] at hb

theorem elementary_cap {p : Spectrum n} (hp : Law p) {M : ℝ} (hm : 0 ≤ M)
    (hc : capped p M) : entropy p ≤ (1+M) * influence p := by
  let A := (univ : Finset (Finset (Fin n))).erase ∅
  have hsum : ∑ S ∈ A, p S = 1 - p ∅ := by
    apply eq_sub_of_add_eq
    rw [show A = univ.erase ∅ from rfl,sum_erase_add _ _ (mem_univ _),hp.2]
  have hmass : ∑ S ∈ A, p S ≤ influence p := by
    rw [influence_size]
    refine le_trans (sum_le_sum (s := A) (g := fun S => (S.card : ℝ) * p S) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (hp.1 S))
    intro S hS
    have hk : 1 ≤ (S.card : ℝ) := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
    exact le_mul_of_one_le_left (hp.1 S) hk
  have htail : ∑ S ∈ A, p S * info (p S) ≤ M * ∑ S ∈ A, p S := by
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    rcases (hp.1 S).eq_or_lt with h | h
    · simp [← h]
    rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hc S h) h.le
  have h0 := empty_cost (hp.1 ∅)
  rw [← hsum] at h0
  unfold entropy
  rw [← sum_erase_add _ _ (mem_univ ∅),add_mul,one_mul,add_comm (influence p)]
  exact add_le_add (htail.trans (mul_le_mul_of_nonneg_left hmass hm)) (h0.trans hmass)

theorem budget_bound (bb : BonamiBeckner) (f : Cube n → Bool) {h M : ℝ}
    (hh : 0 < h) (ht : h < 1) (hm : 0 < M) (hi : 0 < influence (spectrum f)) :
    let c := -log ((1-h)/(1+h))/h
    0 < c → kappa ≤ h * √(c*M) →
    budget (spectrum f) M ≤ envelope c M (-c) * influence (spectrum f) := by
  intro c hc hk
  let p := spectrum f
  let w := fun S : Finset (Fin n) => (S.card : ℝ) * p S / influence p
  have hw (S) : 0 ≤ w S := div_nonneg (mul_nonneg (Nat.cast_nonneg _) ((law f).1 S)) hi.le
  have hs : ∑ S, w S = 1 := by
    unfold w
    rw [← sum_div,← influence_size,div_self hi.ne']
  have he : ∑ S, w S * exp (h * (weight p S / divisor S - c * (divisor S - 1))) ≤ 1 := by
    simp only [w,div_mul_eq_mul_div,← sum_div]
    rw [div_le_iff₀ hi,one_mul]
    exact size_tilt bb f hh ht
  have hb := envelope_mean hc hm hh hk w divisor (fun S => weight p S / divisor S)
    hw hs divisor_pos he
  simp only [w,div_mul_eq_mul_div,← sum_div] at hb
  rw [size_budget _ hm.le]
  exact (div_le_iff₀ hi).mp hb

theorem entropy_envelope (bb : BonamiBeckner) (f : Cube n → Bool) {h M : ℝ}
    (hh : 0 < h) (ht : h < 1) (hm : 0 < M) (hcap : capped (spectrum f) M) :
    let c := -log ((1-h)/(1+h))/h
    0 < c → kappa ≤ h * √(c*M) →
    entropy (spectrum f) ≤ ((1+1/M)*envelope c M (-c)+1) * influence (spectrum f) := by
  intro c hc hk
  rcases (influence_nonneg (law f)).eq_or_lt with h0 | hi
  · simpa [← h0] using elementary_cap (law f) hm.le hcap
  have hb := budget_bound bb f hh ht hm hi hc hk
  refine (gibbs_budget (law f) hm hcap).trans ?_
  rw [add_mul _ 1 (influence (spectrum f)),one_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

end
end FEI

#print axioms FEI.elementary_cap
#print axioms FEI.entropy_envelope

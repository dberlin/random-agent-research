module

public import AngularFamilyPower

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Charge
open Finset IntegerMatrix
open Set (Icc)

/-! Compare the residual in the power basis before evaluating the parameter.
The table retains radial degrees through 131 and parameter degrees through 24.
The allowances are in units of 10⁻²³; the first omitted radial powers are
charged separately. No smallness assumption is made about K beyond |z| ≤ 1. -/

def allowance (i : ℕ) : ℕ :=
  if i < 132 then 600 else if i < 134 then 33000 else if i < 136 then 7000
  else if i < 150 then 1400 else 1

set_option maxRecDepth 4000 in
private lemma total : (∑ i ∈ range 1152, (allowance i : ℝ)) ≤ 200000 := by
  have h (i : ℕ) : (allowance i : ℝ) = 1 + (if i < 150 then 1399 else 0) +
      (if i < 136 then 5600 else 0) + (if i < 134 then 26000 else 0) -
      (if i < 132 then 32400 else 0) := by
    unfold allowance
    split_ifs <;> norm_num <;> omega
  have sum_lt (n : ℕ) (hn : n ≤ 1152) (v : ℝ) :
      (∑ i ∈ range 1152, if i < n then v else 0) = n*v := by
    rw [← sum_filter,show (range 1152).filter (· < n) = range n by
      ext i; simp only [mem_filter,mem_range]; omega,sum_const,card_range,nsmul_eq_mul]
  simp only [h,sum_sub_distrib,sum_add_distrib]
  rw [sum_lt 150 (by decide),sum_lt 136 (by decide),sum_lt 134 (by decide),sum_lt 132 (by decide)]
  norm_num

/-- The additional scale is free, so each radial block can select its own
precision. The exact table is always lifted by multiplication, not division. -/
def target (i a : ℕ) : ℤ :=
  if a < 25 then ((uxTable.rows[i]?.getD [])[a]?.getD 0) else 0

def check (i : ℕ) (scale cost : ℤ) : Bool :=
  decide (0 < scale ∧ cost * (233 + 100*i) * 233^i * 10^23 ≤
    (allowance i : ℤ) * 233 * 100^i * (2^240 * scale))

noncomputable section

private lemma table_eq (K : ℝ) (i : ℕ) :
    tableCoeff K i = ∑ a ∈ range 54, (target i a : ℝ) / 2^240 * (2*K-13)^a := by
  rw [tableCoeff,← sum_subset (range_mono (by decide : 25 ≤ 54))
    (f := fun a => (target i a : ℝ) / 2^240 * (2*K-13)^a) (by
      intro a _ ha
      simp [target,mt mem_range.mpr ha])]
  refine sum_congr rfl fun a ha => ?_
  rw [target,ite_eq_left (mem_range.mp ha),coeff₂,show uxTable.denominator = 2^240 from rfl]
  norm_num

/-- A signed integer dot product supplies this single error per row.
All 54 parameter powers count, even where the target table is zero. -/
def Enclosed (i : ℕ) (scale cost : ℤ) : Prop :=
  (∑ a ∈ range 54, |(2^240 * (scale:ℝ)) * uxPower i a - (scale:ℝ)*target i a|) ≤ (cost:ℝ)

private lemma weighted {i : ℕ} {scale cost : ℤ} (hc : check i scale cost = true) :
    (cost:ℝ) * (2.33^i + (i:ℝ)*2.33^(i-1)) ≤ (allowance i : ℝ) / 10^23 * (2^240 * scale) := by
  obtain ⟨_,h⟩ := of_decide_eq_true hc
  have h' : (cost:ℝ) * (233 + 100*i) * 233^i * 10^23 ≤
      (allowance i : ℝ) * 233 * 100^i * (2^240 * scale) := by exact_mod_cast h
  have e : (2.33:ℝ)^i + (i:ℝ)*2.33^(i-1) =
      (233+100*(i:ℝ))*233^i/(233*100^i) := by
    cases i with
    | zero => norm_num
    | succ i =>
      rw [Nat.add_sub_cancel,show (2.33:ℝ) = 233/100 by norm_num,pow_succ,div_pow,
        pow_succ (233:ℝ),pow_succ (100:ℝ)]
      field_simp
  rw [e,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h']

theorem row {i : ℕ} {scale cost : ℤ} (he : Enclosed i scale cost)
    (hc : check i scale cost = true) {K : ℝ} (hk : K ∈ Icc (6:ℝ) 7) :
    |uxCoeff K i - tableCoeff K i| * (2.33^i + (i:ℝ)*2.33^(i-1)) ≤
      (allowance i : ℝ) / 10^23 := by
  have hs : 0 < (scale:ℝ) := by exact_mod_cast (of_decide_eq_true hc).1
  have hp : 0 < 2^240 * (scale:ℝ) := by positivity
  have hz : |2*K-13| ≤ 1 := abs_le.mpr (parameter hk)
  have h : 2^240 * (scale:ℝ) * |uxCoeff K i - tableCoeff K i| ≤ cost := by
    rw [← abs_of_pos hp,← abs_mul,uxCoeff_eq_power,table_eq,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => ?_).trans he)
    rw [show 2^240 * (scale:ℝ) * (uxPower i a * (2*K-13)^a -
        (target i a : ℝ) / 2^240 * (2*K-13)^a) =
        (2^240 * (scale:ℝ) * uxPower i a - (scale:ℝ)*target i a) * (2*K-13)^a by ring,
      abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_comm _ (2^240 * (scale:ℝ)),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (weighted hc)

theorem fits (h : ∀ i < 1152, ∃ scale cost, Enclosed i scale cost ∧ check i scale cost = true) :
    uxTable.Fits := by
  apply fits_of_charge
  intro K hk
  refine le_trans (b := ∑ i ∈ range 1152, (allowance i : ℝ)/10^23) (sum_le_sum ?_) ?_
  · intro i hi
    obtain ⟨_,_,he,hc⟩ := h i (mem_range.mp hi)
    exact row he hc hk
  rw [← sum_div,div_le_iff₀ (by norm_num)]
  exact total.trans (by norm_num)

end
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Charge

module

public import MultiAnchorEntropy
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Real

variable {k r : ℕ}

theorem binary (r : ℕ) : ∃ S : Finset ℕ, ∑ a ∈ S, 2 ^ a = r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases e : r = 0
    · exact ⟨∅,by simp [e]⟩
    let p := Nat.log 2 r
    have le : 2 ^ p ≤ r := Nat.pow_le_of_le_log e le_rfl
    have lt : r < 2^(p+1) := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) e).mp (Nat.lt_succ_self p)
    rw [pow_succ] at lt
    obtain ⟨S,hS⟩ := ih (r-2^p) (Nat.sub_lt (by omega) (by positivity))
    have out : p ∉ S := by
      intro hp
      have b := single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _) hp
      omega
    exact ⟨insert p S,by rw [sum_insert out,hS,Nat.add_sub_of_le le]⟩

theorem log_pow_two (p : ℕ) : bits (2^p) = p := by
  rw [bits,Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem geometric (p : ℕ) :
    ∑ a ∈ range (p+1), (2:ℝ)^a * ((p:ℝ)+1-a) ≤ 4 * 2^p := by
  have geom (q : ℕ) : ∑ a ∈ range q, (2:ℝ)^a = 2^q - 1 := by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ,ih,pow_succ]; ring
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have step (a : ℕ) : (2:ℝ)^a * (p+1+1-(a:ℝ)) = 2^a * (p+1-(a:ℝ)) + 2^a := by ring
    simp only [step,sum_add_distrib,geom,pow_succ]
    linarith

theorem deficit {S : Finset ℕ} (hr : 0 < r) (h : ∑ a ∈ S, 2^a = r) :
    ∑ a ∈ S, (2:ℝ)^a * (bits r - a) ≤ 4 * r := by
  let p := Nat.log 2 r
  have up : r < 2^(p+1) := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hr.ne').mp (Nat.lt_succ_self p)
  have high := (bits_mono up.le).trans_eq (log_pow_two (p+1))
  rw [Nat.cast_succ] at high
  have incl : S ⊆ range (p+1) := by
    intro a ha
    have ha' : 2^a ≤ r := (single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _) ha).trans_eq h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) ha'))
  apply le_trans (sum_le_sum (s := S) (fun a _ => mul_le_mul_of_nonneg_left
    (sub_le_sub high (le_refl (a:ℝ))) (by positivity : (0:ℝ) ≤ 2^a)))
  apply le_trans _ ((geometric p).trans (mul_le_mul_of_nonneg_left
    (show (2:ℝ)^p ≤ r by exact_mod_cast (Nat.pow_le_of_le_log hr.ne' le_rfl : 2^p ≤ r)) (by norm_num)))
  apply sum_le_sum_of_subset_of_nonneg incl
  intro a ha _
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp ha).le))

theorem power_gap (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    y^k - x^k ≤ k * (y-x) * y^(k-1) := by
  have hy := hx.trans le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_sub_one,Nat.cast_succ,pow_succ,pow_succ]
    by_cases e : k = 0
    · simp [e]
    have h := mul_le_mul_of_nonneg_right ih hy
    rw [mul_assoc _ (y^(k-1)) y,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    linarith only [h,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx le k) (sub_nonneg.mpr le)]

theorem leading_gap (hk : 0 < k) {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    leading k y - leading k x ≤ (y-x) * (1+y)^(k-1) := by
  have hy := hx.trans le
  have h := power_gap k (show 0 ≤ x / (2*k:ℝ) by positivity)
    (div_le_div_of_nonneg_right le (by positivity))
  rw [← sub_div,show (k:ℝ) * ((y-x)/(2*k)) = (y-x)/2 by field_simp] at h
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact h.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
    ((div_le_self hy (by linarith : 1 ≤ (2:ℝ)*k)).trans (by linarith)) _) (by positivity) (by linarith))

end Anchor.Multi
end

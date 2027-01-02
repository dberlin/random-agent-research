module

public import AngularFamilyHigh
public import AngularFamilyValueDot
public import AngularFamilyBalance
import all AngularFamilyHigh
import all AngularFamilyJetCharge

/-! Above order 255 the two remaining diagonal channels need no integer
replay. We use the same moment majorant as the partial, summing the
binomial weights before estimating the two total derivatives. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open Exterior Exterior.C14 AngularBands Radial Finset IntegerMatrix
open Set (Icc)
local notation "R" => (2.33:ℝ)
local notation "A" => Icc (6:ℝ) 7
variable {k i j : ℕ} {K : ℝ}

namespace High

private theorem light_B : light b 7401 := by decide +kernel

/-- The sum of the positive weights costs at most 50, not 50 per term. -/
private lemma blend {f : ℕ → ℝ} (hk : K ∈ A) (ha : k ∈ range 31)
    (hf : ∀ j ∈ range (k+1), |f j| * R^i ≤ 5/10^34) :
    |∑ j ∈ range (k+1), Family.w 46 K k j * f j| * R^i ≤ 50*(5/10^34) := by
  let v := (K-1)/((↑(46:ℕ):ℝ)-1)
  have hv : 0 ≤ v := by unfold v; push_cast; linarith only [hk.1]
  have ht : v+1 ≤ 17/15 := by unfold v; push_cast; linarith only [hk.2]
  have hs : (∑ j ∈ range (k+1), Family.w 46 K k j) = (v+1)^k := by
    rw [add_pow]
    simp only [one_pow,mul_one,Family.w,v]
  have hw : (∑ j ∈ range (k+1), Family.w 46 K k j) ≤ 50 := by
    rw [hs]
    exact (pow_le_pow_left₀ (by positivity) ht k).trans ((pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_lt_succ (mem_range.mp ha))).trans (by norm_num))
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by norm_num))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  have h₀ : 0 ≤ Family.w 46 K k j := mul_nonneg (pow_nonneg hv _) (Nat.cast_nonneg _)
  rw [abs_mul,abs_of_nonneg h₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf j hj) h₀

private lemma u_order (hi : 256 ≤ i) (hk : K ∈ A) (ha : k ∈ range 31) :
    |∑ j ∈ range (k+1), Family.w 46 K k j * family.h K k *
      ((K-1)*shift (k-j) (M (k+1) (j+1)) i - shift (k-j+1) (M (k+1) j) i)| * R^i ≤
      50*(5/10^34) := by
  simp_rw [mul_assoc (Family.w 46 K k _) (family.h K k)]
  apply blend hk ha
  intro j hj
  have ha' := mem_range.mp ha
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  have h₁ : |family.h K k| * R^k ≤ 1000 := by
    simpa only [family,Int.cast_ofNat] using weighted data_bounds.1 hk ha
  have h₂ : |K-1| ≤ 6 := abs_le.mpr (by constructor <;> linarith only [hk.1,hk.2])
  have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ R) (Nat.sub_le k j)
  have hv := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h₁
  have hq : |family.h K k| * R^(k-j+1) ≤ 3000 := by
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hv (by norm_num : 0 ≤ R)).trans (by norm_num)
  have ha₁ := shifted (show k-j ≤ i by omega) hv (M_small hm (by omega : j+1 ≤ k+1) (by omega))
  have ha₂ := shifted (show k-j+1 ≤ i by omega) hq (M_small hm (by omega : j ≤ k+1) (by omega))
  rw [mul_sub,mul_left_comm (family.h K k) (K-1)]
  exact (absdiff (absolute h₂ ha₁) ha₂).trans (by norm_num)

private lemma v_order (hi : 256 ≤ i) (hk : K ∈ A) (ha : k ∈ range 31) :
    |∑ j ∈ range (k+1), Family.w 46 K k j *
      (family.c K k*shift (k-j) (M (k+1) (j+1)) i - family.B K k*shift (k-j) (M k j) i)| * R^i ≤
      50*(5/10^34) := by
  apply blend hk ha
  intro j hj
  have ha' := mem_range.mp ha
  have hj' := mem_range.mp hj
  have hm : k+1 ≤ 31 := by omega
  have h₁ : |family.c K k| * R^k ≤ 40000 := by
    simpa only [family,Int.cast_ofNat] using weighted data_bounds.2 hk ha
  have h₂ : |family.B K k| * R^k ≤ 7401 := by
    simpa only [family,Int.cast_ofNat] using weighted light_B hk ha
  have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ R) (Nat.sub_le k j)
  have hv := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h₁
  have hw := (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans h₂
  have ha₁ := shifted (show k-j ≤ i by omega) hv (M_small hm (by omega : j+1 ≤ k+1) (by omega))
  have ha₂ := shifted (show k-j ≤ i by omega) hw (M_small (by omega : k ≤ 31)
    (by omega : j ≤ k) (by omega))
  exact (absdiff ha₁ ha₂).trans (by norm_num)

theorem u_small (hi : 256 ≤ i) (hk : K ∈ A) : |uCoeff K i| * R^i ≤ 1/10^30 := by
  have hl : |family.L K| ≤ 1 := by
    rw [abs_of_pos (L_pos hk)]; exact (L_bounds hk).2.le.trans (by norm_num)
  have hg : |guide i| * R^i ≤ 1/10^38 := by
    rw [guide]
    split
    · exact guide_small (by omega)
    · norm_num
  have h₀ := absdiff (absolute hl hg) (M_small (by decide : 0 ≤ 31) le_rfl (by omega))
  have h₁ := sum_bound (by norm_num : (0:ℝ) ≤ 50*(5/10^34)) (le_refl 31)
    (fun _ ha => u_order hi hk ha)
  rw [uCoeff]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact (add_le_add h₀ h₁).trans (by norm_num)

theorem v_small (hi : 256 ≤ i) (hk : K ∈ A) : |vCoeff K i| * R^i ≤ 1/10^30 := by
  rw [vCoeff]
  exact (sum_bound (by norm_num : (0:ℝ) ≤ 50*(5/10^34)) (le_refl 31)
    (fun _ ha => v_order hi hk ha)).trans (by norm_num)

end High

namespace JetCharge

/-- For either table, only the low orders need signed row checks. -/
theorem charge_low {p : ResidualTable} {n bits : ℕ} {F : ℝ → ℕ → ℝ} {a : ℕ → ℕ → ℝ}
    (hn : n ≤ 1153) (hz : p.dz < 54) (hd : p.denominator = 2^bits) (hl : p.rows.length ≤ 256)
    (he : ∀ K i, F K i = ∑ j ∈ range 54, a i j * (2*K-13)^j)
    (hh : ∀ {i K}, 256 ≤ i → K ∈ A → |F K i| * R^i ≤ 1/10^30)
    (hs : ∀ i < 256, Certified p bits i (a i)) : ∀ K ∈ A,
    (∑ i ∈ range n, |F K i-p.radialCoeff K i| * R^i * (1+(i:ℝ)^2)) ≤ 2e-18 := by
  intro K hk
  refine le_trans (b := ∑ i ∈ range n, (allowance i : ℝ)/10^24) (sum_le_sum ?_) ?_
  · intro i hi
    rcases lt_or_ge i 256 with h|h
    · exact row hz hd hk (he K i) (hs i h)
    have hi' := mem_range.mp hi
    have hc : (i:ℝ) ≤ 1152 := by exact_mod_cast (show i ≤ 1152 by omega)
    have ht : p.radialCoeff K i = 0 := by
      simp [ResidualTable.radialCoeff,coeff₂,List.getElem?_eq_none (hl.trans h)]
    have ha : allowance i = 10 := by unfold allowance; split_ifs <;> omega
    rw [ht,sub_zero,ha]
    exact (mul_le_mul (hh h hk) (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) 1)
      (by positivity) (by norm_num)).trans (by norm_num)
  rw [← sum_div,div_le_iff₀ (by norm_num)]
  exact (total hn).trans (by norm_num)

end JetCharge

theorem value_charge_low (hs : ∀ i < 256, JetCharge.Certified uTable 288 i (uPower i)) :
    ValueCharge :=
  JetCharge.charge_low (by decide : 1153 ≤ 1153) (by decide +kernel) rfl (by decide +kernel)
    uCoeff_eq_power High.u_small hs

theorem balance_charge_low (hs : ∀ i < 256, JetCharge.Certified vTable 244 i (vPower i)) :
    BalanceCharge :=
  JetCharge.charge_low (by decide : 1152 ≤ 1153) (by decide +kernel) rfl (by decide +kernel)
    vCoeff_eq_power High.v_small hs

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

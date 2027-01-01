module

public import PachRefineSampleLog
public import PachRefineSampleScale
public import PachRefinePhysical

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real

lemma scale_power {d ξ l f η m : ℝ} (hd : 1 ≤ d) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (absorb : 4*logPrice d ≤ d^ξ) (wide : ξ+1+4*l/5 ≤ η+1/5) (thin : ξ+4*f/5 ≤ 1/5) :
    logPrice d*(d+energyBill d m f l) ≤ (d^η + m/4)*d^(1/5:ℝ) := by
  have dp := zero_lt_one.trans_le hd
  have one : 1 ≤ sky d l := Real.one_le_rpow hd (by positivity)
  have a : d^ξ*(d*sky d l) ≤ d^η*d^(1/5:ℝ) := by
    rw [← mul_assoc,← rpow_add_one dp.ne',sky,← rpow_add dp,← rpow_add dp]
    exact rpow_le_rpow_of_exponent_le hd wide
  have b : d^ξ*sky d f ≤ d^(1/5:ℝ) := by
    rw [sky,← rpow_add dp]
    exact rpow_le_rpow_of_exponent_le hd thin
  have pos : 0 ≤ d*sky d l := by unfold sky; positivity
  have p : 0 ≤ sky d f := by unfold sky; positivity
  have w := (mul_le_mul_of_nonneg_right absorb pos).trans a
  have t := (mul_le_mul_of_nonneg_right absorb p).trans b
  have small : logPrice d*d ≤ logPrice d*(d*sky d l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right dp.le one) (by unfold logPrice; positivity)
  unfold energyBill
  linarith only [small,w,mul_le_mul_of_nonneg_left t hm,show 0 ≤ d^η*d^(1/5:ℝ) by positivity]

lemma budget_scale {d n : ℕ} {a E : ℝ} (hd : 0 < (d:ℝ)) (he : 0 ≤ E)
    (ha : 0 ≤ a) (upper : a ≤ 4*log d/d) (depth : (n:ℝ) ≤ 65*log d) :
    4*budget n d a E ≤ logPrice d*((d:ℝ)+E)/(d:ℝ)^2 := by
  have dn : 0 ≤ 65*log d := (Nat.cast_nonneg n).trans depth
  have first := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left depth (show (0:ℝ) ≤ 2 by norm_num)) 2
  have second := pow_le_pow_left₀ ha upper 2
  unfold budget
  refine (mul_le_mul_of_nonneg_left (mul_le_mul first
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left second (by norm_num : (0:ℝ) ≤ 8))
      (by positivity : 0 ≤ (d:ℝ)+E)) (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold logPrice
  ring

lemma displacement {d n : ℕ} {a e ε m : ℝ} (hd : 1 ≤ (d:ℝ)) (hm : 0 ≤ m)
    (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε)
    (absorb : 4*logPrice d ≤ (d:ℝ)^(e/5)) (ha : 0 ≤ a) (upper : a ≤ 4*log d/d)
    (depth : (n:ℝ) ≤ 65*log d) :
    let f := 1/4-e/2
    let l := (1/6-e)/2+e/4
    let η := 14/15+ε
    let r := (d:ℝ)^(-2/5:ℝ)
    4*budget n d a (energyBill d m f l) ≤ ((d:ℝ)^η+m/4)*(r^2/d) := by
  intro f l η r
  have dp := zero_lt_one.trans_le hd
  have weight : (d:ℝ)^(1/5:ℝ)/(d:ℝ)^2 = r^2/d := by
    unfold r
    rw [← rpow_mul_natCast dp.le,← rpow_sub_one dp.ne']
    rw [← rpow_natCast (d:ℝ) 2,← rpow_sub dp]
    norm_num
  refine (budget_scale dp (by unfold energyBill sky; positivity) ha upper depth).trans ?_
  have wide : e/5+1+4*l/5 ≤ η+1/5 := by unfold l η; linarith only [he,hε]
  have thin : e/5+4*f/5 ≤ 1/5 := by unfold f; linarith only [he]
  refine (div_le_div_of_nonneg_right (scale_power hd hm (by unfold l; linarith only [small])
    absorb wide thin) (by positivity)).trans_eq ?_
  rw [mul_div_assoc,weight]

end PachSelection.Refine

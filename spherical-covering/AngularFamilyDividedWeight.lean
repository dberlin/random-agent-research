module

public import AngularFamilyDividedShort
import all AngularFamilyPower
import all AngularFamilyHigh
import all AngularFamilyValueHigh
import all AngularFamilyDot
import all AngularRootIntegerDot

/-! Absolute parameter masses, taken *after* normalization. The factor
8^j needed by the spatial tail is absorbed into the binomial expansion
along with the smaller radial scale. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open AngularBands Finset Power IntegerMatrix
local notation "R" => (2.33:ℝ)

def mass (f : ℕ → ℝ) := ∑ l ∈ range 54, |f l|

namespace Tail

private def norm54 (v : List ℤ) := ∑ i ∈ range 54, |((v[i]?.getD 0 : ℤ):ℝ)|

private lemma lift_step (v : List ℤ) : norm54 (axpy 11 v (0::v)) ≤ 12*norm54 v := by
  have hs : norm54 (0::v) ≤ norm54 v := by
    conv_lhs => rw [norm54,sum_range_succ']
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      Int.cast_zero,abs_zero,add_zero]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 53 ≤ 54))
      (fun _ _ _ => abs_nonneg _)
  refine le_trans (b := 11*norm54 v+norm54 (0::v)) ?_ (by linarith only [hs])
  rw [norm54,norm54,norm54,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [axpy_eq,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 11)]

private lemma lift_bound (v : List ℤ) (j : ℕ) :
    norm54 (lift v j) ≤ 12^j * Edge.mass (v.take 23) := by
  induction j with
  | zero => rw [lift,pow_zero,one_mul]; exact Dot.mass_bound _ _
  | succ j ih =>
    rw [lift,pow_succ',mul_assoc]
    exact (lift_step _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

private lemma factor_bound (p : List (List ℤ)) (k j : ℕ) (hj : j ≤ 30) (extra : Bool) :
    mass (entry (factor p k j extra)) ≤ Family.w 46 7 k j * (if extra then 6 else 1) *
      (Edge.mass ((p[k]?.getD []).take 23) / (den:ℝ)) := by
  have hd : 0 < (denominator:ℝ) := by exact_mod_cast denominator_pos
  let v := p[k]?.getD []
  let d := if extra then j+1 else j
  let t := multiplier k j extra
  have ht : 0 ≤ (t:ℝ) := by unfold t multiplier; split <;> positivity
  have he : mass (entry (factor p k j extra)) = (t:ℝ) * norm54 (lift v d) / denominator := by
    rw [mass,norm54,mul_sum,Finset.sum_div]
    refine sum_congr rfl fun a _ => ?_
    have h : (factor p k j extra)[a]?.getD 0 = t * (lift v d)[a]?.getD 0 := by
      rw [factor,List.getElem?_map]
      change ((lift v d)[a]?.map (t * ·)).getD 0 = _
      cases (lift v d)[a]? <;> simp
    rw [entry,h,abs_div,abs_of_pos hd,Int.cast_mul,abs_mul,abs_of_nonneg ht]
  have hn : (t:ℝ) * 12^d / denominator = Family.w 46 7 k j * (if extra then 6 else 1) / den := by
    have h := Power.normalize 7 k j hj extra
    rw [show (11:ℝ)+(2*7-13) = 12 by norm_num,show (7:ℝ)-1 = 6 by norm_num] at h
    exact h
  rw [he]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lift_bound v d) ht) hd.le).trans ?_
  rw [← mul_assoc,mul_div_right_comm,hn]
  exact le_of_eq (by unfold v; ring)

private lemma binomial {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) :
    Family.w 46 7 k j * R^(k-j) * 8^j ≤ R^k * 100000 := by
  have ht : ((2:ℝ)/15*8+R)^k ≤ R^k*100000 := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)/15*8+R ≤ R*1.46) k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.46)
      (Nat.le_of_lt_succ (mem_range.mp hk))).trans (by norm_num)) (by positivity)
  rw [add_pow] at ht
  apply le_trans _ ht
  apply le_trans _ (single_le_sum (f := fun i => ((2:ℝ)/15*8)^i * R^(k-i) * k.choose i)
    (fun _ _ => by positivity) hj)
  rw [Family.w,mul_pow,show ((7:ℝ)-1)/((↑(46:ℕ):ℝ)-1) = 2/15 by norm_num]
  exact le_of_eq (by ring)

private theorem weighted {p : List (List ℤ)} {c : ℤ} {k j : ℕ} (hp : High.light p c)
    (hc : c ≤ 40000) (hk : k ∈ range 31) (hj : j ∈ range (k+1)) (extra : Bool) :
    mass (entry (factor p k j extra)) * R^(k-j) * 8^j ≤ (if extra then 6 else 1)*4000000000 := by
  have hj' : j ≤ 30 := by have := mem_range.mp hk; have := mem_range.mp hj; omega
  let v := (p[k]?.getD []).take 23
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have hm : (0:ℝ) ≤ Edge.mass v :=
    (sum_nonneg (fun _ _ => abs_nonneg _)).trans (Dot.mass_bound v 54)
  have hv : (Edge.mass v:ℝ)/den * R^k ≤ 40000 := by
    have h := of_decide_eq_true (List.all_eq_true.mp hp k (List.mem_range.mpr (mem_range.mp hk)))
    have h' : (Edge.mass v:ℝ)*233^k ≤ c*(den:ℝ)*100^k := by exact_mod_cast h
    apply le_trans _ (show (c:ℝ) ≤ 40000 by exact_mod_cast hc)
    rw [show R = 233/100 by norm_num,div_pow,div_mul_div_comm,div_le_iff₀ (by positivity)]
    exact h'.trans_eq (mul_assoc _ _ _)
  let w := if extra then (6:ℝ) else 1
  have hw : 0 ≤ w := by unfold w; split <;> norm_num
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (factor_bound p k j hj' extra)
    (by positivity : 0 ≤ R^(k-j))) (by positivity : 0 ≤ (8:ℝ)^j)
  refine h.trans ?_
  calc
    _ = w * ((Edge.mass v:ℝ)/den) * (Family.w 46 7 k j * R^(k-j) * 8^j) := by unfold w v; ring
    _ ≤ w * ((Edge.mass v:ℝ)/den) * (R^k*100000) :=
        mul_le_mul_of_nonneg_left (binomial hk hj) (by positivity)
    _ = w * (((Edge.mass v:ℝ)/den * R^k)*100000) := by ring
    _ ≤ w * (40000*100000) := by gcongr
    _ = _ := by change _ = w * _; ring

theorem price_mass : mass (entry (factor [price] 0 0 false)) ≤ 1 := by
  have hp : Edge.mass (price.take 23) ≤ den := by decide +kernel
  have hd : 0 < (den:ℝ) := by norm_num [den]
  apply (factor_bound [price] 0 0 (by decide) false).trans
  simp only [Family.w,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,Bool.false_eq_true,
    ↓reduceIte,one_mul,List.getElem?_cons_zero,Option.getD_some]
  exact (div_le_one hd).mpr (by exact_mod_cast hp)

theorem h_weight {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) (extra : Bool) :
    mass (entry (factor h k j extra)) * R^(k-j) * 8^j ≤ (if extra then 6 else 1)*4000000000 :=
  weighted High.data_bounds.1 (by decide) hk hj extra

theorem c_weight {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) :
    mass (entry (factor c k j false)) * R^(k-j) * 8^j ≤ 4000000000 := by
  simpa using weighted High.data_bounds.2 le_rfl hk hj false

theorem b_weight {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) :
    mass (entry (factor b k j false)) * R^(k-j) * 8^j ≤ 4000000000 := by
  simpa using weighted High.light_B (by decide) hk hj false

end Tail
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided

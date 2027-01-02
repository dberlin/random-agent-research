module

public import AngularFamilyDividedTail
public import AngularFamilyDividedWeight

/-! Propagate the spatial tail bounds through the exact signed raw
coefficient formulas, before the two synthetic divisions. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Finset Power Radial
local notation "R" => (2.33:ℝ)
local notation "L" => (3.5:ℝ)

def distance (n : ℕ) (p q : Tensor) := ∑ l ∈ range 54, ∑ a ∈ range n, ∑ i ∈ range 1123,
  |p l a i-q l a i|

namespace Tail

variable {n : ℕ} {p q f g : Tensor} {a b₀ : ℝ}

private lemma plus (hp : distance n p q ≤ a) (hf : distance n f g ≤ b₀) :
    distance n (fun l u i => p l u i+f l u i) (fun l u i => q l u i+g l u i) ≤ a+b₀ := by
  refine le_trans ?_ (add_le_add hp hf)
  simp only [distance,← sum_add_distrib]
  refine sum_le_sum fun l _ => sum_le_sum fun u _ => sum_le_sum fun i _ => ?_
  rw [add_sub_add_comm]
  exact abs_add_le _ _

private lemma minus (hp : distance n p q ≤ a) (hf : distance n f g ≤ b₀) :
    distance n (fun l u i => p l u i-f l u i) (fun l u i => q l u i-g l u i) ≤ a+b₀ := by
  refine le_trans ?_ (add_le_add hp hf)
  simp only [distance,← sum_add_distrib]
  refine sum_le_sum fun l _ => sum_le_sum fun u _ => sum_le_sum fun i _ => ?_
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

private lemma scale (hp : distance n p q ≤ a) (c : ℝ) :
    distance n (fun l u i => c*p l u i) (fun l u i => c*q l u i) ≤ |c| * a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  simp only [distance,mul_sum,← mul_sub,abs_mul,le_refl]

private lemma aggregate {P Q : ℕ → Tensor} {m : ℕ} (hm : m ≤ 31) (ha : 0 ≤ a)
    (h : ∀ k ∈ range m, distance n (P k) (Q k) ≤ a) :
    distance n (fun l u i => ∑ k ∈ range m, P k l u i)
      (fun l u i => ∑ k ∈ range m, Q k l u i) ≤ 31*a := by
  refine le_trans (b := ∑ k ∈ range m, distance n (P k) (Q k)) ?_
    ((sum_le_sum h).trans (by rw [sum_const,card_range,nsmul_eq_mul]
                              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha))
  simp only [distance,← sum_sub_distrib]
  rw [sum_comm (s := range m)]
  refine sum_le_sum fun _ _ => ?_
  rw [sum_comm (s := range m)]
  refine sum_le_sum fun _ _ => ?_
  rw [sum_comm (s := range m)]
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

private lemma atom_le (n : ℕ) (f : ℕ → ℝ) (d : ℕ) (p q : ℕ → ℝ) :
    distance n (atom f d p) (atom f d q) ≤ mass f * R^d * loss p q := by
  rw [distance,mass,sum_mul,sum_mul]
  refine sum_le_sum fun l _ => ?_
  by_cases hd : d ∈ range n
  · rw [sum_eq_single d _ (by exact fun h => (h hd).elim),loss,mul_sum]
    · refine sum_le_sum fun i _ => ?_
      rw [atom,atom,ite_eq_left rfl,ite_eq_left rfl,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_mul,
        abs_of_pos (by positivity : 0 < R^d),abs_of_pos (by positivity : 0 < L^i),mul_assoc]
    · intro a _ h
      simp [atom,h]
  rw [sum_eq_zero (by
    intro a ha
    have hh : a ≠ d := by rintro rfl; contradiction
    simp [atom,hh])]
  unfold loss
  positivity

private lemma shifted_loss (p q : ℕ → ℝ) : loss (shift 1 p) (shift 1 q) ≤ L*loss p q := by
  rw [loss,sum_range_succ',show shift 1 p 0 = 0 by simp [shift],show shift 1 q 0 = 0 by simp [shift],
    sub_zero,abs_zero,zero_mul,add_zero,loss,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 1122 ≤ 1123))
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun i _ => ?_
  rw [shift,shift,ite_eq_left (show 1 ≤ i+1 by omega),ite_eq_left (show 1 ≤ i+1 by omega),
    Nat.add_sub_cancel,pow_succ]
  exact le_of_eq (by ring)

private lemma paid {f p q : ℕ → ℝ} {d j : ℕ} {c e : ℝ}
    (hf : mass f * R^d * 8^j ≤ c) (hp : loss p q ≤ e*8^j) (he : 0 ≤ e) :
    distance n (atom f d p) (atom f d q) ≤ c*e := by
  have hm : 0 ≤ mass f := sum_nonneg fun _ _ => abs_nonneg _
  refine (atom_le _ _ _ _ _).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
  rw [mul_comm e,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hf he

private lemma offset {f : ℕ → ℝ} {d j : ℕ} (hf : mass f * R^d * 8^j ≤ 4000000000) :
    mass f * R^(d+1) * 8^j ≤ 4000000000*R := by
  rw [pow_succ,← mul_assoc,mul_right_comm _ R]
  exact mul_le_mul_of_nonneg_right hf (by norm_num)

private lemma correction_le {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) :
    distance n (correction k j) (shortCorrection k j) ≤ 1/10^7 := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have h := moment_loss (by omega : k+1 ≤ 31) (by omega : j ≤ k+1)
  have hs := (shifted_loss _ _).trans (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ L))
  rw [← mul_assoc] at hs
  exact (minus (paid (c_weight hk hj) hs (by norm_num))
    (paid (offset (c_weight hk hj)) h (by norm_num))).trans (by norm_num)

private lemma next_loss {k j : ℕ} (hk : k ∈ range 31) (hj : j ∈ range (k+1)) :
    loss (M (k+1) (j+1)) (cut (M (k+1) (j+1))) ≤ 32/10^18*8^j := by
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  exact (moment_loss (by omega : k+1 ≤ 31) (by omega : j+1 ≤ k+1)).trans_eq (by rw [pow_succ]; ring)

theorem rawD_loss (n : ℕ) : distance n rawD shortRawD ≤ 0.001 := by
  have hp := (atom_le n _ 0 _ _).trans (mul_le_mul
    (show mass (entry (factor [price] 0 0 false)) * R^0 ≤ 1 by simpa using price_mass)
    guide_loss (by unfold loss; positivity) zero_le_one)
  have hm : mass (fun m => if m = 0 then 1 else 0) * R^0 ≤ 1 := by
    rw [mass,sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
    norm_num
  have h₀ := (atom_le n _ 0 _ _).trans (mul_le_mul hm
    (moment_loss (by decide : 0 ≤ 31) le_rfl) (by unfold loss; positivity) zero_le_one)
  unfold rawD shortRawD
  refine (plus (minus hp h₀) (aggregate (le_refl 31)
    (by norm_num : (0:ℝ) ≤ 31*(1/10^6)) ?_)).trans (by norm_num)
  intro k hk
  refine aggregate (mem_range.mp hk) (by norm_num) ?_
  intro j hj
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  have hv : mass (entry (factor h k j false))*R^(k-j)*8^j ≤ 4000000000 := by
    simpa using h_weight hk hj false
  exact (minus (minus (paid (h_weight hk hj true) (next_loss hk hj) (by norm_num))
    (paid (offset hv) (moment_loss (by omega : k+1 ≤ 31) (by omega : j ≤ k+1)) (by norm_num)))
    (correction_le hk hj)).trans (by norm_num)

theorem rawE_loss (n : ℕ) : distance n rawE shortRawE ≤ 0.001 := by
  unfold rawE shortRawE
  refine (aggregate (le_refl 31) (by norm_num : (0:ℝ) ≤ 31*(1/10^6)) ?_).trans (by norm_num)
  intro k hk
  refine aggregate (mem_range.mp hk) (by norm_num) ?_
  intro j hj
  have hk' := mem_range.mp hk
  have hj' := mem_range.mp hj
  exact (plus (minus (paid (c_weight hk hj) (next_loss hk hj) (by norm_num))
    (paid (b_weight hk hj) (moment_loss (by omega : k ≤ 31) (by omega : j ≤ k)) (by norm_num)))
    (scale (correction_le hk hj) theta)).trans (by norm_num [theta])

end Tail
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided

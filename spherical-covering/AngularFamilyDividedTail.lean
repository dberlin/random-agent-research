module

public import AngularFamilyDividedShort
import all ExteriorC14Tail

/-! Tail bound for the normalized spatial power coefficients. At order 176
one cannot discard the dependence on the transverse index j. We retain
8^j, which is paid by the corresponding j-th binomial weight in each raw
row. The two parities use distinct seeds and two-step multipliers. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided
open Exterior Exterior.C14 Exterior.Diagonal Finset Radial
local notation "L" => (3.5:ℝ)

/-- Absolute coefficient loss in the normalized spatial variable. -/
def loss (p q : ℕ → ℝ) := ∑ i ∈ range 1123, |p i-q i| * L^i

namespace Tail

def seed (j : ℕ) : ℕ := 2^(j/2+1)*(j/2).factorial

private def num (j l : ℕ) := (76+l-j)*(j+l+1)*49
private def den (l : ℕ) := (l+1)*(l+2)*184

private def top (j p : ℕ) : ℕ → ℕ
  | 0 => if p = 0 then seed j else 7*seed (j+1)
  | k+1 => top j p k * num j (2*k+p)

private def bot (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => bot p k * den (2*k+p)

private def small (j p : ℕ) := decide (top j p 88 * 10^18 ≤ bot p 88 * 8^j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma initial : (List.range 32).all (fun j => small j 0 && small j 1) = true := by
  decide +kernel

private lemma bot_pos (p k : ℕ) : 0 < (bot p k:ℝ) := by
  induction k with
  | zero => norm_num [bot]
  | succ k ih => rw [bot,Nat.cast_mul]; exact mul_pos ih (by unfold den; positivity)

variable {d j l m : ℕ} {f : ℕ → ℝ}

private lemma ratio_bound (hm : d+j ≤ 31) (l : ℕ) :
    |(ratio (invDim 46) d j l:ℝ)| * L^2 ≤ (num j l:ℝ) / den l := by
  have h₁ : 0 ≤ 1+((d:ℝ)+l-1)*(1/46) := by
    linarith only [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) l]
  have h₂ : (45:ℝ)+d+l ≤ 76+l-j := by
    have : (d:ℝ)+j ≤ 31 := by exact_mod_cast hm
    linarith
  unfold ratio invDim num den
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  field_simp
  linarith only [h₂]

private lemma decreasing (hj : j ≤ 31) (hl : 176 ≤ l) : (num j l:ℝ) / den l ≤ 1/2 := by
  rw [div_le_div_iff₀ (by unfold den; positivity) (by norm_num)]
  have h : (76+l-j)*(j+l+1)*49*2 ≤ (l+1)*(l+2)*184 := by
    have h₀ : 76+l-j ≤ 76+l := Nat.sub_le _ _
    have h₁ : j+l+1 ≤ 32+l := by omega
    have h₂ := Nat.mul_le_mul h₀ h₁
    nlinarith only [h₂,hl,Nat.mul_le_mul_right l hl]
  rw [one_mul]
  unfold num den
  exact_mod_cast h

private lemma parity (hm : d+j ≤ 31) (step : Expansion.Steps d j f)
    (p : ℕ) (h₀ : |f p| * L^p ≤ top j p 0) (k : ℕ) :
    |f (2*k+p)| * L^(2*k+p) ≤ (top j p k:ℝ) / bot p k := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,bot,Nat.cast_one,div_one] using h₀
  | succ k ih =>
    rw [show 2*(k+1)+p = 2*k+p+2 by omega,step,abs_mul,pow_add,top,bot,Nat.cast_mul,
      Nat.cast_mul,← div_mul_div_comm]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul ih (ratio_bound hm (2*k+p))
      (by positivity) (by positivity))

private lemma truncated (hm : d+j ≤ 31) (step : Expansion.Steps d j f)
    (he : |f 0| ≤ seed j) (ho : |f 1| * L ≤ 7*(seed (j+1):ℝ)) :
    loss (fun i => if i < 1122 then f i else 0) (cut (fun i => if i < 1122 then f i else 0)) ≤
      4/10^18*8^j := by
  let g := fun i => if i < 1122 then f i else 0
  let t := fun i => |g i-cut g i| * L^i
  have h₀ (i : ℕ) (hi : 176 ≤ i) : t i = if i < 1122 then |f i| * L^i else 0 := by
    simp only [t,cut,ite_eq_right (not_lt.mpr hi),sub_zero,g]
    split <;> simp
  have hj : j < 32 := by omega
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp initial j (List.mem_range.mpr hj))
  have base (p : ℕ) (hc : small j p = true) (hp : |f p| * L^p ≤ top j p 0)
      (hl : p ≤ 1) : t (176+p) ≤ 8^j/10^18 := by
    rw [h₀ _ (by omega),ite_eq_left (by omega)]
    apply (parity hm step p hp 88).trans
    rw [div_le_div_iff₀ (bot_pos p 88) (by norm_num),mul_comm ((8:ℝ)^j)]
    exact_mod_cast (of_decide_eq_true hc : top j p 88 * 10^18 ≤ bot p 88 * 8^j)
  have h₃ := base 0 h₁ (by simpa only [pow_zero,mul_one,top,↓reduceIte] using he) (by decide)
  have h₄ := base 1 h₂ (by simpa only [pow_one,top,one_ne_zero,↓reduceIte,Nat.cast_mul,
    Nat.cast_ofNat] using ho) (by decide)
  have contraction (i : ℕ) (hi : 176 ≤ i) : t (i+2) ≤ t i / 2 := by
    rw [h₀ _ (by omega),h₀ _ hi]
    split
    · next hi' =>
      rw [ite_eq_left (by omega),step,abs_mul,pow_add]
      have h := (ratio_bound hm i).trans (decreasing (by omega) hi)
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ |f i| * L^i)).trans_eq (by ring))
    split <;> positivity
  change (∑ i ∈ range 1123, t i) ≤ _
  rw [show 1123 = 176+947 by decide,sum_range_add,sum_eq_zero (s := range 176) (by
    intro i hi
    simp [t,cut,mem_range.mp hi]),zero_add]
  have h := sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 947 ≤ 947+2))
    (f := fun i => t (176+i)) (fun _ _ _ => by unfold t; positivity)
  rw [sum_range_succ' _ 948,sum_range_succ' _ 947] at h
  have hs : (∑ i ∈ range 947, t (176+(i+1+1))) ≤ (∑ i ∈ range 947, t (176+i))/2 := by
    rw [Finset.sum_div]
    exact sum_le_sum fun i _ => contraction (176+i) (by omega)
  rw [Nat.zero_add] at h
  linear_combination 2*h + 2*hs + 2*h₃ + 2*h₄

private lemma origin (d j : ℕ) : |moment 46 0 (d+j) j| ≤ seed j := by
  have h : (0:ℝ) ∈ SignedTangent.band (↑(46:ℕ):ℝ) := by constructor <;> norm_num
  rw [abs_of_nonneg (moment_nonneg (by norm_num) h _ _)]
  exact qbound (by norm_num) d j

theorem moment_loss (hm : m ≤ 31) (hj : j ≤ m) :
    loss (M m j) (cut (M m j)) ≤ 4/10^18*8^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' hj
  apply truncated hm (Expansion.moment_steps d j)
  · rw [coef]; exact origin d j
  rw [coef,coef,abs_div,abs_mul,abs_neg,abs_of_pos (factor_pos _ _),
    show d+j+2 = d+1+(j+1) by omega,Nat.cast_zero,zero_add,abs_one,div_one]
  have hf : factor 46 (d+j) ≤ 2 := by
    have h : ((d+j:ℕ):ℝ) ≤ 31 := by exact_mod_cast hm
    unfold factor
    push_cast at *
    linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hf (origin (d+1) (j+1))
    (abs_nonneg _) (by norm_num)) (by norm_num : 0 ≤ L)).trans_eq (by ring)

theorem guide_loss : loss guide (cut guide) ≤ 4/10^18 := by
  have h := truncated (by decide : 0+0 ≤ 31)
    Expansion.guide_steps (by norm_num [C16.Gcoef,seed]) (by norm_num [C16.Gcoef,seed])
  rw [pow_zero,mul_one] at h
  exact h

end Tail
end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Divided

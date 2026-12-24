module

public import Stretch

@[expose] public section

namespace GeodesicConsensus
open Real
noncomputable section

/-- A discontinuity at one half pays for the single crossing. We only use
this potential before the high-density stopping time. -/
def potential (a : ℝ) := if a ≤ 1/2 then -log (-log a) else 4 + log (-log (1-a))

variable {x y a b r : ℝ}

lemma log_secant (hx : 0 < x) (hy : 0 < y) : (y-x)/y ≤ log y - log x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div,div_self hy.ne']; linarith

lemma inner_log (hx : 0 < x) (small : x ≤ 1/2) : 1/2 ≤ -log x := by
  have e := log_secant hx (show (0:ℝ) < 1 by norm_num)
  rw [Real.log_one,div_one] at e; linarith

lemma outer_log (hx : 0 < x) (small : x ≤ 1/2) : -1 ≤ log (-log x) := by
  have h := inner_log hx small
  have le := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [one_div,Real.log_inv] at le; linarith

lemma log_growth (hx : 0 < x) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (gain : x*(1+r) ≤ y) : log x + r/2 ≤ log y := by
  have pos : 0 < 1+r := by linarith [hr.1]
  have g := Real.log_le_log (mul_pos hx pos) gain
  rw [Real.log_mul hx.ne' pos.ne'] at g
  have k := log_secant (show (0:ℝ) < 1 by norm_num) pos
  rw [Real.log_one] at k
  have p : r/2 ≤ (1+r-1)/(1+r) := (le_div_iff₀ pos).mpr (by nlinarith [hr.1,hr.2])
  linarith

lemma potential_mono (ha : 0 < a) (hb : b < 1) (ab : a ≤ b) : potential a ≤ potential b := by
  unfold potential
  split_ifs with left right right
  · exact neg_le_neg (Real.log_le_log (by linarith [inner_log (ha.trans_le ab) right])
      (neg_le_neg (Real.log_le_log ha ab)))
  · linarith [outer_log ha left,outer_log (show 0 < 1-b by linarith) (by linarith)]
  · linarith
  · have p : 0 < 1-a := by linarith
    have g := inner_log p (by linarith)
    exact add_le_add le_rfl (Real.log_le_log (by linarith)
      (neg_le_neg (Real.log_le_log (by linarith) (by linarith : 1-b ≤ 1-a))))

lemma potential_step (ha : 0 < a) (hb : b < 1) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (ab : a ≤ b) (short : -log (min a (1-a))*r ≤ 1)
    (gain : a + min a (1-a)*(-log (min a (1-a)))*r/128 ≤ b) :
    potential a + r/256 ≤ potential b := by
  by_cases left : a ≤ 1/2
  · rw [min_eq_left (by linarith : a ≤ 1-a)] at gain short
    by_cases right : b ≤ 1/2
    · have ia := inner_log ha left
      have ib := inner_log (ha.trans_le ab) right
      have step := log_growth (y := b) ha
        (r := -log a*r/128) ⟨by nlinarith [hr.1],by linarith⟩ (by linarith)
      have bound : r/256 ≤ (-log a - -log b)/(-log a) :=
        (le_div_iff₀ (by linarith)).mpr (by linarith)
      have e := log_secant (show 0 < -log b by linarith) (show 0 < -log a by linarith)
      rw [potential,ite_eq_left left,potential,ite_eq_left right]; linarith
    · rw [potential,ite_eq_left left,potential,ite_eq_right right]
      linarith [outer_log ha left,outer_log (show 0 < 1-b by linarith) (by linarith),hr.2]
  · rw [min_eq_right (by linarith : 1-a ≤ a)] at gain
    have xa : 0 < 1-a := by linarith
    have xb : 0 < 1-b := by linarith
    have ia := inner_log xa (by linarith)
    have ib := inner_log xb (by linarith)
    have e := log_secant xb xa
    have diff : (-log (1-a))*r/128 ≤ ((1-a)-(1-b))/(1-a) :=
      (le_div_iff₀ xa).mpr (by linarith)
    have step := log_growth (y := -log (1-b)) (show 0 < -log (1-a) by linarith)
      (r := r/128)
      ⟨by linarith [hr.1],by linarith [hr.2]⟩ (by linarith)
    rw [potential,ite_eq_right left,potential,ite_eq_right (by linarith : ¬b ≤ 1/2)]
    linarith

lemma log_bound {u : ℕ} (mass : floorMass u/16 ≤ x) : -log x ≤ (depth u:ℝ)+4 := by
  have p : (1/2:ℝ)^(depth u+4) ≤ x := by rw [pow_add]; unfold floorMass at mass; linarith
  have g := Real.log_le_log (by positivity) p
  rw [Real.log_pow,one_div,Real.log_inv] at g
  push_cast at g
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show (0:ℝ) ≤ depth u by positivity]

lemma potential_range {u : ℕ} (start : floorMass u/4 ≤ a) (stop : a < 1-floorMass u/16) :
    -log ((depth u:ℝ)+4) ≤ potential a ∧ potential a ≤ 4 + log ((depth u:ℝ)+4) := by
  have pos := floorMass_pos u
  have p := Real.log_nonneg (show 1 ≤ (depth u:ℝ)+4 by linarith [show (0:ℝ) ≤ depth u by positivity])
  have price (x : ℝ) (mass : floorMass u/16 ≤ x) (small : x ≤ 1/2) :
      -1 ≤ log (-log x) ∧ log (-log x) ≤ log ((depth u:ℝ)+4) := by
    have xp : 0 < x := by linarith
    exact ⟨outer_log xp small,Real.log_le_log (by linarith [inner_log xp small]) (log_bound mass)⟩
  unfold potential; split
  · rename_i e; obtain ⟨l,h⟩ := price a (by linarith) e; constructor <;> linarith
  · obtain ⟨l,h⟩ := price (1-a) (by linarith) (by linarith); constructor <;> linarith

end
end GeodesicConsensus

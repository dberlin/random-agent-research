module

public import Reset
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace GeodesicConsensus
open Real Finset
noncomputable section
variable {A t p : ℝ} {h j N d : ℕ}

lemma mask_decay (ht : t ≤ 1) (budget : (d:ℝ) ≤ N*t) :
    (1-t)^N ≤ (1/2:ℝ)^d := by
  have e : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  calc
    _ ≤ Real.exp (-t)^N := pow_le_pow_left₀ (sub_nonneg.mpr ht) (Real.one_sub_le_exp_neg _) _
    _ ≤ Real.exp (-1)^d := by rw [← exp_nat_mul,← exp_nat_mul,Real.exp_le_exp]; linarith
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le e _

lemma allowance_small (ht : t ∈ Set.Ioo (0:ℝ) 1) (hA : 0 ≤ A) (tiny : A*t ≤ 1/64)
    (mass : (1/2:ℝ)^(4*h) ≤ p) (hj : (8:ℝ) ≤ j*t) (hN : 32*((h:ℝ)+1) ≤ N*t) :
    allowance A t p (4*h+4) N j ≤ p/2 := by
  have pos : 0 < p := lt_of_lt_of_le (by positivity) mass
  have entry := mul_le_mul_of_nonneg_right tiny pos.le
  have union : A*(t+(1-t)*t)*p ≤ (2/64)*p := by
    apply mul_le_mul_of_nonneg_right _ pos.le
    nlinarith [mul_nonneg hA (sq_nonneg t)]
  have miss := mask_decay ht.2.le (N := j) (d := 8) (by norm_num; exact hj)
  have pack : (1/2:ℝ)^(4*h+4) ≤ p/16 := by rw [pow_add]; linarith
  have sparse : (2:ℝ)^(4*h+4)*(1-t/2)^N ≤ 1/16 := by
    have dec := mask_decay (t := t/2) (by linarith [ht.2]) (N := N) (d := 4*h+4+4)
      (by push_cast; linarith [show (0:ℝ) ≤ h by positivity])
    refine (mul_le_mul_of_nonneg_left dec (by positivity : (0:ℝ) ≤ 2^(4*h+4))).trans_eq ?_
    rw [pow_add _ (4*h+4) 4,← mul_assoc,← mul_pow]
    norm_num
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right miss pos.le,mul_le_mul_of_nonneg_right sparse pos.le]

lemma signature_count {l : ℕ} (hl : l ≤ N) (size : N+j+1 ≤ 2^d) :
    (((l+j).choose (l-j)):ℝ) ≤ (2:ℝ)^(d*(2*j)) := by
  have e : l-j ≤ l+j := by omega
  rw [← Nat.choose_symm e,pow_mul]
  have step : (l+j)^(l+j-(l-j)) ≤ (2^d)^(2*j) := by
    refine le_trans (Nat.pow_le_pow_left (show l+j ≤ 2^d by omega) _) ?_
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast le_trans (Nat.choose_le_pow _ _) step

lemma signature_gap (ht : t ∈ Set.Ioc (0:ℝ) (1/2)) (hp : 0 < p)
    (size : N+j+1 ≤ 2^d) (room : (↑(j+d+d*(2*j)+2):ℝ) ≤ (h:ℝ)*(t/2))
    (l : ℕ) (hl : l ≤ N) :
    ((1/2:ℝ)^h)^(t/2)*(((l+j).choose (l-j):ℝ)*p) <
      (1-t)^(l-(l-j))*(p/(2*(N+1:ℝ))) := by
  let e := d*(2*j)
  have small : ((1/2:ℝ)^h)^(t/2) ≤ (1/2:ℝ)^(j+d+e+2) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) room
  have keep : (1/2:ℝ)^j ≤ (1-t)^(l-(l-j)) := by
    refine le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show l-(l-j) ≤ j by omega)) ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [ht.2]) _
  have bound : (N:ℝ)+1 ≤ 2^d := by exact_mod_cast (show N+1 ≤ 2^d by omega)
  calc
    _ ≤ (1/2:ℝ)^(j+d+e+2)*(2^e*p) :=
      mul_le_mul small (mul_le_mul_of_nonneg_right (signature_count hl size) hp.le) (by positivity) (by positivity)
    _ = (1/2:ℝ)^j*(p/(4*2^d)) := by
      simp only [pow_add,one_div,inv_pow]; field_simp; norm_num
    _ < (1/2:ℝ)^j*(p/(2*(N+1:ℝ))) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact div_lt_div_of_pos_left hp (by positivity) (by linarith [show (0:ℝ) < 2^d by positivity])
    _ ≤ _ := mul_le_mul_of_nonneg_right keep (by positivity)

/-- Reset from density 2^(-4h) to above 2^(-h). Only the numerical sizes of
the rate and the two integer cutoffs enter; all event estimates are internal. -/
theorem Refresh.restore {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {D : Word I → Finset I}
    (plan : Refresh L D A) (ht : t ∈ Set.Ioc (0:ℝ) (1/2)) (hA : 0 ≤ A) (tiny : A*t ≤ 1/64)
    (hj : (8:ℝ) ≤ j*t) (hN : 32*((h:ℝ)+1) ≤ N*t)
    (size : N+j+1 ≤ 2^d) (room : (↑(j+d+d*(2*j)+2):ℝ) ≤ (h:ℝ)*(t/2))
    (mass : (1/2:ℝ)^(4*h) ≤ density L) :
    ∃ S : Finset I, S.card ≤ N ∧ ∃ a, (1/2:ℝ)^h < density (cylinder L S a) := by
  have range : t ∈ Set.Ioo (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
  exact plan.reset range ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    (allowance_small range hA tiny mass hj hN)
    (signature_gap ht (lt_of_lt_of_le (by positivity) mass) size room)

/-- Dyadic inverse rate, entropy threshold and maximum signs paid per reset. -/
def scale (u : ℕ) := 2^u
def depth (u : ℕ) := 1024*(scale u)^2*(u+1)
def signCost (u : ℕ) := 32*(depth u+1)*scale u

lemma scale_lower (u : ℕ) : u+1 ≤ scale u := by
  unfold scale
  induction u with
  | zero => simp
  | succ u ih => rw [pow_succ]; omega

lemma reset_capacity (u : ℕ) : signCost u + 8*scale u + 1 ≤ 2^(20+4*u) := by
  have h := scale_lower u
  have one : 1 ≤ scale u := by omega
  have pos : 0 < scale u := one
  have bound := Nat.mul_le_mul_left (32768*(scale u)^3) h
  have big : scale u ≤ (scale u)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide)
  rw [pow_add,Nat.mul_comm 4 u,pow_mul]
  change _ ≤ 1048576 * (scale u)^4
  unfold signCost depth
  nlinarith only [bound,big,one]

lemma reset_room (u : ℕ) :
    (↑(8*scale u+(20+4*u)+(20+4*u)*(2*(8*scale u))+2):ℝ) ≤
    (depth u:ℝ)*((1/(scale u:ℝ))/2) := by
  have low : (1:ℝ) ≤ scale u := by exact_mod_cast (show 1 ≤ scale u from le_trans (by omega) (scale_lower u))
  have pos : (0:ℝ) < scale u := by linarith
  unfold depth
  push_cast
  rw [show 1024*(scale u:ℝ)^2*(u+1)*((1/(scale u:ℝ))/2) = 512*(scale u:ℝ)*(u+1) by field_simp; ring]
  nlinarith [show 0 ≤ (u:ℝ) by positivity]

/-- At the dyadic rate the density reset needs only the original mass and
the numerical alignment price, with no tail or overlap hypotheses. -/
theorem Refresh.dyadic {I : Type} [DecidableEq I] [Fintype I] {L : Set (Word I)} {D : Word I → Finset I}
    (plan : Refresh L D A) {u : ℕ} (hu : 1 ≤ u) (hA : 0 ≤ A) (wide : 64*A ≤ scale u)
    (mass : (1/2:ℝ)^(4*depth u) ≤ density L) :
    ∃ S : Finset I, S.card ≤ signCost u ∧ ∃ a, (1/2:ℝ)^depth u < density (cylinder L S a) := by
  have lower : (2:ℝ) ≤ scale u := by
    exact_mod_cast (show 2 ≤ scale u from le_trans (by omega) (scale_lower u))
  have pos : (0:ℝ) < scale u := by linarith
  apply plan.restore (t := 1/(scale u:ℝ)) _ hA _ _ _ (reset_capacity u) (reset_room u) mass
  · exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) lower⟩
  · rw [← mul_div_assoc,div_le_iff₀ pos]; linarith
  · push_cast; field_simp; exact le_rfl
  · unfold signCost; push_cast; field_simp; exact le_rfl

end
end GeodesicConsensus

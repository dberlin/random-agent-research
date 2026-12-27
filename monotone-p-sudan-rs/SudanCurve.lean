module
public import SudanFolded
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
open Finset Real
namespace Sudan.Curve

/-- The interpolation space consists of one Riemann–Roch space at every
Y-degree. The effective-divisor dimension bound implies the exact constant
4 for every multiplicity. No implicit lower bound on a/m. -/
theorem interpolation {m r a M : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (dim : ℕ → ℕ) (eff : ∀ n, dim n ≤ n+1)
    (count : M*(r+1).choose 2 < ∑ b ∈ range ((r*m-1)/a+1), dim (r*m-1-b*a)) :
    M*min a m ≤ 4*m^2 := by
  let t := (r*m-1)/a
  have cap : M*(r+1).choose 2 ≤ (t+1)*(r*m) := by
    refine count.le.trans ?_
    calc
      _ ≤ ∑ _b ∈ range (t+1), r*m := by
        apply sum_le_sum
        intro b _
        have : 0 < r*m := by positivity
        exact (eff _).trans (by omega)
      _ = _ := by simp
  have side : (t+1)*min a m ≤ 2*(r*m) := by
    have e : t*min a m ≤ r*m-1 := (Nat.mul_le_mul_left _ (min_le_left a m)).trans (Nat.div_mul_le_self _ _)
    have : m ≤ r*m := Nat.le_mul_of_pos_left _ hr
    rw [Nat.add_mul,one_mul]; omega
  have ec : r^2 ≤ 2*(r+1).choose 2 := by simpa using Folded.equation_count r 1
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  calc
    _ ≤ 2*(r+1).choose 2 * (M*min a m) := Nat.mul_le_mul_right _ ec
    _ = 2*(M*(r+1).choose 2)*min a m := by ring
    _ ≤ 2*((t+1)*(r*m))*min a m := by gcongr
    _ = 2*(r*m)*((t+1)*min a m) := by ring
    _ ≤ 2*(r*m)*(2*(r*m)) := Nat.mul_le_mul_left _ side
    _ = _ := by ring

/-- Extract the key product inequality, tracking both big-O constants.
D bounds pN/M, c lower bounds the logarithmic budget per ℓ log Q. -/
theorem product_bound {m Q M a κ p C c D L ℓ : ℝ}
    (mp : 0 < m) (ap : 0 < a) (hp : 0 < p) (cp : 0 < c)
    (dp : 0 < D) (lp : 0 ≤ L) (hc : 1 ≤ C) (cap : κ ≤ Q/2)
    (count : M * min a m ≤ 4*m^2) (density : p*m*Q ≤ D*M)
    (cost : c*ℓ*log Q ≤ L) (robust : C*L/p ≤ κ) :
    min a m * (ℓ * log Q) ≤ (2*D/c)*m := by
  have j : c*ℓ*log Q ≤ Q/2*p :=
    cost.trans ((le_mul_of_one_le_left lp hc).trans ((div_le_iff₀ hp).mp (robust.trans cap)))
  apply le_of_mul_le_mul_left _ (show 0 < 2*c*m by positivity)
  calc
    _ = 2*(min a m)*m*(c*ℓ*log Q) := by ring
    _ ≤ 2*(min a m)*m*(Q/2*p) := mul_le_mul_of_nonneg_left j (by positivity)
    _ = p*m*Q*min a m := by ring
    _ ≤ D*M*min a m := mul_le_mul_of_nonneg_right density (by positivity)
    _ = D*(M*min a m) := by ring
    _ ≤ D*(4*m^2) := mul_le_mul_of_nonneg_left count dp.le
    _ = _ := by field_simp; norm_num

/-- Numerical projection of the AG hypotheses. `points` is exactly the
Hasse–Weil point bound after removing P∞ (Stichtenoth [19]); no estimate
such as m = O(g √Q) is imposed near genus zero. -/
structure Frame (Q m g a ℓ R : ℝ) : Prop where
  field : 2 ≤ Q
  length : 1 ≤ m
  width : 1 ≤ ℓ
  genus : 0 ≤ g
  rr : 2*g-1+2*ℓ ≤ a
  points : m ≤ Q + 2*g*√Q
  pos : 0 < R
  balance : min a m * (ℓ*log Q) ≤ R*m

namespace Frame
variable {Q m g a ℓ R : ℝ} (f : Frame Q m g a ℓ R)
include f

theorem log_pos : 1/2 ≤ log Q := by
  linarith [log_le_log (by norm_num : (0:ℝ)<2) f.field,log_two_gt_d9]

theorem long_divisor (large : m ≤ a) : ℓ ≤ 2*R := by
  have b := f.balance
  rw [min_eq_right large, mul_comm R] at b
  have v := le_of_mul_le_mul_left b (by linarith [f.length])
  nlinarith [f.log_pos, f.width]

theorem square (small : a < m) : ℓ^2*log Q ≤ R*m := by
  have b := f.balance
  rw [min_eq_left small.le] at b
  have l := f.width
  have q := f.log_pos
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (show ℓ ≤ a by linarith [f.rr,f.genus]) (by positivity)).trans b

theorem genus_bound (small : a < m) (many : 2*Q < m) : ℓ*log Q ≤ 2*R*√Q := by
  have b := f.balance
  rw [min_eq_left small.le] at b
  have l := f.width
  have q := f.log_pos
  have e : m ≤ 2*a*√Q := by
    have h := mul_le_mul_of_nonneg_right (show 2*g ≤ a by linarith [f.rr]) (sqrt_nonneg Q)
    linarith [f.points]
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith [f.length])
  calc
    _ ≤ 2*a*√Q*(ℓ*log Q) := mul_le_mul_of_nonneg_right e (by positivity)
    _ = 2*√Q*(a*(ℓ*log Q)) := by ring
    _ ≤ 2*√Q*(R*m) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by ring

theorem short_log (h : m ≤ Q^2) : log (m*Q) ≤ 3*log Q := by
  have q := f.field
  have l := f.length
  have z := log_le_log (by positivity : 0 < m*Q) (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← pow_succ, log_pow] at z
  exact_mod_cast z

/-- Near or below the projective line scale, the fourth power loses
exactly two logarithms. -/
theorem few_points (small : a < m) (few : m ≤ 2*Q) :
    ℓ^4 * log (m*Q)^2 ≤ 18*R^2*(m*Q) := by
  have q := f.field
  have l := f.length
  have logn : 0 ≤ log (m*Q) := log_nonneg (by nlinarith)
  have e := f.short_log (few.trans (by nlinarith))
  calc
    _ ≤ ℓ^4 * (3*log Q)^2 := by gcongr
    _ = 9*(ℓ^2*log Q)^2 := by ring
    _ ≤ 9*(R*m)^2 := by
      have := f.log_pos
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (f.square small) 2) (by norm_num)
    _ = 9*R^2*m*m := by ring
    _ ≤ 9*R^2*m*(2*Q) := mul_le_mul_of_nonneg_left few (by positivity)
    _ = _ := by ring

/-- Above 2Q there is a third logarithm. For m > Q² we use
log(m/Q²) ≤ 3 (m/Q²)^(1/3), retaining a uniform numerical constant. -/
theorem many_points (small : a < m) (many : 2*Q < m) :
    ℓ^4 * log (m*Q)^3 ≤ (108*R^3+23328*R^4)*(m*Q) := by
  have q := f.field
  have l := f.length
  have w := f.width
  have r := f.pos
  have logq := f.log_pos
  have logn : 0 ≤ log (m*Q) := log_nonneg (by nlinarith)
  have qp : 0 < Q := by linarith
  have mp : 0 < m := by linarith
  have g1 := f.genus_bound small many
  rcases le_or_gt m (Q^2) with close | far
  · have e := f.short_log close
    calc
      _ ≤ ℓ^4 * (3*log Q)^3 := by gcongr
      _ = 27*(ℓ^2*log Q)*(ℓ*log Q)^2 := by ring
      _ ≤ 27*(R*m)*(2*R*√Q)^2 := mul_le_mul (mul_le_mul_of_nonneg_left (f.square small) (by norm_num))
          (pow_le_pow_left₀ (by positivity) g1 2) (by positivity) (by positivity)
      _ = 108*R^3*(m*Q) := by rw [mul_pow,sq_sqrt qp.le]; ring
      _ ≤ _ := by rw [add_mul]; exact le_add_of_nonneg_right (by positivity)
  · let z := exp (log (m/Q^2)/3)
    have big : 1 ≤ m/Q^2 := (one_le_div (by positivity)).mpr far.le
    have zp : 1 ≤ z := one_le_exp (by exact div_nonneg (log_nonneg big) (by norm_num))
    have cube : z^3 = m/Q^2 := by
      unfold z
      rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(log (m/Q^2)/3) = log (m/Q^2) by push_cast; ring]
      exact exp_log (by positivity)
    have ln : log (m*Q) ≤ 9*log Q*z := by
      have j : log (m/Q^2)/3 + 1 ≤ z := add_one_le_exp _
      rw [log_div mp.ne' (by positivity),log_pow] at j
      rw [log_mul mp.ne' qp.ne']
      push_cast at j
      nlinarith
    have bound : ℓ^4*log Q^3 ≤ 32*R^4*Q^2 := by
      have e := pow_le_pow_left₀ (by positivity) g1 4
      rw [mul_pow,mul_pow,show (√Q)^4 = Q^2 by rw [show 4=2*2 by decide,pow_mul,sq_sqrt qp.le]] at e
      nlinarith [mul_le_mul_of_nonneg_left logq (by positivity : 0 ≤ ℓ^4*log Q^3)]
    calc
      _ ≤ ℓ^4*(9*log Q*z)^3 := by gcongr
      _ = 729*(ℓ^4*log Q^3)*z^3 := by ring
      _ ≤ 729*(32*R^4*Q^2)*z^3 := by gcongr
      _ = 23328*R^4*m := by rw [cube]; field_simp; ring
      _ ≤ 23328*R^4*m*Q := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := by rw [mul_assoc,add_mul]; exact le_add_of_nonneg_left (by positivity)

end Frame
end Sudan.Curve

import WireInduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Numerical induction. `t` is the slack scale and `a` is the base wire
excess. `z,k,e` below are powers of `a`, not their logarithms. -/
noncomputable section
namespace Wire
open Finset Real Filter
open scoped Classical BigOperators Topology

def denominator : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, Z, K, E => Z+2+E+K
  | d+1, Z, K, E => denominator d (Z+2*K) (1+Z+K) (E+K)

def D (depth : ℕ) := denominator (depth-2) 0 1 0

lemma den_ge (d Z K E : ℕ) : Z+2+E+K ≤ denominator d Z K E := by
  induction d generalizing Z K E with
  | zero => exact le_rfl
  | succ d ih => rw [denominator]; exact le_trans (by omega) (ih (Z+2*K) (1+Z+K) (E+K))

lemma rate_le {t x : ℝ} (ht : 1 ≤ t) (hx : 1 ≤ x) (hq : 2 * exp (-(t^2)/2) * x ≤ 1) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ) ≤ 2*x^2 ∧ rate t L ≤ 25*t/x := by
  let L := ⌈x^2⌉₊
  have l : x^2 ≤ (L:ℝ) := Nat.le_ceil _
  have lu : (L:ℝ) ≤ 2*x^2 := by nlinarith [Nat.ceil_lt_add_one (show 0 ≤ x^2 by positivity)]
  have lp : 0 < (L:ℝ) := by nlinarith
  have xp : 0 < x := by linarith
  have r : x ≤ √(L:ℝ) := Real.le_sqrt_of_sq_le l
  refine ⟨L,Nat.cast_pos.mp lp,lu,?_⟩
  unfold rate; rw [div_le_div_iff₀ lp xp]
  have h : √(L:ℝ) * x ≤ L := by
    simpa [Real.mul_self_sqrt lp.le] using mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg (L:ℝ))
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left (hq.trans ht) lp.le]

private lemma budget_decay {t T R e : ℝ} (ht : 100 ≤ t) (hT : 1 ≤ T) (he : 1 ≤ e)
    (h1 : T/R = e*t^2) (h2 : 3*t*e ≤ T) :
    exp (-T/R) + exp (1+t*(10*T)) * exp (-(20*t*T)) ≤ exp (-(3*t*e)) := by
  have p : 0 < t := by linarith
  have a : 3*t*e + 1 ≤ e*t^2 := by
    have hh : 4*t ≤ t^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ e by linarith),
      one_le_mul_of_one_le_of_one_le (show 1 ≤ t by linarith) he]
  have c : 1+t*(10*T) + -(20*t*T) ≤ -T/R := by
    rw [neg_div,h1]
    nlinarith only [mul_le_mul_of_nonneg_left h2 p.le,
      one_le_mul_of_one_le_of_one_le (show 1 ≤ t by linarith) hT]
  rw [← Real.exp_add]
  calc
    _ ≤ exp 1 * exp (-T/R) := by
      linarith only [exp_le_exp.mpr c, mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-T/R)).le]
    _ ≤ _ := by rw [← Real.exp_add,neg_div,h1]; exact exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 1800000 in
theorem scales (d Z K E : ℕ) (a b t F β H : ℝ) (hK : 1 ≤ K)
    (ha : t^8 ≤ a) (hb : a^(denominator d Z K E) ≤ b)
    (hF : 1 ≤ F) (ht : 1000000 * F * 8^d ≤ t) (hβ : b ≤ F*β)
    (hh : 0 ≤ H) (hH : H ≤ exp t)
    (hq : 2 * exp (-(t^2)/2) * b ≤ 1)
    (herr : (b*a/t^7) * err (2*b) t ≤ 1/16) :
    Budget (2*b) (b*a/t^7) t β H d (b/(F*a^Z)) (a^K/t^4) (exp (-(3*t*a^E))) := by
  induction d generalizing Z K E F
  all_goals
    have f0 : 0 < F := by linarith
    have ft : 1000000 * F ≤ t := by
      exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans ht
    have t0 : 100 ≤ t := by linarith
    have tp : 0 < t := by linarith
    have t1 : 1 ≤ t := by linarith
    have a1 : 1 ≤ a := (one_le_pow₀ t1).trans ha
    have ap : 0 < a := by linarith
    let z := a^Z
    let k := a^K
    let e := a^E
    let T := e*k/t^2
    let R := k/t^4
    let m := b/(F*z)
    let W := b*a/t^7
    have z1 : 1 ≤ z := one_le_pow₀ a1
    have e1 : 1 ≤ e := one_le_pow₀ a1
    have ak : a ≤ k := by simpa using pow_le_pow_right₀ a1 hK
    have k1 := a1.trans ak
    have kp : 0 < k := by linarith
    have ep : 0 < e := by linarith
    have zp : 0 < z := by linarith
    have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
    have βp : 0 < β := pos_of_mul_pos_right (bp.trans_le hβ) f0.le
    have T1 : 3*t*e ≤ T := by
      unfold T; rw [le_div_iff₀ (by positivity)]
      have h3 : 3*t^3 ≤ k := by
        apply le_trans _ (ha.trans ak)
        calc
          _ ≤ t*t^3 := by gcongr; linarith
          _ = t^4 := by ring
          _ ≤ _ := pow_le_pow_right₀ t1 (by decide)
      linarith only [mul_le_mul_of_nonneg_left h3 ep.le]
    have T2 : 1 ≤ T := (one_le_mul_of_one_le_of_one_le (by linarith) e1).trans T1
    have T0 : 0 < T := by linarith
    have R0 : 0 < R := by unfold R; positivity
    have dec := budget_decay t0 T2 e1 (show T/R=e*t^2 by unfold T R; field_simp) T1
    have W0 : 0 < W := by unfold W; positivity
    have tail : W * err (2*b) t ≤ T/16 := herr.trans (by linarith)
  case zero =>
    have size : z*a^2*e*k ≤ b := by simpa only [denominator,pow_add] using hb
    have ab : a ≤ b := by
      apply le_trans _ size
      calc
        a ≤ a^2 := by nlinarith
        _ ≤ z*a^2 := le_mul_of_one_le_left (by positivity) z1
        _ ≤ _ := (le_mul_of_one_le_right (by positivity) e1).trans (le_mul_of_one_le_right (by positivity) k1)
    obtain ⟨L,hl,lu,lr⟩ := rate_le t1 a1 ((mul_le_mul_of_nonneg_left ab (by positivity)).trans hq)
    have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
    have dim : 100*t*T*L ≤ m := by
      unfold m T; rw [le_div_iff₀ (by positivity)]
      apply le_trans _ size
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right lu f0.le,
        mul_le_mul_of_nonneg_left ft (sq_nonneg a),mul_nonneg f0.le (sq_nonneg a)]
    have time : 16*L ≤ m := (mul_le_mul_of_nonneg_right (show 16 ≤ 100*t*T by nlinarith) lp.le).trans dim
    refine ⟨L,T,hl,T0,R0,time,?_,?_⟩
    · have u := mul_le_mul_of_nonneg_left lr (show 0 ≤ (10*T/β)*W by positivity)
      have v : (10*T/β)*W*(25*t/a) ≤ T/8 := by
        unfold W; field_simp
        have ht6 : 2000 * F ≤ t^6 := by linarith [show t ≤ t^6 by simpa using pow_le_pow_right₀ t1 (show 1 ≤ 6 by decide)]
        linarith only [mul_le_mul_of_nonneg_left hβ (by norm_num : (0:ℝ) ≤ 2000),mul_le_mul_of_nonneg_left ht6 βp.le]
      change (10*T/β)*W*rate t L + W*err (2*b) t ≤ T/4
      linarith only [u,v,tail,T0]
    · apply le_trans _ dec
      apply add_le_add le_rfl; apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply (mul_le_mul_of_nonneg_right hH (exp_pos _).le).trans
      rw [← Real.exp_add,exp_le_exp]
      have dl := (le_div_iff₀ lp).mpr dim
      change t + -(m/L/2)/2 ≤ -(20*t*T)
      nlinarith only [dl,mul_le_mul_of_nonneg_left T2 tp.le,tp]
  case succ d ih =>
    have hb' : a^(denominator d (Z+2*K) (1+Z+K) (E+K)) ≤ b := hb
    have size : z*k^2*a^2*(e*k)*(a*z*k) ≤ b := by
      have h := (pow_le_pow_right₀ a1 (den_ge d (Z+2*K) (1+Z+K) (E+K))).trans hb'
      simpa only [pow_add,pow_one,pow_mul,mul_comm 2 K] using h
    have small : z*k^2*e*k ≤ b := by
      apply le_trans _ size
      rw [mul_assoc (z*k^2) e k]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ a1))
        (by positivity)).trans (le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 z1) k1))
    have kb : k ≤ b := (le_mul_of_one_le_left kp.le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le z1 (one_le_pow₀ k1)) e1)).trans small
    obtain ⟨L,hl,lu,lr⟩ := rate_le t1 k1 ((mul_le_mul_of_nonneg_left kb (by positivity)).trans hq)
    have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
    have dim : 40*T*L ≤ m := by
      unfold T m; rw [le_div_iff₀ (by positivity)]; apply le_trans _ small
      field_simp
      linarith only [mul_le_mul_of_nonneg_right lu f0.le, mul_le_mul_of_nonneg_left ft (sq_nonneg k),
        mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith) (sq_nonneg k),mul_nonneg f0.le (sq_nonneg k)]
    have time : 16*L ≤ m := (mul_le_mul_of_nonneg_right (show 16 ≤ 40*T by linarith) lp.le).trans dim
    let C := a*z*k/t^4
    have cp : 0 < C := by unfold C; positivity
    have next := ih (Z+2*K) (1+Z+K) (E+K) (8*F) (by omega) hb' (by linarith)
      (by rw [pow_succ] at ht; linarith) (by nlinarith)
    simp only [pow_add,pow_one,mul_comm 2 K,pow_mul] at next
    refine ⟨L,T,_,C,_,hl,T0,R0,cp,?_,time,dim,?_,?_,?_,next⟩
    · positivity
    · change 4*L*(b/(8*F*(z*k^2))) ≤ m
      unfold m; field_simp; linarith
    · have a₀ := mul_le_mul_of_nonneg_left lr (show 0 ≤ 80*T*R by positivity)
      have b₀ := mul_le_mul_of_nonneg_left lr (show 0 ≤ (40*T*L/m/C)*W by unfold m; positivity)
      have a₂ : 80*T*R*(25*t/k) ≤ T/16 := by
        unfold R; field_simp; nlinarith [show 100^3 ≤ t^3 by gcongr]
      have b₂ : (40*T*L/m/C)*W*(25*t/k) ≤ T/16 := by
        unfold W C m; field_simp
        linarith only [mul_le_mul_of_nonneg_right lu f0.le, mul_le_mul_of_nonneg_left ft (sq_nonneg k),
          mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith) (sq_nonneg k),mul_nonneg f0.le (sq_nonneg k)]
      change 80*T*R*rate t L + (40*T*L/m/C)*W*rate t L + W*err (2*b) t ≤ T/4
      linarith only [a₀,b₀,a₂,b₂,tail,T0]
    · apply le_trans _ dec
      apply add_le_add le_rfl; apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [exp_le_exp,neg_le_neg_iff]
      change 20*t*T ≤ 3*t*(e*k)
      unfold T; field_simp; nlinarith

#print axioms scales
end Wire

import Resources
import Terminal
open Finset SharedSummaries Real
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b u B l h s : ℕ} {R δ : ℝ}

private theorem gamma_decay : γ ≤ exp (-1/100) := by
  refine le_trans ?_ (add_one_le_exp _)
  unfold γ; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem terminal_cost (hb : (b:ℝ) ≤ exp B) (hB : (1000:ℝ) ≤ B) (hu : B ≤ u)
    (hl : l = u^2) (hh : h = l*B^2) (hs : s = l*B^4)
    (hr : (u:ℝ)^8 ≤ R) :
    (2*(b:ℝ))^l * cellCost b (s-l) h R ≤ exp (-(u:ℝ))/2 := by
  have hu' : (B:ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (1000:ℝ) ≤ u := hB.trans hu'
  have up : (0:ℝ) < u := by linarith
  have bp : (0:ℝ) < B := by linarith
  have rp : 1 ≤ R := (one_le_pow₀ (by linarith : (1:ℝ) ≤ u)).trans hr
  have l' : (l:ℝ) = (u:ℝ)^2 := by exact_mod_cast hl
  have h' : (h:ℝ) = (l:ℝ)*B^2 := by exact_mod_cast hh
  have s' : (s:ℝ) = (l:ℝ)*B^4 := by exact_mod_cast hs
  have lp : (1:ℝ) ≤ l := by rw [l']; exact one_le_pow₀ (by linarith)
  have sl : l ≤ s := by
    have hp : (1:ℝ) ≤ (B:ℝ)^4 := one_le_pow₀ (by linarith)
    exact_mod_cast show (l:ℝ) ≤ s by rw [s']; exact le_mul_of_one_le_right (by positivity) hp
  have small : 2*(h:ℝ)/R ≤ exp (-1/2) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ (by linarith : 0 < R),h',l']
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le hu' 2) (sq_nonneg (u:ℝ))
    linarith only [e,hr,gap h1 4 8 (by decide),pow_pos up 4]
  have second : (b:ℝ)^(2*h)*(64*b*γ^(s-l))/R^h ≤ exp (-(h:ℝ)/2) := by
    apply (div_le_self (by have := gamma_pos; positivity) (one_le_pow₀ rp)).trans
    have pre := times_exp (power_exp hb (by positivity) (2*h))
      (times_exp (times_exp (exp_self 64) hb (by positivity))
        (power_exp gamma_decay gamma_pos.le (s-l)) (pow_nonneg gamma_pos.le _))
        (by have := gamma_pos; positivity)
    apply pre.trans
    rw [exp_le_exp,Nat.cast_sub sl,s']; push_cast; rw [h']
    have h2 := mul_le_mul_of_nonneg_left (gap hB 3 4 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
    have h3 := mul_le_mul_of_nonneg_left (gap hB 2 4 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
    have h4 := mul_le_mul_of_nonneg_left (gap hB 1 4 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
    have h5 := mul_le_mul_of_nonneg_left (gap hB 0 4 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
    linarith only [h2,h3,h4,h5,lp,hB,mul_le_mul_of_nonneg_right lp bp.le]
  have first : 2*(2*(h:ℝ))^h/R^h ≤ 2*exp (-(h:ℝ)/2) := by
    rw [mul_div_assoc,← div_pow,show -(h:ℝ)/2 = h*(-1/2:ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (power_exp small (div_nonneg (by positivity) (by linarith)) h) (by norm_num)
  have pref := times_exp (power_exp (times_exp two_exp hb (by positivity)) (by positivity) l)
    (times_exp (exp_self 72) (power_exp hb (by positivity) 2) (by positivity)) (by positivity)
  unfold cellCost
  rw [add_div,← mul_assoc]
  have hsum := add_le_add first second
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
  rw [show 2*exp (-(h:ℝ)/2) + exp (-(h:ℝ)/2) = 3*exp (-(h:ℝ)/2) by ring,
    le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_assoc _ _ 2,
    show 3*exp (-(h:ℝ)/2)*2 = 6*exp (-(h:ℝ)/2) by ring]
  apply (times_exp pref (times_exp (exp_self 6) (le_refl _) (exp_pos _).le) (by positivity)).trans
  rw [exp_le_exp,h']; push_cast
  have e1 := mul_le_mul_of_nonneg_left (gap hB 1 2 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
  have e2 := mul_le_mul_of_nonneg_left (gap hB 0 2 (by decide)) (Nat.cast_nonneg (α:=ℝ) l)
  have e3 : (u:ℝ) ≤ l := by rw [l']; nlinarith
  linarith only [e1,e2,e3,hu',lp,mul_le_mul_of_nonneg_right lp bp.le]

theorem end_scale (hb : (b:ℝ) ≤ exp B) (hB : (1000:ℝ) ≤ B) (hu : B ≤ u)
    (hr : (u:ℝ)^8 ≤ R) (hrb : R ≤ b) (hd : 4*δ*(B:ℝ)^4 ≤ 1) : Nonempty (EndStep b u δ R) := by
  have bp : 0 < B := by exact_mod_cast (show (0:ℝ) < B by linarith)
  have up : 0 < u := bp.trans_le hu
  have hu' : (B:ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (1000:ℝ) ≤ u := hB.trans hu'
  refine ⟨⟨u^2*B^4,u^2,u^2*B^2,4*u,⟨by positivity,by positivity,
    Nat.le_mul_of_pos_right _ (by positivity),by positivity⟩,?_,terminal_cost hb hB hu rfl rfl rfl hr⟩⟩
  push_cast
  have hh : (u:ℝ)^2*B^4 ≤ (u:ℝ)^6 := by
    rw [show (u:ℝ)^6 = (u:ℝ)^2*u^4 by ring]
    gcongr
  have hs := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) u)
  have e := gap h1 7 8 (by decide)
  refine ⟨le_rfl,?_,?_,?_⟩
  · linarith only [hr,hrb,hs,e,pow_nonneg (Nat.cast_nonneg (α:=ℝ) u) 7]
  · linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (u:ℝ))]
  · linarith only [hr,hs,e,pow_nonneg (Nat.cast_nonneg (α:=ℝ) u) 7]

#print axioms end_scale
end AlignedCells

module
public import SharedSummaries.AndBound

@[expose] public section
noncomputable section
namespace SharedSummaries
open Finset Real

namespace AND

private def overhead (A C : ℝ) := |logb 2 288| + |logb 2 (144*C)| + A + 3

private theorem overhead_ge {A : ℝ} (hA : 0 ≤ A) (C : ℝ) : 1 ≤ overhead A C := by
  unfold overhead; linarith [abs_nonneg (logb 2 288),abs_nonneg (logb 2 (144*C))]

/-- One summand in the projected success estimate must pay for the
inverse-polynomial success probability. -/
private theorem dichotomy {A C : ℝ} (hC : 0 < C) {b m s : ℕ} (hb : 21 ≤ b)
    (h : (b:ℝ)^(-A) ≤ 72*(b:ℝ)^2 * (2 * (1 / (2:ℝ)^m) +
      C*b*(2:ℝ)^(τ*(s:ℝ)-β*(b:ℝ)))) :
    (m:ℝ) ≤ overhead A C * logb 2 b ∨ β*b ≤ τ*s + overhead A C * logb 2 b := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have bp : (0:ℝ) < b := by linarith
  have h2 : (1:ℝ)<2 := by norm_num
  have hl : 1 ≤ logb 2 b := (logb_self_eq_one h2).symm.le.trans
    ((logb_le_logb h2 (by norm_num) bp).mpr hb')
  have logpow : logb 2 ((b:ℝ)^(-A)) = -A * logb 2 b := by
    unfold logb; rw [log_rpow bp]; ring
  have hcases : (b:ℝ)^(-A) ≤ 288*(b:ℝ)^2/(2:ℝ)^m ∨
      (b:ℝ)^(-A) ≤ (144*C)*(b:ℝ)^3*(2:ℝ)^(τ*(s:ℝ)-β*(b:ℝ)) := by
    by_contra! hlt
    simp only [div_eq_mul_inv] at h hlt
    linarith only [h,hlt.1,hlt.2]
  unfold overhead
  rcases hcases with h1|h1
  · left
    have hh := (logb_le_logb h2 (by positivity) (by positivity)).mpr h1
    rw [logpow,logb_div (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_pow,logb_pow,logb_self_eq_one h2] at hh
    push_cast at hh
    nlinarith only [hh,hl,le_abs_self (logb 2 288),
      mul_le_mul_of_nonneg_left hl (abs_nonneg (logb 2 288)),
      mul_nonneg (abs_nonneg (logb 2 (144*C))) (show 0 ≤ logb 2 b by linarith)]
  · right
    have hh := (logb_le_logb h2 (by positivity) (by positivity)).mpr h1
    rw [logpow,logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_pow,logb_rpow (by norm_num) (by norm_num)] at hh
    push_cast at hh
    nlinarith only [hh,le_abs_self (logb 2 (144*C)),
      mul_le_mul_of_nonneg_left hl (abs_nonneg (logb 2 (144*C))),
      mul_nonneg (abs_nonneg (logb 2 288)) (show 0 ≤ logb 2 b by linarith)]

private def loss : ℝ := 2 + β/τ + 1/β + 1/τ

/-- Pick s so the rank retained in the output quotient strictly exceeds
L. If the count truncates to zero, the second alternative already bounds
b; no asymptotic argument about the sign of a floor is required. -/
private theorem optimize {b k : ℕ} {L : ℝ} (hl : 1 ≤ L)
    (h : ∀ s : ℕ, s ≤ k → ((b-(k-s):ℕ):ℝ) ≤ L ∨ β*b ≤ τ*s+L) :
    (1+β/τ)*(b:ℝ) ≤ k + loss*L := by
  have hβ := beta_pos
  have hτ := tau_pos
  have hL : 0 < L := by linarith
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hp : 0 < β/τ := by positivity
  have h1 : 0 < 1/β := by positivity
  have h2 : 0 < 1/τ := by positivity
  unfold loss
  by_cases hb : (b:ℝ) ≤ L
  · nlinarith only [hb,hL,hk,mul_le_mul_of_nonneg_left hb hp.le,mul_pos h1 hL,mul_pos h2 hL]
  by_cases hsmall : β*b ≤ L
  · have he : (b:ℝ) ≤ (1/β)*L := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hβ]; linarith
    have he' : β/τ*b ≤ (1/τ)*L := by
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by simpa using hsmall) hτ.le
    nlinarith only [he,he',hk,hL,mul_pos hp hL]
  let t := ⌊L⌋₊+1
  have ht : L < (t:ℝ) := by unfold t; push_cast; exact Nat.lt_floor_add_one _
  have hu : (t:ℝ) ≤ 2*L := by unfold t; push_cast; linarith [Nat.floor_le hL.le]
  have htb : t ≤ b := by
    unfold t; apply Nat.succ_le_of_lt
    exact_mod_cast ((Nat.floor_le hL.le).trans_lt (lt_of_not_ge hb))
  let s := k-(b-t)
  have hs : s ≤ k := Nat.sub_le _ _
  have hmt : (t:ℝ) ≤ ((b-(k-s):ℕ):ℝ) := by exact_mod_cast (show t ≤ b-(k-s) by unfold s; omega)
  have hd := (h s hs).resolve_left (not_le.mpr (ht.trans_le hmt))
  have hspos : 0 < s := by
    by_contra! he; rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero,zero_add] at hd
    exact hsmall hd
  have he : (s:ℝ) = (k:ℝ) - ((b:ℝ)-t) := by
    unfold s at hspos ⊢; rw [Nat.cast_sub (by omega : b-t ≤ k),Nat.cast_sub htb]
  have hv : β/τ*b ≤ (s:ℝ) + (1/τ)*L := by
    field_simp; linarith
  nlinarith only [he,hv,hu,mul_pos hp hL,mul_pos h1 hL]
end AND

/-- Theorem 3, exact recovery, with the sharp linear coefficient. The
constant multiplying log₂ b is independent of the circuit and input length. -/
theorem and_lower_bound (hw : WalshBound) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 21 ≤ b → ∀ {k : ℕ} (c : AndCircuit b k),
      (b:ℝ)^(-A) ≤ success b (fun x p => c.eval x = p) →
      (1+β/τ)*(b:ℝ) - K*Real.logb 2 b ≤ k := by
  obtain ⟨C,hC,hs⟩ := and_success hw
  have hK : 1 ≤ AND.overhead A C := AND.overhead_ge hA C
  refine ⟨AND.loss * AND.overhead A C, ?_, ?_⟩
  · have hβ := beta_pos; have hτ := tau_pos
    have : 0 < AND.overhead A C := by linarith
    unfold AND.loss; positivity
  intro b hb k c h
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hl : 1 ≤ logb 2 b := (logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
    ((logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hb')
  rw [sub_le_iff_le_add,mul_assoc]
  apply AND.optimize (one_le_mul_of_one_le_of_one_le hK hl)
  intro s hsk
  have he : (fun x p => c.eval x + p ∈ ({0} : Finset (Word b))) = (fun x p => c.eval x = p) := by
    funext x p; simp only [mem_singleton]
    have hn : -p = p := by funext i; exact CharTwo.neg_eq _
    rw [← eq_neg_iff_add_eq_zero,hn]
  have hu := hs b hb hsk c {0}
  rw [he,card_singleton,Nat.cast_one,sqrt_one,one_mul] at hu
  exact AND.dichotomy hC hb (h.trans hu)

#print axioms and_lower_bound
end SharedSummaries

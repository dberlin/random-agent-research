module
public import LiftedExpand
public import LiftedCombine
public import FrequencyRank
public import GoodPrime

/-! The lifted Fourier bound, uniform in every bin that fits two windows. -/
@[expose] public section
noncomputable section
namespace GrowingBudget
open Finset Real FreqModel
open scoped Classical

theorem lifted_moment {m t h d : ℕ} (A B : Finset (Fin m)) (hab : Disjoint A B)
    (horder : A.card ≤ B.card) (hta : B.card ≤ t*A.card) (ht : 0 < t) (hh : 0 < h)
    (hd : 21 ≤ d) (hfit : d ≤ binExp m t h) :
    ∑ z : Input m, (trace4 (lifted A B z (bin d) t))^h ≤
      (2:ℝ)^m * exp (2*((t:ℝ)*A.card+B.card)*h*log 2) * exp (24*t*h*log m) *
        (exp (-(h*(B.card:ℝ)/8*log 2)) + exp (((B.card:ℝ)-d)*log 2)) := by
  have hw : 4*(d*(4*t*h)) ≤ m := by
    rw [show 4*(d*(4*t*h)) = d*(16*t*h) by ring]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hfit
  have hdm := hfit.trans (Nat.div_le_self _ _)
  have hlm : 4*t*h ≤ m := by
    have := Nat.le_mul_of_pos_left (4*t*h) (show 0 < d by omega)
    omega
  have hp : ∀ q ∈ bin d, Nat.Prime q ∧ q ≤ 2^d := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
    refine ⟨h₂, (mem_Ioc.mp h₁).2.trans ?_⟩
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have ho : ∀ q ∈ bin d, Odd q := by
    intro q hq
    apply (hp q hq).1.odd_of_ne_two
    have hi : 2^(d-1) < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
    have : 2^1 ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have dens : 2^(d-1) ≤ 3*d*(bin d).card := by
    have h := dyadic_density (d-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at h
    exact h
  have hQ : 0 < (bin d).card := Nat.pos_of_ne_zero fun e => by simp [e] at dens
  obtain ⟨bad,hbad,hgood⟩ := good_primes A B horder hd
  have H := good_weight (t := t) (h := h) hp (by positivity) bad hta
    (digitCos A) (digitCos B) (digitCos_nonneg A) (digitCos_le_one A)
    (digitCos_nonneg B) (digitCos_le_one B)
    (fun q hq e => hgood q hq e A (Or.inl rfl)) (fun q hq e => hgood q hq e B (Or.inr rfl))
  refine (lifted_expand hab (fun q hq => (hp q hq).1) hQ t h).trans ?_
  rw [mul_assoc ((2:ℝ)^m * exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (numerical (b := B.card) hd hdm hlm ht hh dens)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at H
  exact (split_weight hp ho horder hw bad hbad).trans (add_le_add_left H _)

theorem fourier_estimate (m : ℕ) : FourierEstimate 24 m := by
  intro A B h t d hab ha horder hh _ hd
  have hb := ha.trans_le horder
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity : 0 < (B.card:ℝ) / A.card)
  have hta : B.card ≤ t*A.card := by
    have e : (B.card:ℝ)/A.card ≤ t := Nat.le_ceil _
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (A.card:ℝ))).mp e
  exact lifted_moment A B hab horder hta ht hh hd le_rfl

#print axioms lifted_moment
#print axioms fourier_estimate
end GrowingBudget

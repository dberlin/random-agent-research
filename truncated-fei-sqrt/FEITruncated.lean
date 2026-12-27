module

public import FEIMoment
public import FEIGibbs

/-! Truncated entropy and the high-degree influence refinement, in nats. -/

@[expose] public section
namespace FEI
noncomputable section
open Finset Real
variable {n : ℕ} {p : Spectrum n}

/-- Entropy contributed by sets of size at most `t`, including the empty set. -/
def lowEntropy (p : Spectrum n) (t : ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with (S.card : ℝ) ≤ t, p S * info (p S)

/-- High-degree coordinate influence. -/
def highMarginal (p : Spectrum n) (t : ℝ) (i : Fin n) : ℝ :=
  marginal (fun S => if t < (S.card : ℝ) then p S else 0) i

/-- Total high-degree influence, counting each set with its multiplicity. -/
def highInfluence (p : Spectrum n) (t : ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with t < (S.card : ℝ), (S.card : ℝ) * p S

private theorem count_marginals (p : Spectrum n) :
    influence p = ∑ S, (S.card : ℝ) * p S := by
  unfold influence marginal
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter]
  simp

private theorem marginal_nonneg (hp : ∀ S, 0 ≤ p S) (i : Fin n) : 0 ≤ marginal p i :=
  sum_nonneg fun S _ => ite_nonneg (hp S) le_rfl

/-- Collapse the omitted mass onto the empty atom, which affects no marginal. -/
private theorem part_entropy (hp : Law p) {q : Spectrum n} (hq : ∀ S, 0 ≤ q S)
    (hle : ∀ S, q S ≤ p S) (he : q ∅ = 0) :
    entropy q ≤ ∑ i, marginal q i * (1 + info (marginal q i)) := by
  let r : Spectrum n := fun S => q S + if S = ∅ then 1 - ∑ T, q T else 0
  have hm : ∑ S, q S ≤ 1 := (sum_le_sum fun S _ => hle S).trans_eq hp.2
  have hr : Law r := by
    constructor
    · exact fun S => add_nonneg (hq S) (ite_nonneg (sub_nonneg.mpr hm) le_rfl)
    · simp [r, sum_add_distrib]
  have heq : marginal r = marginal q := by
    funext i
    refine sum_congr rfl fun S _ => ?_
    by_cases h : S = ∅ <;> simp [r, h]
  have hb := entropy_marginal hr
  rw [heq] at hb
  refine le_trans ?_ hb
  refine sum_le_sum fun S _ => ?_
  by_cases h : S = ∅
  · subst S
    rw [he, zero_mul]
    have h1 : r ∅ ≤ 1 := (single_le_sum (f := r) (fun T _ => hr.1 T) (mem_univ ∅)).trans_eq hr.2
    exact mul_nonneg (hr.1 ∅) (neg_nonneg.mpr (log_nonpos (hr.1 ∅) h1))
  · simp [r, h]

/-- The tangent to `x * (1 - log x)` at `y`. -/
private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (1 + info x) ≤ y + x * info y := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using hy.le
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (log y - log x)) h.le
  rw [exp_sub, exp_log hy, exp_log h, mul_div_cancel₀ _ h.ne'] at ht
  unfold info
  linarith only [ht]

private theorem empty_entropy (hp : Law p) : p ∅ * info (p ∅) ≤ influence p := by
  have he := tangent (hp.1 ∅) one_pos
  simp only [info, log_one] at he
  have hm : 1 ≤ p ∅ + influence p := by
    have e : p ∅ = ∑ S : Finset (Fin n), if S = ∅ then p S else 0 := by simp
    rw [count_marginals, e, ← sum_add_distrib]
    refine hp.2.ge.trans (sum_le_sum fun S _ => ?_)
    by_cases hs : S = ∅
    · simp [hs]
    rw [ite_eq_right hs, zero_add]
    have hcard : (1 : ℝ) ≤ S.card := by
      exact_mod_cast (show 1 ≤ S.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hs))
    exact le_mul_of_one_le_left (hp.1 S) hcard
  unfold info
  linarith only [he, hm]

private def lower (p : Spectrum n) (t : ℝ) : Spectrum n := fun S =>
  if (S.card : ℝ) ≤ t ∧ S ≠ ∅ then p S else 0

private theorem lower_moment (bb : BonamiBeckner) (f : Cube n → Bool) (i : Fin n)
    (t : ℝ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) :
    exp (-(log (1 / δ) * (t - 1))) * marginal (lower (spectrum f) t) i ≤
      marginal (spectrum f) i ^ (2 / (1 + δ)) := by
  refine le_trans ?_ (derivative_bound bb f i hd hd1)
  rw [marginal, ← sum_filter, mul_sum]
  refine sum_le_sum fun S hS => ?_
  have hs : 1 ≤ S.card := card_pos.mpr ⟨i, (mem_filter.mp hS).2⟩
  unfold lower
  split
  next h =>
    apply mul_le_mul_of_nonneg_right _ ((law f).1 S)
    rw [← rpow_natCast, rpow_def_of_pos hd, Nat.cast_sub hs, Nat.cast_one,
      one_div, log_inv, neg_mul, neg_neg]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by linarith only [h.1] : (S.card : ℝ) - 1 ≤ t - 1) (log_nonpos hd.le hd1.le))
  next =>
    rw [mul_zero]
    exact mul_nonneg (pow_nonneg hd.le _) ((law f).1 S)

/-- Taking logarithms before bounding the loss avoids a heavy/light split.
The tangent at `x / e` gives `q log (x / q) ≤ x / e`. -/
private theorem coordinate_cost {q x t δ : ℝ} (hq : 0 ≤ q) (hqx : q ≤ x)
    (ht : 1 ≤ t) (hd : 0 < δ) (hd1 : δ < 1)
    (hm : exp (-(log (1 / δ) * (t - 1))) * q ≤ x ^ (2 / (1 + δ))) :
    q * (1 + info q) ≤ ((1 + δ) / (1 - δ) * log (1 / δ) * (t - 1) + 1 +
      2 / ((1 - δ) * exp 1)) * x := by
  let A := log (1 / δ) * (t - 1)
  have ha : 0 ≤ A := mul_nonneg (log_nonneg ((one_le_div hd).mpr hd1.le)) (sub_nonneg.mpr ht)
  have hd' := sub_pos.mpr hd1
  have hx := hq.trans hqx
  rcases hq.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    have hl := log_nonneg ((one_le_div hd).mpr hd1.le)
    have ht' := sub_nonneg.mpr ht
    positivity
  have hxp := hp.trans_le hqx
  have hlog := log_le_log (mul_pos (exp_pos (-A)) hp) hm
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp, log_rpow hxp, div_mul_eq_mul_div] at hlog
  have hs : (1 - δ) * info q ≤ (1 + δ) * A + 2 * (log x - log q) := by
    unfold info
    linarith only [(le_div_iff₀ (by positivity : 0 < 1 + δ)).mp hlog]
  have hg := tangent hp.le (div_pos hxp (exp_pos 1))
  unfold info at hg
  rw [log_div hxp.ne' (exp_pos _).ne', log_exp] at hg
  have hgap : q * (log x - log q) ≤ x / exp 1 := by linarith only [hg]
  calc
    _ ≤ ((1 - δ) * x + (1 + δ) * A * x + 2 * (x / exp 1)) / (1 - δ) := by
      apply (le_div_iff₀ hd').mpr
      linarith only [mul_le_mul_of_nonneg_left hs hp.le, hgap,
        mul_le_mul_of_nonneg_left hqx hd'.le,
        mul_le_mul_of_nonneg_left hqx (mul_nonneg (by positivity : 0 ≤ 1 + δ) ha)]
    _ = _ := by unfold A; field_simp; ring

/-- Theorem 1, dimension-free truncated FEI with arbitrary real cutoff, in nats. -/
theorem truncated (bb : BonamiBeckner) (f : Cube n → Bool) {t δ : ℝ}
    (ht : 1 ≤ t) (hd : 0 < δ) (hd1 : δ < 1) :
    lowEntropy (spectrum f) t ≤ ((1 + δ) / (1 - δ) * Real.log (1 / δ) * (t - 1) + 2 +
      2 / ((1 - δ) * Real.exp 1)) * influence (spectrum f) := by
  let p := spectrum f
  let q := lower p t
  have hp : Law p := law f
  have hq (S) : 0 ≤ q S := ite_nonneg (hp.1 S) le_rfl
  have hl (S) : q S ≤ p S := by unfold q lower; split; exact le_rfl; exact hp.1 S
  have he : lowEntropy p t = p ∅ * info (p ∅) + entropy q := by
    have e : p ∅ * info (p ∅) = ∑ S : Finset (Fin n), if S = ∅ then p S * info (p S) else 0 :=
      by simp
    rw [lowEntropy, sum_filter, e, entropy, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases hs : S = ∅
    · simp [hs, q, lower, zero_le_one.trans ht]
    by_cases hc : (S.card : ℝ) ≤ t <;> simp [hs, hc, q, lower]
  let C := (1 + δ) / (1 - δ) * log (1 / δ) * (t - 1) + 1 + 2 / ((1 - δ) * exp 1)
  have hcost : entropy q ≤ C * influence p := by
    refine (part_entropy hp hq hl (by simp [q, lower])).trans ?_
    rw [influence, mul_sum]
    refine sum_le_sum fun i _ => coordinate_cost (marginal_nonneg hq i) ?_ ht hd hd1
      (lower_moment bb f i t hd hd1)
    exact sum_le_sum fun S _ => by split; exact hl S; exact le_rfl
  calc
    _ = _ := he
    _ ≤ influence p + C * influence p := add_le_add (empty_entropy hp) hcost
    _ = _ := by unfold C p; ring

private theorem log_cost {x : ℝ} (hx : 0 ≤ x) :
    x * log (exp 1 / x) = x * (1 + info x) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  rw [log_div (exp_pos _).ne' h.ne', log_exp, info, sub_eq_add_neg]

/-- Jensen at the average high-degree influence, with a separate zero-total case. -/
private theorem total_cost (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ∑ i, r i * log (exp 1 / r i) ≤ (∑ i, r i) * log (exp 1 * n / ∑ i, r i) := by
  have ht : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => hr i
  rcases ht.eq_or_lt with h | h
  · have hz (i : Fin n) : r i = 0 :=
      le_antisymm ((single_le_sum (f := r) (fun j _ => hr j) (mem_univ i)).trans_eq h.symm)
        (hr i)
    simp [hz]
  have hn : 0 < (n : ℝ) := by
    have hn' : n ≠ 0 := by
      rintro rfl
      simp at h
    positivity
  let m := (∑ i, r i) / (n : ℝ)
  have hm : 0 < m := div_pos h hn
  calc
    _ ≤ ∑ i, (m + r i * info m) := by
      refine sum_le_sum fun i _ => ?_
      rw [log_cost (hr i)]
      exact tangent (hr i) hm
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul,
        show (n : ℝ) * m = ∑ i, r i from mul_div_cancel₀ _ hn.ne', info,
        log_div (mul_pos (exp_pos _) hn).ne' h.ne', log_mul (exp_pos _).ne' hn.ne', log_exp]
      unfold m
      rw [log_div h.ne' hn.ne']
      ring

/-- Theorem 3, both high-degree influence bounds in nats, retaining arbitrary `δ`. -/
theorem highTail (bb : BonamiBeckner) (f : Cube n → Bool) {t δ : ℝ}
    (ht : 1 ≤ t) (hd : 0 < δ) (hd1 : δ < 1) :
    let p := spectrum f
    let B := ((1 + δ) / (1 - δ) * Real.log (1 / δ) * (t - 1) + 2 +
      2 / ((1 - δ) * Real.exp 1)) * influence p
    let R := ∑ i, highMarginal p t i * Real.log (Real.exp 1 / highMarginal p t i)
    entropy p ≤ B + R ∧ B + R ≤ B + highInfluence p t *
      Real.log (Real.exp 1 * n / highInfluence p t) := by
  intro p B R
  let q : Spectrum n := fun S => if t < (S.card : ℝ) then p S else 0
  have hp : Law p := law f
  have hq (S) : 0 ≤ q S := ite_nonneg (hp.1 S) le_rfl
  have hr (i) : 0 ≤ highMarginal p t i := marginal_nonneg hq i
  constructor
  · have hl (S) : q S ≤ p S := by unfold q; split; exact le_rfl; exact hp.1 S
    have he : q ∅ = 0 := by simp [q, not_lt.mpr (zero_le_one.trans ht)]
    have hs : entropy p = lowEntropy p t + entropy q := by
      rw [lowEntropy, sum_filter, entropy, entropy, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      rcases le_or_gt (S.card : ℝ) t with h | h
      · simp [q, h, not_lt.mpr h]
      · simp [q, h, not_le.mpr h]
    rw [hs]
    refine add_le_add (truncated bb f ht hd hd1) ((part_entropy hp hq hl he).trans_eq ?_)
    exact sum_congr rfl fun i _ => (log_cost (hr i)).symm
  · have hi : highInfluence p t = ∑ i, highMarginal p t i := by
      change highInfluence p t = influence q
      rw [count_marginals, highInfluence, sum_filter]
      exact sum_congr rfl fun S _ => by simp [q, mul_ite]
    rw [hi]
    exact add_le_add le_rfl (total_cost _ hr)

end
end FEI

#print axioms FEI.truncated
#print axioms FEI.highTail

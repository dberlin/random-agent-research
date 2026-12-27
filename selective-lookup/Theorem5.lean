module

public import Thm5_LowerNum

/-!
# Theorem 5

`theorem5 : Theorem5`. For `ε ≤ 1` the threshold is `T = (1728 / ε²)²`.
Upper estimate: `upper_bound` (`Thm5_Upper.lean`); matching descriptions:
`lower_bound` (`Thm5_LowerNum.lean`).
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

private theorem root_le {x y : ℝ} {k : ℕ} (hk : k ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ k) : x ^ (1 / (k : ℝ)) ≤ y := by
  calc x ^ (1 / (k : ℝ)) ≤ (y ^ k) ^ (1 / (k : ℝ)) := rpow_le_rpow hx h (by positivity)
    _ = y := by rw [one_div, pow_rpow_inv_natCast hy hk]

private theorem le_root {x y : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y)
    (h : y ^ k ≤ x) : y ≤ x ^ (1 / (k : ℝ)) := by
  calc y = (y ^ k) ^ (1 / (k : ℝ)) := by rw [one_div, pow_rpow_inv_natCast hy hk]
    _ ≤ x ^ (1 / (k : ℝ)) := rpow_le_rpow (pow_nonneg hy _) h (by positivity)

private theorem three_factors {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - x - y - z ≤ (1 - x) * (1 - y) * (1 - z) := by
  nlinarith [mul_nonneg hx hy, mul_nonneg (add_nonneg hx hy) hz,
    mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hz1)]

variable {I A : Type*} [Fintype I] [Fintype A]

theorem singleValues_subset_signedValues (p : I → A → ℝ) (D : ℝ) (h : ℕ) :
    singleValues p D ⊆ signedValues p D h := by
  rintro c ⟨n, predict, pick, hn, rfl⟩
  refine ⟨n, fun _ => Set.univ, predict, fun g => {pick g}, fun g _ => pick g, hn,
    ⟨fun g x => mem_singleton_self _, fun g j hj x => ?_, fun g => ?_⟩, rfl⟩
  · rw [mem_singleton] at hj
    simp [hj]
  · rw [card_singleton]
    exact Nat.one_le_two_pow

theorem signedValues_le_absValues (p : I → A → ℝ) (D : ℝ) (h : ℕ) {c : ℝ}
    (hc : c ∈ signedValues p D h) : ∃ c' ∈ absValues p D h, c ≤ c' := by
  obtain ⟨n, domain, predict, selected, owner, hn, hsel, rfl⟩ := hc
  exact ⟨_, ⟨n, domain, predict, selected, owner, hn, hsel, rfl⟩,
    expect_le_expect fun g _ => le_abs_self _⟩

theorem absValues_le_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    (D : ℝ) (h : ℕ) {c : ℝ} (hc : c ∈ absValues p D h) : c ≤ 1 := by
  obtain ⟨n, domain, predict, selected, owner, hn, hsel, rfl⟩ := hc
  exact expect_le univ_nonempty fun g _ => abs_tupleCorr_le_one hp hsum _ g

private theorem tau_facts {e τ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hτdef : τ = 1728 / e ^ 2) :
    0 < τ ∧ 1728 ≤ τ ∧ 1728 ≤ τ * e := by
  have hτe2 : τ * e ^ 2 = 1728 := by rw [hτdef]; field_simp
  have hτpos : 0 < τ := by rw [hτdef]; positivity
  refine ⟨hτpos, ?_, ?_⟩
  · nlinarith [mul_nonneg hτpos.le (sub_nonneg.mpr he1), sq_nonneg e]
  · nlinarith [mul_nonneg hτpos.le he0.le]

private theorem exp_small {e τ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hτ1 : 1728 ≤ τ)
    (hτe : 1728 ≤ τ * e) : exp (2 / (τ ^ 2 - 1)) ≤ 1 + e := by
  rw [← Real.le_log_iff_exp_le (by linarith)]
  have h2 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + e)
  have h3 : e / 2 ≤ 1 - (1 + e)⁻¹ := by
    have h5 : (1 + e)⁻¹ ≤ 1 - e / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith
  have h4 : 2 / (τ ^ 2 - 1) ≤ e / 2 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  linarith

private theorem mul_le_one_aux' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

/-- The parameter `s = √((k + ln D)/D)` is at most `e/24` once `D ≥ τ² k`. -/
private theorem s_small {e τ D : ℝ} {k : ℕ} (he0 : 0 < e) (hτpos : 0 < τ)
    (hτe2 : τ * e ^ 2 = 1728) (hτ1 : 1728 ≤ τ) (hk1 : (1 : ℝ) ≤ k) (hD : τ ^ 2 * k ≤ D) :
    √((k + log D) / D) ≤ e / 24 := by
  have hDT : τ ^ 2 ≤ D := by nlinarith [sq_nonneg τ]
  have hDpos : 0 < D := by nlinarith
  have hsqrtD : τ ≤ √D := by
    rw [← sqrt_sq hτpos.le]
    exact sqrt_le_sqrt hDT
  have hsqrtDpos : 0 < √D := sqrt_pos.mpr hDpos
  have hlogle : log D ≤ 2 * √D := by
    have h1 : log (√D) ≤ √D - 1 := log_le_sub_one_of_pos hsqrtDpos
    rw [log_sqrt hDpos.le] at h1
    linarith
  rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ e / 24)]
  refine sqrt_le_sqrt ?_
  rw [div_le_iff₀ hDpos]
  have h1 : (k : ℝ) ≤ D / τ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : D = √D * √D := (mul_self_sqrt hDpos.le).symm
  have h3 : 2 * √D ≤ 2 * D / τ := by
    rw [le_div_iff₀ hτpos]
    nlinarith
  have h4 : D / τ ^ 2 + 2 * D / τ ≤ (e / 24) ^ 2 * D := by
    have h5 : D / τ ^ 2 + 2 * D / τ = D * ((1 + 2 * τ) / τ ^ 2) := by
      field_simp
    rw [h5, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hDpos.le
    rw [div_le_iff₀ (by positivity)]
    have h6 : (e / 24) ^ 2 * τ ^ 2 = 3 * τ := by
      have : (e / 24) ^ 2 * τ ^ 2 = (τ * e ^ 2) * τ / 576 := by ring
      rw [this, hτe2]
      ring
    rw [h6]
    linarith
  linarith

/-- The matching lower bound with the explicit threshold. -/
private theorem lower_core [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {e τ D : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hτdef : τ = 1728 / e ^ 2) (hD : τ ^ 2 * Fintype.card I ≤ D) :
    ∃ c ∈ singleValues p D, 0 ≤ c ∧
      (1 - e) * Urate p D ≤ c ^ (1 / (Fintype.card I : ℝ)) := by
  obtain ⟨hτpos, hτ1, hτe⟩ := tau_facts he0 he1 hτdef
  have hτe2 : τ * e ^ 2 = 1728 := by rw [hτdef]; field_simp
  have hk0 : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have hk1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hDT : τ ^ 2 ≤ D := by nlinarith [sq_nonneg τ]
  have hDpos : 0 < D := by nlinarith
  have hU0 := Urate_nonneg hp (D := D) hDpos.le
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √((Fintype.card I + log D) / D) := ⟨_, rfl⟩
  have hlogD : 0 ≤ log D := log_nonneg (by nlinarith)
  have hHpos : 0 < (Fintype.card I + log D) / D := by positivity
  have hs0 : 0 < s := by rw [hs]; exact sqrt_pos.mpr hHpos
  have hs24 : s ≤ e / 24 := by
    rw [hs]
    exact s_small he0 hτpos hτe2 hτ1 hk1 hD
  have hD2 : (2 : ℝ) ≤ D := by nlinarith
  obtain ⟨c0, hc0mem, hc0⟩ := lower_bound hp hsum hD2 hs (by linarith : s ≤ 1 / 16)
  have hH : D * s ^ 2 = Fintype.card I + log D := by
    rw [hs, sq_sqrt hHpos.le]
    field_simp
  have hDs : τ ≤ D * s := by
    have h1 : τ ^ 2 ≤ (D * s) ^ 2 := by
      have : (D * s) ^ 2 = D * (D * s ^ 2) := by ring
      rw [this, hH]
      nlinarith
    exact (pow_le_pow_iff_left₀ hτpos.le (by positivity) two_ne_zero).mp h1
  have hx : 1 / D ≤ e / 3 := by
    rw [div_le_iff₀ hDpos]
    nlinarith
  have hy : exp (-(exp (2 * D * s) / 2)) ≤ e / 3 := by
    have h1 : τ ≤ exp (2 * D * s) / 2 := by
      have := add_one_le_exp (2 * D * s)
      linarith
    have h2 : exp (-(exp (2 * D * s) / 2)) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
    have h3 : exp (-τ) ≤ 1 / τ := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hτpos (by linarith [add_one_le_exp τ])
    have h4 : 1 / τ ≤ e / 3 := by
      rw [div_le_iff₀ hτpos]
      nlinarith
    linarith
  have hDinv : 0 ≤ 1 / D := by positivity
  have hδ0 : 0 ≤ exp (-(exp (2 * D * s) / 2)) := (exp_pos _).le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 - 1 / D) * (1 - exp (-(exp (2 * D * s) / 2))) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by
    rw [ha]
    exact mul_le_one_aux' (by linarith) (by linarith) (by linarith)
  have hb0 : 0 ≤ 1 - 8 * s := by linarith
  have habe : 1 - e ≤ a * (1 - 8 * s) := by
    have := three_factors hDinv hδ0 (by positivity : (0 : ℝ) ≤ 8 * s) (by linarith)
    rw [ha]
    linarith
  rw [← ha] at hc0
  have hlow : (a * (1 - 8 * s) * Urate p D) ^ Fintype.card I ≤ c0 := by
    calc (a * (1 - 8 * s) * Urate p D) ^ Fintype.card I
        = a ^ Fintype.card I * ((1 - 8 * s) * Urate p D) ^ Fintype.card I := by
          rw [← mul_pow, mul_assoc]
      _ ≤ a * ((1 - 8 * s) * Urate p D) ^ Fintype.card I :=
          mul_le_mul_of_nonneg_right (pow_le_of_le_one ha0 ha1 hk0)
            (pow_nonneg (mul_nonneg hb0 hU0) _)
      _ ≤ c0 := hc0
  have hbase0 : 0 ≤ a * (1 - 8 * s) * Urate p D := mul_nonneg (mul_nonneg ha0 hb0) hU0
  refine ⟨c0, hc0mem, (pow_nonneg hbase0 _).trans hlow, ?_⟩
  refine le_trans ?_ (le_root hk0 hbase0 hlow)
  exact mul_le_mul_of_nonneg_right habe hU0

theorem theorem5 : Theorem5 := by
  intro ε hε
  obtain ⟨e, he0, he1, hee⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1728 / e ^ 2 := ⟨_, rfl⟩
  obtain ⟨hτpos, hτ1, hτe⟩ := tau_facts he0 he1 hτdef
  refine ⟨τ ^ 2, by positivity, ?_⟩
  intro k M p D h hk hp hsum hD hh
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hk0 : k ≠ 0 := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT2 : (2 : ℝ) ≤ τ ^ 2 := by nlinarith
  have hDpos : 0 < D := by nlinarith [sq_nonneg τ]
  have hU0 := Urate_nonneg hp (D := D) hDpos.le
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hexp : exp (2 / (τ ^ 2 - 1)) ≤ 1 + ε := (exp_small he0 he1 hτ1 hτe).trans (by linarith)
  have hupper : ∀ c ∈ absValues p D h, 0 ≤ c ∧ c ≤ ((1 + ε) * Urate p D) ^ k := by
    intro c hc
    have h1 := upper_bound hp hsum hT2 (by rw [hcard]; exact hD) (by rw [hcard]; exact hh) hc
    rw [hcard] at h1
    exact ⟨h1.1, h1.2.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hexp hU0) _)⟩
  have hεU : 0 ≤ (1 + ε) * Urate p D := mul_nonneg (by linarith) hU0
  obtain ⟨c0, hc0mem, hc00, hlow⟩ := lower_core (D := D) hp hsum he0 he1 hτdef
    (by rw [hcard]; exact hD)
  rw [hcard] at hlow
  have hlow' : (1 - ε) * Urate p D ≤ c0 ^ (1 / (k : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hU0) hlow
  -- the sets of values
  have hsub := singleValues_subset_signedValues p D h
  have hbddAbs : BddAbove (absValues p D h) := ⟨1, fun c hc => absValues_le_one hp hsum D h hc⟩
  have hbddSigned : BddAbove (signedValues p D h) := ⟨1, fun c hc => by
    obtain ⟨c', hc', hle⟩ := signedValues_le_absValues p D h hc
    exact hle.trans (absValues_le_one hp hsum D h hc')⟩
  have hbddSingle : BddAbove (singleValues p D) := hbddSigned.mono hsub
  obtain ⟨c1, hc1mem, hc1⟩ := signedValues_le_absValues p D h (hsub hc0mem)
  have hoptS : c0 ≤ optSingle p D := le_csSup hbddSingle hc0mem
  have hoptA0 : 0 ≤ optAbs p D h := (hupper c1 hc1mem).1.trans (le_csSup hbddAbs hc1mem)
  refine ⟨fun c hc => root_le hk0 (hupper c hc).1 hεU (hupper c hc).2,
    ⟨c0, hc0mem, hc00, hlow'⟩, hsub, fun c hc => signedValues_le_absValues p D h hc, hbddAbs,
    ?_, ?_, ?_, ?_⟩
  · exact hlow'.trans (rpow_le_rpow hc00 hoptS (by positivity))
  · exact csSup_le_csSup hbddSigned ⟨c0, hc0mem⟩ hsub
  · refine csSup_le ⟨c0, hsub hc0mem⟩ fun c hc => ?_
    obtain ⟨c', hc', hle⟩ := signedValues_le_absValues p D h hc
    exact hle.trans (le_csSup hbddAbs hc')
  · exact root_le hk0 hoptA0 hεU (csSup_le ⟨c1, hc1mem⟩ fun c hc => (hupper c hc).2)

end

end SelectiveLookup

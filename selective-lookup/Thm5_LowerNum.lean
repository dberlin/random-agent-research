module

public import Thm5_Lower

/-!
# Theorem 5, matching descriptions: the parameters

Paper: `H = k + ln D`, `s = √(H/D)`, `d = D - 8√(DH) = D (1 - 8 s)`. Then
`ln ν(A) ≥ -D + 2√(DH) = -D + 2 D s`, and `⌊exp D⌋ - 1` searched
reconstructions fail with probability at most `exp(-exp(2 D s)/2)`.
(The Lean moment bound has `2^(k+1)` in place of the paper's `2^k`; the
inequality `(k+1) ln 2 + r ln D ≤ 2H` still holds.)
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

private theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

theorem lower_bound [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {D s : ℝ} (hD : 2 ≤ D)
    (hs : s = √((Fintype.card I + log D) / D)) (hs16 : s ≤ 1 / 16) :
    ∃ c ∈ singleValues p D,
      (1 - 1 / D) * (1 - exp (-(exp (2 * D * s) / 2))) *
        ((1 - 8 * s) * Urate p D) ^ Fintype.card I ≤ c := by
  have hk1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hDpos : 0 < D := by linarith
  have hlogD : 0 ≤ log D := log_nonneg (by linarith)
  have hHpos : 0 < (Fintype.card I + log D) / D := by positivity
  have hspos : 0 < s := by rw [hs]; exact sqrt_pos.mpr hHpos
  have hH : D * s ^ 2 = Fintype.card I + log D := by
    rw [hs, sq_sqrt hHpos.le]
    field_simp
  have hc0 : 0 ≤ 1 - 1 / D := sub_nonneg.mpr ((div_le_one hDpos).mpr (by linarith))
  have hc1 : 1 - 1 / D ≤ 1 := by linarith [one_div_pos.mpr hDpos]
  have hδ0 : 0 ≤ 1 - exp (-(exp (2 * D * s) / 2)) := by
    have : exp (-(exp (2 * D * s) / 2)) ≤ 1 := exp_le_one_iff.mpr (by
      have := exp_pos (2 * D * s); linarith)
    linarith
  have hδ1 : 1 - exp (-(exp (2 * D * s) / 2)) ≤ 1 := by linarith [exp_pos (-(exp (2 * D * s) / 2))]
  have hU0 := Urate_nonneg hp (D := D) hDpos.le
  have hU1 := Urate_le_one hp hsum (D := D) hDpos.le
  have hb0 : 0 ≤ (1 - 8 * s) * Urate p D := mul_nonneg (by linarith) hU0
  by_cases hS : (supp p).card * log 2 ≤ D
  · refine ⟨1, one_mem_singleValues hp hsum hS, ?_⟩
    have hb1 : (1 - 8 * s) * Urate p D ≤ 1 := mul_le_one_aux (by linarith) hU0 hU1
    exact mul_le_one_aux (mul_le_one_aux hc1 hδ0 hδ1) (pow_nonneg hb0 _) (pow_le_one₀ hb0 hb1)
  · have hS' := not_le.mp hS
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = D * (1 - 8 * s) := ⟨_, rfl⟩
    have hdD : d ≤ D := by rw [hd]; nlinarith
    have hd2 : D / 2 ≤ d := by rw [hd]; nlinarith
    have hdpos : 0 < d := by linarith
    obtain ⟨m, v, θ, hst⟩ := exists_stationary hp hsum hdpos (lt_of_le_of_lt hdD hS')
    obtain ⟨-, -, h2d⟩ := stationary_budget p hp m hst.mpos v hst.θpos hst.hv hst.hrow hst.hD
    have hθpos := hst.θpos
    -- the number of reconstructions
    have hexpD : 4 ≤ exp D := by
      have h1 : exp 2 ≤ exp D := exp_le_exp.mpr hD
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      have h3 := exp_one_gt_d9
      nlinarith
    have hfl1 : 1 ≤ ⌊exp D⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.floor_eq_zero]; linarith)
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊exp D⌋₊ - 1 := ⟨_, rfl⟩
    have hN1 : N + 1 = ⌊exp D⌋₊ := by rw [hNdef]; exact Nat.sub_add_cancel hfl1
    have hN : ((N + 1 : ℕ) : ℝ) ≤ exp D := by
      rw [hN1]; exact Nat.floor_le (exp_pos D).le
    have hNge : exp D / 2 ≤ (N : ℝ) := by
      have h1 := Nat.lt_floor_add_one (exp D)
      rw [← hN1] at h1
      push_cast at h1
      linarith
    obtain ⟨c, hcmem, hc⟩ := lower_stationary hp hst (by linarith : (1 : ℝ) ≤ D) hspos N hN
    refine ⟨c, hcmem, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = s + (1 + s) / θ := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 / D) ^ (1 / s + 1) /
        (2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d)) ^ (1 / s) :=
      ⟨_, rfl⟩
    rw [← hL] at hc
    rw [← hw] at hL
    -- `w ≤ 2 s`
    have hw0 : 0 ≤ w := by rw [hw]; positivity
    have hw2 : w ≤ 2 * s := by
      have h1 : (1 + s) / θ ≤ 2 * s ^ 2 := by
        rw [div_le_iff₀ hθpos]
        have h3 : D * (1 + s) ≤ D * (2 * s ^ 2) * θ := by
          have h4 : D * s ^ 2 * θ ≥ Fintype.card I * θ := by
            rw [hH]; nlinarith
          nlinarith
        have h5 : D * (1 + s) ≤ D * (2 * s ^ 2 * θ) := by linarith
        exact le_of_mul_le_mul_left h5 hDpos
      rw [hw]
      nlinarith
    have hwd : w ^ 2 * d ≤ 4 * (D * s ^ 2) := by
      have h1 : w ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hw0 hw2 2
      have h2 : w ^ 2 * d ≤ (2 * s) ^ 2 * D :=
        mul_le_mul h1 hdD hdpos.le (by positivity)
      linarith
    have hlog2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have hlog2pos : 0 < log 2 := log_pos (by norm_num)
    -- `L ≥ exp(-D + 2 D s)`
    have e1 : (1 / D) ^ (1 / s + 1) = exp (-((1 / s + 1) * log D)) := by
      rw [rpow_def_of_pos (by positivity), one_div, log_inv]
      congr 1
      ring
    have e2 : (2 ^ (Fintype.card I + 1) * exp (s * d + w ^ 2 * d)) ^ (1 / s) =
        exp ((((Fintype.card I + 1 : ℕ) : ℝ) * log 2 + (s * d + w ^ 2 * d)) / s) := by
      have h1 : (2 : ℝ) ^ (Fintype.card I + 1) * exp (s * d + w ^ 2 * d) =
          exp (((Fintype.card I + 1 : ℕ) : ℝ) * log 2 + (s * d + w ^ 2 * d)) := by
        rw [exp_add (((Fintype.card I + 1 : ℕ) : ℝ) * log 2), exp_nat_mul, exp_log two_pos]
      rw [h1, ← exp_mul]
      congr 1
      ring
    have hLge : exp (-D + 2 * D * s) ≤ L := by
      rw [hL, e1, e2, ← exp_sub, exp_le_exp]
      have h1 : -((1 / s + 1) * log D) -
          (((Fintype.card I + 1 : ℕ) : ℝ) * log 2 + (s * d + w ^ 2 * d)) / s =
          -((1 + s) * log D + ((Fintype.card I + 1 : ℕ) : ℝ) * log 2 + s * d + w ^ 2 * d) / s := by
        field_simp
        ring
      rw [h1, le_div_iff₀ hspos]
      push_cast
      have h2 : (1 + s) * log D ≤ 2 * log D := by
        have : s * log D ≤ 1 * log D := mul_le_mul_of_nonneg_right (by linarith) hlogD
        linarith
      have h3 : ((Fintype.card I : ℝ) + 1) * log 2 ≤ 2 * Fintype.card I := by
        have : ((Fintype.card I : ℝ) + 1) * log 2 ≤ (Fintype.card I + 1) * 1 :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
        linarith
      have h4 : s * d = s * D - 8 * (D * s ^ 2) := by rw [hd]; ring
      have h5 : (-D + 2 * D * s) * s = -(s * D) + 2 * (D * s ^ 2) := by ring
      rw [h5]
      linarith
    have hNL : exp (2 * D * s) / 2 ≤ N * L := by
      have h1 : exp (2 * D * s) / 2 = exp D / 2 * exp (-D + 2 * D * s) := by
        have h0 : exp D * exp (-D + 2 * D * s) = exp (2 * D * s) := by
          rw [← exp_add]
          congr 1
          ring
        rw [← h0]
        ring
      rw [h1]
      exact mul_le_mul hNge hLge (exp_pos _).le (by positivity)
    have hB : 1 - exp (-(exp (2 * D * s) / 2)) ≤ 1 - exp (-(N * L)) := by
      have : exp (-(N * L)) ≤ exp (-(exp (2 * D * s) / 2)) := exp_le_exp.mpr (by linarith)
      linarith
    -- `∏ m = U(d)^k ≥ ((1 - 8 s) U(D))^k`
    have hm : 0 < ∏ i, m i := prod_pos fun i _ => hst.mpos i
    have hk : Fintype.card I ≠ 0 := Fintype.card_ne_zero
    have hUd : Urate p d ^ Fintype.card I = ∏ i, m i := by
      rw [hst.Urate_eq hp, one_div, rpow_inv_natCast_pow hm.le hk]
    have hscale := Urate_scale hp hdpos.le hdD hDpos
    have hratio : d / D = 1 - 8 * s := by rw [hd]; field_simp
    rw [hratio] at hscale
    have hA : ((1 - 8 * s) * Urate p D) ^ Fintype.card I ≤ ∏ i, m i := by
      rw [← hUd]
      exact pow_le_pow_left₀ hb0 hscale _
    calc (1 - 1 / D) * (1 - exp (-(exp (2 * D * s) / 2))) *
          ((1 - 8 * s) * Urate p D) ^ Fintype.card I
        ≤ (1 - 1 / D) * (1 - exp (-(N * L))) * ∏ i, m i :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB hc0) hA (pow_nonneg hb0 _)
            (mul_nonneg hc0 (by linarith))
      _ = (1 - 1 / D) * (∏ i, m i) * (1 - exp (-(N * L))) := by ring
      _ ≤ c := hc

end

end SelectiveLookup

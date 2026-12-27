module

public import FormulaComposition.CountFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Filter Real Finset
open scoped Classical
noncomputable section

variable {k u : ℕ} {r ε : ℝ}

def amplify (u : ℕ) (x : ℝ) := 2 * (u : ℝ) ^ 8 * x

private theorem step (hu : 1 ≤ (u : ℝ)) {x : ℝ} (hx : 1 / (2 : ℝ) ^ u ≤ x) :
    Margin u (u^4) x (amplify u x) ∧ x ≤ amplify u x := by
  have hp : 0 < u := Nat.cast_pos.mp (by linarith : 0 < (u : ℝ))
  have hxp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h1 : x ≤ (u : ℝ) ^ 4 * x := le_mul_of_one_le_left hxp.le (one_le_pow₀ hu)
  have h2 : (u : ℝ) ^ 4 / 2 ^ u ≤ (u : ℝ) ^ 4 * x := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (u : ℝ)^4)
  have hh : (u : ℝ) ^ 4 / 2 ^ u + x ≤ 2 * (u : ℝ) ^ 4 * x := by linarith
  unfold amplify
  refine ⟨⟨by positivity, by positivity, ?_⟩, ?_⟩
  · push_cast; rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (u : ℝ)^4)).trans (le_of_eq (by ring))
  · exact le_mul_of_one_le_left hxp.le (by linarith [one_le_pow₀ (n := 8) hu])

theorem broad_scale : ∀ᶠ u : ℕ in atTop,
    Scale u (u^4) (noise 0 u) (amplify u (noise 0 u)) (amplify u (amplify u (noise 0 u))) := by
  filter_upwards [eventually_cast 1, noise_dominate zero_lt_one 16 24] with u hu ht
  have hn := noise_ge (le_refl 0) u
  obtain ⟨h1, hp⟩ := step hu hn
  obtain ⟨h2, hq⟩ := step hu (hn.trans hp)
  obtain ⟨h3, _⟩ := step hu ((hn.trans hp).trans hq)
  have he : noise 1 u = 1 := by simp [noise, (show (2 : ℝ) ^ u ≠ 0 by positivity)]
  rw [he] at ht
  have hle : amplify u (amplify u (amplify u (noise 0 u))) ≤ 1 / 2 := by unfold amplify; linarith
  exact ⟨h1, h2, ⟨h3.1, by norm_num, h3.2.2.trans (div_le_div_of_nonneg_right hle (by positivity))⟩,
    (show (0 : ℝ) ≤ 1 / 2 ^ u by positivity).trans hn⟩

theorem poly_info (C : ℝ) (n : ℕ) (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, C * (u : ℝ) ^ n ≤ r * info u := by
  have hp : 0 < r * log 2 := mul_pos hr (log_pos (by norm_num))
  filter_upwards [poly_pow (C / (r * log 2)) n] with u hu
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hu
  unfold info; linarith

theorem broad_alpha (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, ∀ k ≤ u, log (alpha k u) ≤ r * info u := by
  filter_upwards [poly_info 32 2 hr, eventually_cast 1] with u hu h1
  intro k hk
  have hk' : (k : ℝ) ≤ u := by exact_mod_cast hk
  have hh := log_le_sub_one_of_pos (zero_lt_one.trans (alpha_pos k u))
  refine hh.trans (le_trans ?_ hu); unfold alpha; nlinarith

theorem broad_cap (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, ∀ k ≤ u,
    log (buckets k (cap k u)) ≤ r * info u := by
  filter_upwards [linear_info (4 + 4 * log 2) hr] with u hu
  intro k hk
  have hk' : (k : ℝ) ≤ u := by exact_mod_cast hk
  have hm : (cap k u : ℝ) + 1 ≤ (2 * (k : ℝ) + 1) * 2 ^ u := by
    unfold cap; push_cast; linarith [one_le_pow₀ (n := u) (by norm_num : (1 : ℝ) ≤ 2)]
  have hh := log_le_log (by positivity) hm
  rw [log_mul (by positivity) (by positivity), log_pow] at hh
  rw [buckets, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*(k : ℝ)+1),
    mul_le_mul_of_nonneg_right hk' (log_pos (by norm_num : (1 : ℝ) < 2)).le]

theorem broad_transcript (hr : 0 < r) : ∀ᶠ u : ℕ in atTop, ∀ k ≤ u,
    (k : ℝ) * ((2 * (2 ^ u / u ^ 4) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1) ≤ r * info u := by
  let C := (Fintype.card Rule : ℝ) + 3 + 2 * log 2
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 < r * log 2 := mul_pos hr h2
  filter_upwards [eventually_cast (2 * C / (r * log 2)), eventually_cast 1] with u hu h1
  intro k hk
  have hk' : (k : ℝ) ≤ u := by exact_mod_cast hk
  have ht := (div_le_iff₀ hp).mp hu
  have hd : 0 < (u : ℝ) := by linarith
  have hdiv : (((2 ^ u / u ^ 4 : ℕ) : ℝ)) * (u : ℝ) ^ 4 ≤ (2 : ℝ) ^ u := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ u) (u^4)
  have he : log ((Fintype.card (Letter k u) : ℝ) + 1) ≤ (C * u) * u := by
    refine (letter_bound k h1).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    unfold C
    linarith [mul_le_mul_of_nonneg_right (by linarith : (k : ℝ)+1 ≤ 2*u) h2.le,
      le_mul_of_one_le_right (by positivity : 0 ≤ (Fintype.card Rule : ℝ)+3) h1]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hk' (by positivity)) he
    (log_nonneg (by simp; positivity)) (by positivity)).trans ?_
  apply le_of_mul_le_mul_right _ hd
  rw [Nat.cast_mul, Nat.cast_ofNat]
  unfold info
  linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ ((2 ^ u / u ^ 4 : ℕ) : ℝ) * (u : ℝ) ^ 4 by positivity),
    mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (u : ℝ) * (r * log 2) by positivity)]

theorem broad_good (he : 0 < ε) : ∀ᶠ u : ℕ in atTop, ∀ k, 2 ≤ k → k ≤ u →
    prob (fun R : Tables k (Bits u) => ¬Good (u^4) (cap k u) (price k u) (ε*k/4) R) ≤
      exp (-(ε*k/8) * info u) := by
  have hp : 0 < ε/32 := by positivity
  filter_upwards [broad_alpha hp, broad_cap hp, broad_transcript hp,
    info_large (log (Fintype.card (Option Rule))) hp] with u ha hb hc hd
  intro k hk hku
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply good_tail; unfold overhead
  linarith [ha k hku, hb k hku, hc k hku, mul_pos he (info_pos u),
    mul_le_mul_of_nonneg_right hk' (mul_pos he (info_pos u)).le]

def variableSize (k u : ℕ) (ε : ℝ) := (1 - ε) * (2 * k - 1) * 2 ^ u / logb 2 ((k : ℝ) * u)

theorem variable_mono (hk : 2 ≤ k) (hu : 2 ≤ u) {a b : ℝ} (h : a ≤ b) :
    variableSize k u b ≤ variableSize k u a := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) (by linarith)) (by positivity)) (div_nonneg (log_nonneg (by nlinarith))
      (log_pos (by norm_num)).le)

theorem variable_le (hk : 2 ≤ k) (hu : 2 ≤ u) (he : 0 ≤ ε) :
    variableSize k u ε ≤ size (2 * k) u := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine (variable_mono hk hu he).trans ?_
  unfold variableSize size
  have hlog : 0 < logb 2 u := div_pos (log_pos (by linarith)) hp
  have hlog' : logb 2 u ≤ logb 2 ((k : ℝ)*u) :=
    div_le_div_of_nonneg_right (log_le_log (by positivity) (by nlinarith)) hp.le
  refine (div_le_div_of_nonneg_right ?_ (hlog.le.trans hlog')).trans
    (div_le_div_of_nonneg_left (by positivity) hlog hlog')
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem variable_price (he : 0 < ε) (he' : ε ≤ 1) : ∀ᶠ u : ℕ in atTop, ∀ k, 2 ≤ k →
    variableSize k u ε * price k u < 2*k-1-2*(ε*k/4) := by
  filter_upwards [eventually_cast 2, eventually_log ((4*log 32 + 1) / ε)] with u hu hl
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 < (k : ℝ) * u := by positivity
  have hu' : (u : ℝ) ≤ k*u := by nlinarith
  have hp : 0 < log ((k : ℝ) * u) := log_pos (by linarith)
  have hx := log_le_log (zero_lt_one.trans (alpha_pos k u))
    (show alpha k u ≤ 32 * ((k : ℝ)*u) by unfold alpha; linarith)
  rw [log_mul (by norm_num) ht.ne'] at hx
  have h1 := (div_le_iff₀ he).mp (hl.trans (log_le_log (by linarith) hu'))
  have h2 : (1 - ε) * log (alpha k u) < (1 - ε/2) * log ((k : ℝ)*u) := by
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he'),
      log_pos (by norm_num : (1 : ℝ) < 32), mul_pos he (log_pos (by norm_num : (1 : ℝ) < 32))]
  have hi : variableSize k u ε * price k u = (1-ε)*(2*k-1)*log (alpha k u) / log ((k : ℝ)*u) := by
    have hlog : 0 < log 2 := log_pos (by norm_num)
    unfold variableSize price info logb; field_simp
  rw [hi, div_lt_iff₀ hp]
  linarith [mul_lt_mul_of_pos_right h2 (show 0 < 2*(k : ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_right hk' (mul_pos he hp).le, mul_pos he hp]

theorem broad_fits (he : 0 < ε) (he' : ε ≤ 1) : ∀ᶠ u : ℕ in atTop, ∀ k, 2 ≤ k → k ≤ u →
    prob (fun R : Tables k (Bits u) => ∃ t : Tree k u,
      (t.leaves : ℝ) ≤ variableSize k u ε ∧ Fits R (noise 0 u) (sub t)) ≤ exp (-(ε*k/8) * info u) := by
  filter_upwards [broad_good he, broad_scale, variable_price he he', eventually_ge_atTop 2,
    broad_alpha (by norm_num : (0 : ℝ) < 1/2)] with u hg hs hp hu hv
  intro k hk hku
  refine (prob_mono ?_).trans (hg k hk hku)
  rintro R ⟨t,hl,hf⟩ h
  have hn := under_cap hu (hl.trans (variable_le hk hu he.le))
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : price k u < (k : ℝ) - ε*k/4 := by
    rw [price, div_lt_iff₀ (info_pos u)]
    exact (hv k hku).trans_lt (mul_lt_mul_of_pos_right
      (by linarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) k)]) (info_pos u))
  have hh := h.structure_bound hs (price_pos k u) hr t hn hf
  exact (not_lt.mpr hh) ((mul_le_mul_of_nonneg_right hl (price_pos k u).le).trans_lt (hp k hk))

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.broad_fits

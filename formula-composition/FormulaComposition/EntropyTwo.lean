module

public import FormulaComposition.EntropyCases
public import FormulaComposition.CountSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace FormulaComposition.Count
open Finset Real Filter FormulaComposition.Entropy Blocks
open scoped Classical
noncomputable section

theorem tail_add {a b z : ℝ} (ha : z < a) (hb : z < b) : ∀ᶠ u : ℕ in atTop,
    exp (-a * info u) + exp (-b * info u) ≤ exp (-z * info u) := by
  filter_upwards [info_large (log 2) (show 0 < min a b - z by linarith [lt_min ha hb])] with u hh
  have hi := exp_le_exp.mpr hh
  rw [exp_log (by norm_num)] at hi
  have h := mul_le_mul_of_nonneg_right hi (exp_pos (-min a b * info u)).le
  rw [← exp_add,show (min a b - z) * info u + -min a b * info u = -z * info u by ring] at h
  refine le_trans ?_ h
  rw [two_mul]
  exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) (info_pos u).le))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b)) (info_pos u).le))

theorem small_fits_two : ∀ᶠ u : ℕ in atTop, prob (fun R : Tables 2 (Bits u) =>
    ∃ t : Tree 2 u, (t.leaves : ℝ) ≤ size (3+1/10^19) u ∧ Fits R (noise (1/2) u) (sub t)) ≤
    exp (-(1/10^15) * info u) := by
  filter_upwards [large_eventually, price_small 2 (by norm_num : (0:ℝ) < 1/10^12),
    log_alpha_small 2 (by norm_num : (0:ℝ) < 1/10^14),
    info_large (log (Fintype.card Card2) + log 1024) (by norm_num : (0:ℝ) < 1/10^14),
    size_convert (by decide : 1 ≤ 2) (3+1/10^19) (by norm_num : (0:ℝ) < 1/10^19),
    noise_dominate (by norm_num : (1/2:ℝ) < 1) (10^500) 0,
    small_fits (by decide : 2 ≤ 2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num), eventually_ge_atTop 2,
    tail_add (by norm_num : (1/10^15:ℝ) < 1/2/4) (by norm_num : (1/10^15:ℝ) < 1/10^14)]
    with u hl hv he hm hc hd hh hu ht
  have h1 : noise (1/2) u ≤ 1/10^500 := by
    have hh : noise 1 u = 1 := by simp [noise,show (2:ℝ)^u ≠ 0 by positivity]
    rw [hh,pow_zero,mul_one,mul_comm] at hd
    exact (le_div_iff₀ (by positivity)).mpr hd
  refine (Smooth.prob_split (Q := fun R : Tables 2 (Bits u) => ∃ v, Witness v R)
    (P := fun R : Tables 2 (Bits u) => ∃ t : Tree 2 u, (t.leaves : ℝ) ≤ size (2 * (2:ℕ) - 1 - 1/2) u ∧
      Fits R (noise (1/2) u) (sub t)) ?_).trans ((add_le_add hh ?_).trans ht)
  · rintro R ⟨t,ht,hf⟩
    by_cases h : t.leaves ≤ size (2 * (2:ℕ) - 1 - 1/2) u
    · exact .inl ⟨t,h,hf⟩
    have hx := size_price_ge (by decide : 1 ≤ 2) hu (by norm_num : (0:ℝ) ≤ 2 * (2:ℕ) - 1 - 1/2)
    have hy := mul_lt_mul_of_pos_right (lt_of_not_ge h) (price_pos 2 u)
    right
    exact witness_exists R t hv (by norm_num at hx hy; linarith)
      (by linarith [mul_le_mul_of_nonneg_right ht (price_pos 2 u).le]) h1 hf
  rw [prob_card]
  by_contra! hn
  obtain ⟨hs,hsz⟩ := prob_log hn
  obtain ⟨q,v,hq,_,hh',hv'⟩ := pigeon hs Witness (fun _ h => (mem_filter.mp h).2)
  norm_num only [Nat.cast_ofNat] at hsz
  exact witness_absurd q hq (by linarith [info_pos u]) hl he v hh'

/-- Error parameter of Lemma 9.1. -/
def etaTwo (u : ℕ) : ℝ := 3 / (27 * (u:ℝ)^2 / 2^u) ^ (1/3:ℝ)

theorem eta_two_le {u : ℕ} (hu : 1 ≤ (u:ℝ)) : etaTwo u ≤ ((2:ℝ)^u)^(1/2:ℝ) := by
  have hp : 0 < (u:ℝ) := by linarith
  have hn : (1:ℝ) ≤ 2^u := one_le_pow₀ (by norm_num)
  have ht := one_le_pow₀ (n := 2) hu
  unfold etaTwo
  rw [div_le_iff₀ (by positivity)]
  have he : (3:ℝ) = (27:ℝ)^(1/3:ℝ) := by
    rw [show (27:ℝ) = 3^(3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    3 = (27:ℝ)^(1/3:ℝ) := he
    _ ≤ ((2:ℝ)^u * (27 * (u:ℝ)^2 / 2^u))^(1/3:ℝ) := by
      apply rpow_le_rpow (by norm_num) _ (by norm_num)
      rw [← mul_div_assoc,mul_comm ((2:ℝ)^u),mul_div_cancel_right₀ _ (show (2:ℝ)^u ≠ 0 by positivity)]
      linarith
    _ ≤ _ := by rw [mul_rpow (by positivity) (by positivity)]
                exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn (by norm_num)) (by positivity)

theorem lemma91_noisy : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables 2 (Bits u) => NoisyEasy R (size (3 + 4/10^25) u)
      (etaTwo u * (2:ℝ)^u)) ≤ (2:ℝ)^(-(1/10^15:ℝ) * 2^u) := by
  filter_upwards [small_fits_two,eventually_ge_atTop 2,eventually_cast 1] with u hh hu h1
  rw [← failure_pow]
  refine (prob_mono ?_).trans hh
  rintro R ⟨f,b,hl,hf⟩
  have hn : NoisyEasy R (size (3+1/10^19) u) (1 * ((2:ℝ)^u)^(1/2:ℝ) * ((2:ℝ)^u)^(2-1:ℕ)) := by
    refine ⟨f,b,hl.trans (size_mono hu (by norm_num)),hf.trans ?_⟩
    rw [one_mul,show (2-1:ℕ) = 1 by decide,pow_one]
    exact mul_le_mul_of_nonneg_right (eta_two_le h1) (by positivity)
  obtain ⟨t,ht,he⟩ := near_of_count (by decide : 1 ≤ 2) (1/2) (c := 1) hn
  rw [one_mul] at he
  exact ⟨t,ht,he.all⟩

theorem theorem8_two : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables 2 (Bits u) => Easy R (size (3 + 4/10^25) u)) ≤
      (2:ℝ)^(-(1/10^15:ℝ) * 2^u) := by
  filter_upwards [lemma91_noisy] with u h
  exact (prob_mono (fun _ hh => Easy.noisy hh (by unfold etaTwo; positivity))).trans h

end
end FormulaComposition.Count

#check FormulaComposition.Count.theorem8_two
#print axioms FormulaComposition.Count.theorem8_two
#check FormulaComposition.Count.lemma91_noisy
#print axioms FormulaComposition.Count.lemma91_noisy

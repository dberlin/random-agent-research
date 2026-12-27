module

public import FormulaComposition.CountJump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Function Finset Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u : ℕ} {R : Tables k (Bits u)} {ε c L : ℝ}

theorem failure_pow (ε : ℝ) (u : ℕ) : exp (-ε * info u) = (2 : ℝ) ^ (-ε * 2 ^ u) := by
  rw [rpow_def_of_pos (by norm_num), info]; congr 1; ring

theorem near_of_count (hk : 1 ≤ k) (a : ℝ)
    (h : NoisyEasy R L (c * ((2 : ℝ) ^ u) ^ a * ((2 : ℝ) ^ u) ^ (k-1))) :
    ∃ t : Tree k u, (t.leaves : ℝ) ≤ L ∧ Near R (c * noise a u) univ (sub t) := by
  obtain ⟨f,b,hl,hf⟩ := h
  refine ⟨f.toNNF, by rwa [RawFormula.leaves_toNNF], id, fun x => xor b (xorValue R x),
    fun i _ => live_xor R b i, ?_⟩
  simp only [sub, id, RawFormula.eval_toNNF]
  have hx : (Fintype.card (Input k u) : ℝ) = ((2 : ℝ) ^ u) ^ (k-1) * 2 ^ u := by
    rw [← pow_succ, Nat.sub_add_cancel hk]; simp [Input, Bits]
  rw [prob_card, hx, div_le_iff₀ (by positivity)]
  refine hf.trans (le_of_eq ?_)
  unfold noise; field_simp

theorem lemma71_noisy (hk : 3 ≤ k) (he : 0 < ε) (he' : ε < 1) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => NoisyEasy R (size (2*k-1-ε) u)
      (((k : ℝ) + 1) * ((2 : ℝ)^u) ^ (1/10 : ℝ) * ((2 : ℝ)^u) ^ (k-1))) ≤
    (2 : ℝ) ^ (-(ε/5) * 2 ^ u) := by
  filter_upwards [small_fits (by omega : 2 ≤ k) he he'.le (by norm_num : 0 ≤ (1/5 : ℝ))
    (by norm_num), noise_dominate (by norm_num : (1/10 : ℝ) < 1/5) ((k : ℝ) + 1) 0] with u hh hd
  rw [← failure_pow]
  refine (prob_mono ?_).trans (hh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (info_pos u).le)))
  intro R h
  obtain ⟨t,hl,ht⟩ := near_of_count (by omega) _ h
  rw [pow_zero, mul_one] at hd
  exact ⟨t, hl, (ht.relax hd).all⟩

def Safe (ε : ℝ) (R : Tables k (Bits u)) :=
  Shield R (noise (1/40) u) (grow u (noise (1/40) u)) (grow u (grow u (noise (1/40) u)))
    (ε/8) (2 * k - 3 - ε/2) (2 * k - 5 - ε/2)

theorem shield_eventually (hk : 5 ≤ k) (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) => ¬Safe ε R) ≤ exp (-(ε/25) * info u) := by
  let M := (Fintype.card (Blocks.Group (k-1) k) : ℝ)
  let N := (Fintype.card (Blocks.Group (k-2) k) : ℝ)
  filter_upwards [scale_eventually (by norm_num : (0 : ℝ) ≤ 1/40) (by norm_num),
    good_eventually k (show ε / 10 < ε / 8 by linarith),
    resistant_rate (k := k) (by omega : 2 ≤ k-1) (by positivity : 0 < ε / 2) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num),
    resistant_rate (k := k) (by omega : 2 ≤ k-2) (by positivity : 0 < ε / 2) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num),
    noise_dominate (by norm_num : (1/40 : ℝ) < 1/10) 4 8,
    info_large (M+N) (show 0 < ε/10 - ε/25 by linarith)] with u sc hg h1 h2 hd hM
  rw [← grow_grow] at hd
  let P (R : Tables k (Bits u)) := ¬ Good (u^2) (cap k u) (price k u) (ε/8) R
  let Q (R : Tables k (Bits u)) := ¬ Resistant R (k-1) (noise (1/10) u) (size (2 * (k : ℝ) - 3 - ε/2) u)
  let T (R : Tables k (Bits u)) := ¬ Resistant R (k-2) (noise (1/10) u) (size (2 * (k : ℝ) - 5 - ε/2) u)
  have ha : 2 * ((k-1 : ℕ) : ℝ) - 1 - ε / 2 = 2 * (k : ℝ) - 3 - ε / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hb : 2 * ((k-2 : ℕ) : ℝ) - 1 - ε / 2 = 2 * (k : ℝ) - 5 - ε / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ha] at h1; rw [hb] at h2
  have hu : prob (fun R : Tables k (Bits u) => ¬Safe ε R) ≤ prob P + (prob Q + prob T) := by
    refine (Smooth.prob_split (P := P) (Q := fun R => Q R ∨ T R) ?_).trans
      (add_le_add le_rfl (Smooth.prob_split (fun _ h => h)))
    intro R hr
    by_contra! hn
    simp only [P,Q,T,not_not] at hn
    exact hr ⟨hn.1, sc, fun I hi t ht => hn.2.1 I hi t (ht.relax (sc.mono.2.trans hd)),
      fun I hi t ht => hn.2.2 I hi t (ht.relax hd)⟩
  refine hu.trans ((add_le_add hg (add_le_add h1 h2)).trans ?_)
  have hi : exp (-(ε / 2 / 4) * info u) ≤ exp (-(ε / 10) * info u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (info_pos u).le)
  have hn : 1 + (M + N) ≤ exp ((ε/10 - ε/25) * info u) := by linarith [add_one_le_exp ((ε/10 - ε/25) * info u)]
  have hc := mul_le_mul_of_nonneg_right hn (exp_pos (-(ε / 10) * info u)).le
  rw [← exp_add, show (ε/10 - ε/25) * info u + -(ε/10) * info u = -(ε/25) * info u by ring] at hc
  change _ + (M * _ + N * _) ≤ _
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ M + N by unfold M N; positivity)]

/-- Theorem 7, including the exact `N^(1/40) N^(k-1)` error count. -/
theorem theorem7_fixed (hk : 5 ≤ k) (he : 0 < ε) (he' : ε < 1) : ∃ u₀ : ℕ, ∀ u ≥ u₀,
    prob (fun R : Tables k (Bits u) => NoisyEasy R ((2 * k - ε) * 2 ^ u / logb 2 u)
      (((2 : ℝ)^u)^(1/40 : ℝ) * ((2 : ℝ)^u)^(k-1))) ≤ (2 : ℝ)^(-(ε / 25) * 2 ^ u) := by
  apply eventually_atTop.1
  filter_upwards [shield_eventually hk he he', price_small k zero_lt_one, eventually_ge_atTop 2,
    size_convert (by omega : 1 ≤ k) (2 * k - ε) (show 0 < ε / 4 by positivity)] with u hs hv hu hc
  rw [← failure_pow]
  refine (prob_mono ?_).trans hs
  intro R hr h
  obtain ⟨t,hl,ht⟩ := near_of_count (k := k) (R := R) (L := size (2*k - ε) u)
    (by omega) (c := 1) (1/40) (by rw [one_mul]; exact hr)
  rw [one_mul] at ht
  have hn := under_cap hu (hl.trans (size_mono hu (by linarith : 2 * (k : ℝ) - ε ≤ 2*k)))
  have hh := Shield.jump h hu hk he he' rfl hv t hn ht
  linarith [mul_le_mul_of_nonneg_right hl (price_pos k u).le]

theorem theorem7_poor (hk : 5 ≤ k) (he : 0 < ε) (he' : ε < 1) : FixedPoor k (2 - ε / k) := by
  apply FixedParity.poor
  obtain ⟨u₀,h⟩ := theorem7_fixed hk he he'
  refine ⟨ε / 25, by positivity, u₀, fun u hu => ?_⟩
  have hp : (k : ℝ) ≠ 0 := by positivity
  rw [linearBudget, sub_mul, div_mul_cancel₀ _ hp]
  exact (prob_mono (fun _ h' => Easy.noisy h' (by positivity))).trans (h u hu)

theorem theorem7_growing (he : 0 < ε) : Growing (2 - ε) := by
  refine Blocks.theorem7_growing (fun η h h' => ?_) ε he
  have hf := theorem7_fixed (by decide : 5 ≤ 5) h h'
  norm_num at hf
  simpa using hf

theorem theorem5_poor (hk : 2 ≤ k) (he : 0 < ε) : FixedPoor k (2 - (1 + ε) / k) := by
  apply FixedParity.poor
  obtain ⟨u₀,h⟩ := eventually_atTop.1 (theorem5_fixed hk he)
  refine ⟨min ε 1 / 4, by positivity, u₀, fun u hu => ?_⟩
  have hp : (k : ℝ) ≠ 0 := by positivity
  rw [linearBudget, sub_mul, div_mul_cancel₀ _ hp, ← sub_sub, ← failure_pow]
  exact h u hu

theorem theorem8_ge_five (hk : 5 ≤ k) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => Easy R (size (2 * k - 1 + 1/10^11) u)) ≤
      (2 : ℝ) ^ (-(1/10^12 : ℝ) * 2 ^ u) := by
  obtain ⟨u₀,h⟩ := theorem7_fixed hk (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
  filter_upwards [eventually_ge_atTop u₀, eventually_ge_atTop 2] with u hu h2
  refine (prob_mono ?_).trans ((h u hu).trans ?_)
  · rintro R ⟨f,hf,he⟩
    apply Easy.noisy _ (by positivity)
    exact ⟨f, hf.trans (size_mono h2 (by linarith)), he⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.lemma71_noisy
#print axioms FormulaComposition.Count.theorem7_fixed
#print axioms FormulaComposition.Count.theorem7_poor
#print axioms FormulaComposition.Count.theorem7_growing
#print axioms FormulaComposition.Count.theorem5_poor
#print axioms FormulaComposition.Count.theorem8_ge_five

module

public import FormulaComposition.SelectorGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u d L : ℕ} {R : Tables k (Bits u)} {h : Bits k → Bool} {δ p q v e ε : ℝ}

def cutRate (h : Bits k → Bool) := min (3/2 * (k : ℝ)) (k + (connectivity h : ℝ))

theorem cut_bound (good : Good d L v e R) (sc : Scale u d δ p q)
    (hv : 0 < v) (hv' : v < k - e) (hs : ∀ i, Surjective (R i)) (he : Essential h)
    (t : Tree k u) (hl : t.leaves ≤ L) (ht : ∀ x, sub t x false = h (fun i => R i (x i)))
    (he' : 0 ≤ e) : cutRate h - 2*e ≤ t.leaves*v := by
  by_contra! hlt
  have hp (i) : Pins d R (sub t) i :=
    (near_face (he.parity i) hs ht sc.nonneg).pin
      (mem_image.mpr ⟨0,mem_univ _,rfl⟩) (sc.pin (sc.mono.1.trans sc.mono.2))
  have hl' := good.full hl (can_sub t) hp
  have h2 : 2 ≤ t.leaves := by
    by_contra! h'
    have hle : (t.leaves : ℝ) ≤ 1 := by exact_mod_cast (show t.leaves ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hle hv.le]
  obtain ⟨c,w,rfl,h₁,h₂⟩ := binary_tree_one_separator t h2
  rw [Context.leaves_plug] at hl hl' hlt h₁ h₂
  rw [← bind_ctx] at ht
  push_cast at hlt
  have hc : 3 * (c.leavesCtx : ℝ) ≤ 2 * (c.leavesCtx + (w.leaves : ℝ)) := by
    exact_mod_cast (show 3*c.leavesCtx ≤ 2*(c.leavesCtx+w.leaves) by omega)
  have hw : 3 * (w.leaves : ℝ) ≤ 2 * (c.leavesCtx + (w.leaves : ℝ)) := by exact_mod_cast h₂
  have hb : cutRate h ≤ 3/2 * k := min_le_left _ _
  have hg := graph_cut good sc hs he (by omega) (by omega) (can_ctx c) (can_sub w) ht
    (by linarith [mul_le_mul_of_nonneg_right hc hv.le]) (by linarith [mul_le_mul_of_nonneg_right hw hv.le])
  linarith [show cutRate h ≤ k + (connectivity h : ℝ) from min_le_right _ _]

theorem nonsurj (k u : ℕ) : prob (fun R : Tables k (Bits u) => ¬∀ i, Surjective (R i)) ≤
    (k : ℝ) * (2 * exp (-info u)) := by
  have ht := prob_union univ (fun i : Fin k => fun R : Tables k (Bits u) => ¬Surjective (R i))
    _ (fun i _ => (Smooth.prob_coord i (fun r => ¬Surjective r)).trans_le (missing_bit u))
  rw [card_univ,Fintype.card_fin,neg_mul,← info] at ht
  refine (prob_mono ?_).trans ht
  intro R hr; push Not at hr; exact ⟨hr.choose,mem_univ _,hr.choose_spec⟩

/-- Theorem 6(2), vertex connectivity. The same random-table event works
for every essential outer predicate. -/
theorem theorem6_connectivity (hk : 3 ≤ k) (he : 0 < ε) : ∀ᶠ u : ℕ in atTop,
    prob (fun R : Tables k (Bits u) => ∃ h, Essential h ∧ Computes R h (size (cutRate h - ε) u)) ≤
      (2 : ℝ)^(-(min ε 1 / 8) * 2 ^ u) := by
  let η := min ε 1
  have hη : 0 < η := lt_min he zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : ∀ᶠ u : ℕ in atTop, ∀ h : Bits k → Bool,
      size (cutRate h - η) u * price k u < cutRate h - η + η/4 :=
    eventually_all.mpr fun h => size_convert (by omega : 1 ≤ k) _ (by positivity)
  filter_upwards [hc,good_eventually k (show η/4 < 3*η/8 by linarith),
    scale_eventually (le_refl (0 : ℝ)) zero_lt_one,price_small k zero_lt_one,
    info_large (2*(k : ℝ)) (show 0 < η/8 by positivity),eventually_ge_atTop 2] with u hs hg sc hv hi hu
  rw [← failure_pow]
  refine (Smooth.prob_split (P := fun R => ¬ Good (u^2) (cap k u) (price k u) (3*η/8) R)
    (Q := fun R => ¬∀ i, Surjective (R i)) ?_).trans ((add_le_add hg (nonsurj k u)).trans ?_)
  · rintro R ⟨h,he',f,hl,hf⟩
    by_contra! hn
    have ht : cutRate h ≤ 3/2 * k := min_le_left _ _
    have hb := hl.trans (size_mono hu (show cutRate h - ε ≤ cutRate h - η by
      linarith [show η ≤ ε from min_le_left _ _]))
    have hn' := under_cap hu (hb.trans (size_mono hu (by linarith : cutRate h - η ≤ 2 * k)))
    have hh := cut_bound hn.1 sc (price_pos k u) (by linarith) hn.2 he' f.toNNF
      (by rwa [RawFormula.leaves_toNNF]) (by simpa only [sub,RawFormula.eval_toNNF] using hf) (by positivity)
    rw [RawFormula.leaves_toNNF] at hh
    linarith [hs h,mul_le_mul_of_nonneg_right hb (price_pos k u).le]
  · have hm : exp (-info u) ≤ exp (-(η/4) * info u) := by
      apply exp_le_exp.mpr; linarith [mul_le_mul_of_nonneg_right hη' (info_pos u).le,info_pos u]
    have hb : 1 + 2*(k : ℝ) ≤ exp (η/8 * info u) := by linarith [add_one_le_exp (η/8 * info u)]
    have hw := mul_le_mul_of_nonneg_right hb (exp_pos (-(η/4)*info u)).le
    rw [← exp_add,show η/8 * info u + -(η/4) * info u = -(min ε 1 / 8) * info u by unfold η; ring] at hw
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) k)]

end
end FormulaComposition.Selector

#check FormulaComposition.Selector.theorem6_connectivity
#print axioms FormulaComposition.Selector.theorem6_connectivity

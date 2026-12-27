module

public import FormulaComposition.SelectorSingle
public import FormulaComposition.EntropyTwo
public import FormulaComposition.SelectorConnectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k s : ℕ}

private theorem all_groups (k : ℕ) (c : ℕ → ℝ)
    (ht : Tendsto (fun u => prob (fun R : Tables s (Bits u) => Easy R (size (c u) u))) atTop (nhds 0)) :
    Tendsto (fun u => prob (fun R : Tables k (Bits u) =>
      ¬∀ a : Blocks.Group s k, ¬Easy (R ∘ a) (size (c u) u))) atTop (nhds 0) := by
  have hc := ht.const_mul (Fintype.card (Blocks.Group s k) : ℝ)
  rw [mul_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => prob_nonneg _) (fun u => ?_)
  let P (R : Tables s (Bits u)) := Easy R (size (c u) u)
  have hb (a : Blocks.Group s k) (_ : a ∈ univ) : prob (fun R => P (R ∘ a)) ≤ prob P :=
    (mean_subarray a (fun R => bit (P R))).le
  have h := prob_union univ _ _ hb
  rw [card_univ] at h
  refine (prob_mono ?_).trans h
  intro R hr; push Not at hr; exact ⟨hr.choose,mem_univ _,hr.choose_spec⟩

def Below (R : Tables k (Bits u)) (h : Bits k → Bool) (L : ℝ) :=
  ∃ f : RawFormula (Coord k u), (f.leaves : ℝ) < L ∧ ∀ x, f.eval (flatten x) = h (fun i => R i (x i))

private theorem two_limit : Tendsto (fun u => prob (fun R : Tables 2 (Bits u) =>
    Easy R (size (3 + 4/10^25) u))) atTop (nhds 0) := by
  have ht : Tendsto (fun u => -(1/10^15:ℝ) * info u) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [info_large (-b) (by norm_num : (0:ℝ) < 1/10^15)] with u hu
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp ht) (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [theorem8_two] with u hu
  refine hu.trans_eq ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [Function.comp_apply, info]
  congr 1
  ring

/-- Theorem 6(2). The loss and exceptional probability both tend to zero.
The event is joint in all outer functions, not merely pointwise for each fixed function. -/
theorem theorem6_matching (k : ℕ) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (nhds 0) ∧
    Tendsto (fun u => prob (fun R : Tables k (Bits u) => ∃ h, Essential h ∧
      Below R h (size (k + (1 + 4/10^25) * fractional h - η u) u))) atTop (nhds 0) := by
  refine ⟨fun u => k * loss u, by simpa using loss_limit.const_mul (k : ℝ),?_⟩
  have h₁ := all_groups k (fun u => 1-loss u) single_limit
  have h₂ := all_groups k (fun _ => 3+4/10^25) two_limit
  have hi : Tendsto (fun u => -info u) atTop atBot := tendsto_atBot.mpr fun b => by
    filter_upwards [info_large (-b) zero_lt_one] with u hu
    linarith
  have hs := (tendsto_exp_atBot.comp hi).const_mul ((k : ℝ)*2)
  have h := hs.add (h₁.add h₂)
  simp only [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 2] with u hu
  let P (R : Tables k (Bits u)) := ¬∀ a : Blocks.Group 1 k, ¬Easy (R ∘ a) (size (1-loss u) u)
  let Q (R : Tables k (Bits u)) := ¬∀ a : Blocks.Group 2 k, ¬Easy (R ∘ a) (size (3+4/10^25) u)
  have hn := nonsurj k u
  rw [← mul_assoc] at hn
  refine (Smooth.prob_split (P := fun R => ¬∀ i, Surjective (R i)) (Q := fun R => P R ∨ Q R) ?_).trans
    (add_le_add hn (Smooth.prob_split fun _ hx => hx))
  rintro R ⟨h,he,f,hl,hf⟩
  by_contra! hx
  exact (not_lt.mpr (match_bound hu (loss_pos hu) hx.1 hx.2.1 hx.2.2 he f hf)) hl

end
end FormulaComposition.Selector

#check FormulaComposition.Selector.theorem6_matching
#print axioms FormulaComposition.Selector.theorem6_matching

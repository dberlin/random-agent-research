module

public import FormulaComposition.SelectorRate
public import FormulaComposition.SelectorInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

/-- Theorem 6(2), complete 3-uniform hypergraph XOR. For every fixed
number `k` of tables (the paper's `d`), this holds even simultaneously
for every bit encoding and every ordering of the selected triples. -/
theorem theorem6_hypergraph {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : ℕ in atTop, prob (fun R : Tables k (Bits u) => HyperEasy R (size (2*k-1-ε) u)) ≤
      (2 : ℝ)^(-(ε/4) * 2^u) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : Nonempty (Order k) := ⟨fun _ => ⟨0,by omega⟩⟩
  filter_upwards [sound_eventually (Order k) k 4 (show ε/4 < 3*ε/8 by linarith),
    scale_eventually (le_refl (0 : ℝ)) zero_lt_one,price_small 4 (show 0 < (1:ℝ)/2 by norm_num),
    size_convert (by decide : 1 ≤ 4) (2*k-1-ε) (show 0 < ε/4 by positivity),
    eventually_ge_atTop (Fintype.card (Order k → Bool)),eventually_ge_atTop 2] with u hg sc hv ht hw hu
  let c : (Order k → Bool) ↪ Fin u := ⟨fun f => Fin.castLE hw (Fintype.equivFin _ f),by
    intro f g h
    have hv := congrArg (@Fin.val u) h
    exact (Fintype.equivFin _).injective (Fin.ext hv)⟩
  rw [← failure_pow]
  refine (prob_mono ?_).trans (hg (grid c))
  intro R hr h
  obtain ⟨t,hl,hf⟩ := hyper_faces hk c hr sc.nonneg
  have hb := under_cap hu (hl.trans (size_mono hu (by linarith : 2*(k : ℝ)-1-ε ≤ 2*k)))
  have hp := mul_le_mul_of_nonneg_right hl (price_pos 4 u).le
  have hh := h.bound sc (price_pos 4 u) (by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.leaves) (price_pos 4 u).le]) t hb hf
  linarith

end
end FormulaComposition.Selector

#check FormulaComposition.Selector.theorem6_hypergraph
#print axioms FormulaComposition.Selector.theorem6_hypergraph

module

public import FormulaComposition.SelectorCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

/-- Loss of converting the counting alphabet to `log₂ u`, plus two letters. -/
def loss (u : ℕ) := size 1 u * price 1 u - 1 + 2 * price 1 u

theorem loss_pos {u : ℕ} (hu : 2 ≤ u) : 0 < loss u := by
  unfold loss; linarith [size_price_ge (le_refl 1) hu (zero_le_one' ℝ),price_pos 1 u]

theorem loss_limit : Tendsto loss atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with u hu using hb.trans (loss_pos hu)
  · filter_upwards [size_convert (le_refl 1) 1 (show 0 < b/2 by positivity),
      price_small 1 (show 0 < b/4 by positivity)] with u h₁ h₂
    unfold loss; linarith

theorem single_limit : Tendsto (fun u => prob (fun R : Tables 1 (Bits u) =>
    Easy R (size (1-loss u) u))) atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le (prob_nonneg _),fun b hb => ?_⟩
  filter_upwards [eventually_ge_atTop 2,loss_limit.eventually (gt_mem_nhds zero_lt_one),
    eventually_cast (1/b)] with u hu hl hb'
  let L := size (1-loss u) u
  let n := ⌊L⌋₊
  let out (P : Piece 1 u) : Tables 1 (Bits u) := fun _ z => P (fun _ => z) false
  have hs : (univ.filter fun R : Tables 1 (Bits u) => Easy R L) ⊆ (pieces 1 u n).image out := by
    intro R hR
    obtain ⟨f,hf,he⟩ := (mem_filter.mp hR).2
    have ht : Can n (sub f.toNNF) := by
      obtain ⟨t,ht,heq⟩ := can_sub f.toNNF
      rw [RawFormula.leaves_toNNF] at ht
      exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.le_floor hf) _),heq⟩
    refine mem_image.mpr ⟨_,ht.mem,funext fun i => funext fun z => ?_⟩
    simp only [out,sub,RawFormula.eval_toNNF,he]
    have hx := sign_xorValue R (fun _ => z)
    rw [xorSign,Fin.prod_univ_one] at hx
    rw [Subsingleton.elim i (0 : Fin 1)]
    cases h₁ : xorValue R (fun _ => z) <;> cases h₂ : R 0 z <;> first | rfl | norm_num [h₁,h₂,boolSign] at hx
  have hm := (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (pieces_card 1 u n)
  have hh : 0 ≤ L := by
    have hv : 0 < log (u : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < u))
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (show loss u < 1 from hl).le) (by positivity))
      (div_nonneg hv.le (log_pos (by norm_num)).le)
  have hw := mul_le_mul_of_nonneg_right (Nat.floor_le hh) (price_pos 1 u).le
  have hz : n * price 1 u ≤ 1 - 2 * price 1 u := by
    change (n : ℝ) * price 1 u ≤ size (1-loss u) u * price 1 u at hw
    rw [scaled (1-loss u)] at hw
    have hp := mul_le_mul_of_nonneg_left (size_price_ge (le_refl 1) hu (zero_le_one' ℝ)) (loss_pos hu).le
    linarith [show loss u = size 1 u * price 1 u - 1 + 2 * price 1 u from rfl]
  have hi : price 1 u * info u = log (alpha 1 u) := div_mul_cancel₀ _ (info_pos u).ne'
  rw [alpha_count] at hm
  have hc : (Fintype.card (Tables 1 (Bits u)) : ℝ) = exp (info u) := by
    simpa [Tables,Bits] using table_count 1 u
  rw [prob_card,hc]
  apply lt_of_le_of_lt (b := 1 / alpha 1 u)
  · rw [div_le_iff₀ (exp_pos _),one_div,← exp_log (zero_lt_one.trans (alpha_pos 1 u)),← exp_neg,← exp_add]
    refine hm.trans (exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_right hz (info_pos u).le]
  · rw [div_lt_iff₀ (zero_lt_one.trans (alpha_pos 1 u))]
    have hb'' := (div_le_iff₀ hb).mp hb'
    unfold alpha; push_cast; linarith

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.single_limit

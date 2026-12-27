module

public import Thm7_Entropy
public import CubeCount

/-!
# Theorem 7: linear total wires, and the entropy lower bound

Paper: "In particular the depth-four conclusion always holds for linear
_total_ wires", and "constant advantage at linear total cost at depth four needs
`Ω(B log b)` bits even in Shannon entropy".

* `theorem7Linear_of_depth4 : Theorem7Depth4 → Theorem7Linear`: linear total
  wires bound `W` and the output fan-in, hence `L ≤ ln(1 + C M) ≤ M / b`.
* `theorem7EntropyLower_of_linear : Theorem7Linear → Theorem7EntropyLower`, via
  `msgEntropy_ge_of_term_le`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

universe uG

namespace Thm7

variable {b B d : ℕ}

/-- Wire pins of a list, split by source layer. -/
theorem length_filter_wire_eq_sum (Q : Pin → Bool) (P : ℕ → Pin → Bool)
    (hQw : ∀ l i n, Q (Pin.wire l i n) = true) (hQc : ∀ v, Q (Pin.const v) = false)
    (hPw : ∀ l l' i n, P l (Pin.wire l' i n) = (l' == l)) (hPc : ∀ l v, P l (Pin.const v) = false)
    (n : ℕ) : ∀ ps : List Pin, (∀ l i neg, Pin.wire l i neg ∈ ps → l < n) →
      (ps.filter Q).length = ∑ l ∈ range n, (ps.filter (P l)).length
  | [], _ => by simp
  | p :: ps, h => by
    have ih := length_filter_wire_eq_sum Q P hQw hQc hPw hPc n ps
      (fun l i neg hm => h l i neg (List.mem_cons_of_mem _ hm))
    cases p with
    | const v =>
      simp only [List.filter_cons, hQc, hPc, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | wire l' i neg =>
      have hl' : l' < n := h l' i neg List.mem_cons_self
      simp only [List.filter_cons, hQw, hPw, ↓reduceIte, List.length_cons]
      have hs : ∑ l ∈ range n, ((if (l' == l) = true then Pin.wire l' i neg :: ps.filter (P l)
          else ps.filter (P l)).length) =
          ∑ l ∈ range n, ((ps.filter (P l)).length + if l' = l then 1 else 0) := by
        refine sum_congr rfl fun l _ => ?_
        by_cases h' : l' = l
        · simp [h']
        · simp [h']
      rw [hs, sum_add_distrib, sum_ite_eq, ih]
      simp [mem_range.2 hl']

/-- The output fan-in is at most the number of wires into the later layers. -/
theorem outputFanIn_le (C : Circuit b B d) (hC : C.WF) :
    C.outputFanIn ≤ ∑ l ∈ range (d - 1), C.outWires l := by
  have hd := hC.two_le
  rw [CubeCount.outputFanIn_eq]
  have hw : ∀ l i neg, Pin.wire l i neg ∈ (C.upper (d - 1) 0).pins → l < d - 1 := by
    intro l i neg hm
    exact (hC.wires (d - 1) (by omega) (by omega) 0 (by rw [hC.output]; omega) l i neg hm).1
  rw [length_filter_wire_eq_sum CubeCount.isWire (fun l p => match p with
      | .wire l' _ _ => l' == l
      | .const _ => false) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (d - 1) _ hw]
  refine sum_le_sum fun l _ => ?_
  unfold Circuit.outWires
  have hj : d - 1 ∈ (range d).filter (1 ≤ ·) := mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ i ∈ range (C.width j),
    ((C.upper j i).pins.filter fun p =>
      match p with
      | .wire l' _ _ => l' == l
      | .const _ => false).length) (fun _ _ => Nat.zero_le _) hj)
  have hi : 0 ∈ range (C.width (d - 1)) := mem_range.2 (by rw [hC.output]; omega)
  exact single_le_sum (f := fun i => ((C.upper (d - 1) i).pins.filter fun p =>
      match p with
      | .wire l' _ _ => l' == l
      | .const _ => false).length) (fun _ _ => Nat.zero_le _) hi

theorem outputCost_le_log (C : Circuit b B d) :
    C.outputCost ≤ Real.log (1 + C.outputFanIn) := by
  have h0 : 0 ≤ Real.log (1 + (C.outputFanIn : ℝ)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg C.outputFanIn : (0 : ℝ) ≤ _)])
  unfold Circuit.outputCost
  split
  · exact le_rfl
  · exact h0

theorem sum_outWires_le_totalWires (C : Circuit b B d) :
    ∑ l ∈ range (d - 1), C.outWires l ≤ totalWires C := by
  unfold totalWires
  omega

theorem wires_le_totalWires (C : Circuit b B d) : C.wires ≤ totalWires C := by
  refine le_trans ?_ (sum_outWires_le_totalWires C)
  unfold Circuit.wires
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun _ _ _ => Nat.zero_le _

theorem sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

theorem real_sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ 2 ≤ 2 ^ n := by
  exact_mod_cast sq_le_two_pow n hn

/-- `ln(1 + A 2^b) ≤ 2^b / b` for large `b`. -/
theorem log_le_two_pow_div (A : ℝ) (hA : 0 ≤ A) :
    ∃ b₁ : ℕ, ∀ b ≥ b₁, Real.log (1 + A * 2 ^ b) ≤ 2 ^ b / b := by
  refine ⟨max 4 ⌈4 * Real.log (1 + A)⌉₊, fun b hb => ?_⟩
  have hb4 : 4 ≤ b := le_of_max_le_left hb
  have hbA : 4 * Real.log (1 + A) ≤ b :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hb)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hlog2 : Real.log 2 < 3 / 4 := by
    have := Real.log_two_lt_d9
    linarith
  calc Real.log (1 + A * 2 ^ b) ≤ Real.log ((1 + A) * 2 ^ b) := by
        refine Real.log_le_log (by positivity) ?_
        have : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
        nlinarith
    _ = Real.log (1 + A) + b * Real.log 2 := by
        rw [Real.log_mul (by positivity) hM.ne', Real.log_pow]
    _ ≤ b := by nlinarith
    _ ≤ 2 ^ b / b := by
        rw [le_div_iff₀ hb0]
        nlinarith [real_sq_le_two_pow hb4]

end Thm7

open Thm7

/-- **Linear total wires** (paper: "the depth-four conclusion always holds for
linear total wires"). -/
theorem theorem7Linear_of_depth4 : Theorem7Depth4.{uG} → Theorem7Linear.{uG} := by
  intro h Cw c₀ C₀ hc₀ hC₀ q hq
  obtain ⟨c, hc, b₀, hb⟩ := h Cw 1 1 c₀ C₀ one_pos hc₀ hC₀ q hq
  obtain ⟨b₁, hb₁⟩ := log_le_two_pow_div (max Cw 0) (le_max_right _ _)
  refine ⟨c, hc, max b₀ b₁, fun b hb' B hB1 hB2 G _ u v Cf w hWF hq' hT => ?_⟩
  have hT' : (totalWires (Cf w) : ℝ) ≤ max Cw 0 * 2 ^ b :=
    hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine hb b (le_of_max_le_left hb') B hB1 hB2 G u v Cf w hWF hq' ?_ ?_
  · refine le_trans ?_ hT
    exact_mod_cast wires_le_totalWires (Cf w)
  · have hF : ((Cf w).outputFanIn : ℝ) ≤ max Cw 0 * 2 ^ b := by
      refine le_trans ?_ hT'
      exact_mod_cast (outputFanIn_le (Cf w) hWF).trans (sum_outWires_le_totalWires (Cf w))
    calc (Cf w).outputCost ≤ Real.log (1 + (Cf w).outputFanIn) := outputCost_le_log _
      _ ≤ Real.log (1 + max Cw 0 * 2 ^ b) :=
          Real.log_le_log (by positivity) (by linarith)
      _ ≤ 2 ^ b / b := hb₁ b (le_of_max_le_right hb')
      _ = 1 * 2 ^ b / (b : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, one_mul]

/-- **Entropy lower bound** from linear total wires (paper, "Entropy and
sharpness"). -/
theorem theorem7EntropyLower_of_linear : Theorem7Linear.{uG} → Theorem7EntropyLower.{uG} := by
  intro h Cw c₀ C₀ r₀ hc₀ hC₀ hr₀ q hq
  obtain ⟨c, hc, b₀, hb⟩ := h Cw c₀ C₀ hc₀ hC₀ q hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨r₀ * c / (2 * Real.log 2), by positivity,
    max (max b₀ 4) ⌈Real.log (2 / r₀) / (c * c₀)⌉₊, ?_⟩
  intro b hb' B hB1 hB2 G _ u v Cf hall hr
  have hb4 : 4 ≤ b := le_of_max_le_right (le_of_max_le_left hb')
  have hbb₀ : b₀ ≤ b := le_of_max_le_left (le_of_max_le_left hb')
  have hbL : Real.log (2 / r₀) / (c * c₀) ≤ b :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hb')
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hlogb : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le hb0]
    have := Real.exp_one_lt_d9
    have h4 : (4 : ℝ) ≤ b := by exact_mod_cast hb4
    linarith
  -- `B ≥ c₀ b`
  have hBb : c₀ * b ≤ B := by
    refine le_trans ?_ hB1
    rw [le_div_iff₀ hb0]
    have := real_sq_le_two_pow hb4
    nlinarith
  set K₀ := Real.exp (-c * B * Real.log b) with hK₀
  have hx : c * c₀ * b ≤ c * B * Real.log b := by
    have h1 : c * (c₀ * b) ≤ c * B := mul_le_mul_of_nonneg_left hBb hc.le
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have h2 : c * B ≤ c * B * Real.log b := le_mul_of_one_le_right (by positivity) hlogb
    linarith
  have hcc : 0 < c * c₀ := mul_pos hc hc₀
  have hL2 : Real.log (2 / r₀) ≤ c * B * Real.log b := by
    have := (div_le_iff₀ hcc).1 hbL
    nlinarith
  have hK0 : 0 < K₀ := Real.exp_pos _
  have hpos : 0 < c * B * Real.log b := by
    have : 0 < c * c₀ * b := by positivity
    linarith
  have hK1 : K₀ < 1 := by
    rw [hK₀]
    calc Real.exp (-c * B * Real.log b) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  have hKr : K₀ ≤ r₀ / 2 := by
    rw [hK₀]
    calc Real.exp (-c * B * Real.log b) ≤ Real.exp (-Real.log (2 / r₀)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = r₀ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have key := msgEntropy_ge_of_term_le u v Cf hK0 hK1 fun w =>
    hb b hbb₀ B hB1 hB2 G u v Cf w (hall w).1 (hall w).2.1 (hall w).2.2
  refine le_trans ?_ key
  have hlogK : Real.logb 2 (1 / K₀) = c * B * Real.log b / Real.log 2 := by
    rw [hK₀, one_div, ← Real.exp_neg, Real.logb, Real.log_exp]
    ring
  rw [hlogK]
  have hfrac : r₀ / 2 ≤ (selCorr u v Cf - K₀) / (1 - K₀) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hE : 0 ≤ c * B * Real.log b / Real.log 2 := by positivity
  calc r₀ * c / (2 * Real.log 2) * B * Real.log b =
        r₀ / 2 * (c * B * Real.log b / Real.log 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hE

end

end SelectiveLookup

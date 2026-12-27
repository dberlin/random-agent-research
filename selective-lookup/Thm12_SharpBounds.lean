module

public import Thm12_Scales

/-! # Uniform quarter-probe regime and resources of the symmetric obstruction -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Filter Real
noncomputable section

variable {b B : ℕ} {lam Δ A c ε η Cw : ℝ}

/-- The cutoff is independent of both exponents `A` and cardinalities `a`. -/
theorem quarter_regime (hl : 0 < lam) (hd : 0 < Δ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ A : ℝ, lam ≤ A →
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A →
      ∀ a h : ℕ, (2 : ℝ)^b / (b : ℝ)^A ≤ a → 4 * h ≤ mOf lam b a →
        ProbeOK lam Δ b a h ∧ (2 : ℝ)^(-(c * pStar lam b a h)) ≤ ε := by
  let K := -logb 2 ε / c
  filter_upwards [eventually_ge_atTop 1,
    eventually_atTop.mpr (ev_const_le_rpow (lam/40) 2 (by positivity)),
    eventually_atTop.mpr (ev_rpow_le_two_pow 0 K (1/2) (by norm_num))] with b hb hp hk
  intro A hA hmin a h ha hh
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hm := m_ge lam A hl hA b a hb ha
  have hq : 4 * (h : ℝ) ≤ mOf lam b a := by exact_mod_cast hh
  have hr : 1 ≤ sqrt ((2 : ℝ)^b) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ one_le_two)
  have hd' : 1 ≤ sqrt 2 + Δ := by linarith [sqrt2_pos]
  have hroot := le_mul_of_one_le_left (Real.sqrt_nonneg ((2 : ℝ)^b)) hd'
  have hstar : (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ pStar lam b a h := by
    unfold pStar; linarith only [hm,hq,hmin,hr,hroot]
  refine ⟨max_le ?_ hstar,?_⟩
  · rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by positivity) two_pos hp).trans (by unfold pStar; linarith)
  · have hK : K ≤ sqrt ((2 : ℝ)^b) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      simpa using hk
    have hle := (div_le_iff₀ hc).mp (hK.trans (hroot.trans hstar))
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith : -(c * pStar lam b a h) ≤ logb 2 ε)).trans_eq
        (Real.rpow_logb two_pos (by norm_num) he)

lemma Shape.groupOrder {C : Circuit b B 5} (hs : Shape C) (q : ℕ) : C.GroupOrderLe q := by
  intro j hj hj' i hi
  rcases (show j ≤ 2 ∨ j = 3 ∨ j = 4 by omega) with hj2 | rfl | rfl
  · rw [show (C.upper j i).rule = _ from hs.xor j hj hj2 i hi]; trivial
  · rw [show (C.upper 3 i).rule = _ from (hs.and i hi).1]; trivial
  · have hout : C.width 4 = 1 := hs.wf.output
    rw [show i = 0 by omega,show (C.upper 4 0).rule = _ from hs.out]; trivial

private lemma charged_pins (ps : List Pin) :
    (∑ l ∈ range (5 - 2), (ps.filter fun p => match p with
      | .wire l' _ _ => l' == l
      | .const _ => false).length) ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases p with
    | const v => simpa using ih.trans (Nat.le_succ _)
    | wire j i n =>
      let f := fun (l : ℕ) (p : Pin) => match p with
        | .wire l' _ _ => l' == l
        | .const _ => false
      have heq (l : ℕ) : ((Pin.wire j i n :: ps).filter (f l)).length =
          (ps.filter (f l)).length + if j = l then 1 else 0 := by
        by_cases h : j = l <;> simp [f,h]
      change (∑ l ∈ range (5 - 2), ((Pin.wire j i n :: ps).filter (f l)).length) ≤ _
      simp only [heq,sum_add_distrib,sum_ite_eq,List.length_cons]
      exact Nat.add_le_add ih (by split <;> omega)

/-- Charged occurrences form a subset of the pins counted by `totalWires`. -/
theorem charged_le_total (C : Circuit b B 5) : C.wires ≤ totalWires C := by
  unfold Circuit.wires Circuit.outWires totalWires
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [sum_comm,show ((range 5).filter (1 ≤ ·)) = Icc 1 4 by decide]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => charged_pins (C.upper j i).pins

private lemma fanIn_le_total {C : Circuit b B 5} (hs : Shape C) : C.outputFanIn ≤ totalWires C := by
  have hout : C.width 4 = 1 := hs.wf.output
  unfold Circuit.outputFanIn totalWires
  refine (List.length_filter_le _ _).trans (le_trans ?_ (Nat.le_add_left _ _))
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (show 4 ∈ Icc 1 4 by decide))
  rw [hout,sum_range_one]

/-- The original symmetric XOR output already satisfies the output proviso;
there is no need to replace it by a group gate. -/
theorem symmetric_budget (hl : 0 < lam) (hw : 0 < Cw) (hη : η < 1) :
    ∀ᶠ b : ℕ in atTop, ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) →
      ∀ B : ℕ, ∀ C : Circuit b B 5, Shape C → (totalWires C : ℝ) ≤ Cw * 2^b * numScales lam A →
      C.outputCost ≤ (1-η) * 2^b * log 2 := by
  have hη' : 0 < 1 - η := by linarith
  filter_upwards [eventually_ge_atTop 2,
    eventually_atTop.mpr (ev_rpow_le_two_pow 1 (Cw * (4/lam)) 1 one_pos),
    eventually_atTop.mpr (ev_rpow_le_two_pow 1 (3/(1-η)) 1 one_pos)] with b hb hJ hM
  intro A ha hu B C hs htot
  rw [Real.rpow_one,one_mul,Real.rpow_natCast] at hJ hM
  have hb2 : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hfan : (C.outputFanIn : ℝ) ≤ ((2 : ℝ)^b)^2 := by
    refine ((Nat.cast_le.mpr (fanIn_le_total hs)).trans htot).trans ?_
    refine (mul_le_mul_of_nonneg_left (scales_count hl ha hb2 hu) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hJ (by positivity : (0 : ℝ) ≤ 2^b)]
  have hle : 1 + (C.outputFanIn : ℝ) ≤ 2 * ((2 : ℝ)^b)^2 := by
    linarith [one_le_pow₀ (n := 2) (one_le_pow₀ (n := b) (one_le_two : (1 : ℝ) ≤ 2))]
  have hlim : 1 + 2 * (b : ℝ) ≤ (1-η) * 2^b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hη'] at hM
    linarith
  have hout : C.outputCost = log (1 + C.outputFanIn) := by
    unfold Circuit.outputCost
    rw [show (C.upper (5 - 1) 0).rule = Rule.symmetric (fun n => decide (n % 2 = 1)) from hs.out]
  rw [hout]
  refine (log_le_log (by positivity) hle).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hlim (log_pos one_lt_two).le]

#print axioms quarter_regime
#print axioms symmetric_budget
end
end SelectiveLookup.Thm12

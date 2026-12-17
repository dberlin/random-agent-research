import TreeModel
import TreeMarginals
import ScaleBound

/-! Explicit choices of both scale budgets in Theorem 3. All exponential
estimates below are natural exponentials; the entropy parameters use bits. -/
noncomputable section
namespace RestrictionEnvelope.Tree
open Real

def treeHeight (r : ℕ) : ℕ := ⌈logTwo r⌉₊
def leafLimit (U : ℝ) : ℕ := ⌈8*U/gap⌉₊
def nodeLimit (h : ℕ) (U : ℝ) : ℕ := ⌈8*((h:ℝ)+1)*U/gap⌉₊
def treeEta (R : ℕ) : ℝ := 1/(2:ℝ)^(2*R+4)
def treeA (R : ℕ) : ℝ := 8*((R:ℝ)+1)*logTwo (3*exp 1/treeEta R)
def treeGamma (R : ℕ) : ℝ := exp (-treeA R * log 2)
def treeLambda (R : ℕ) : ℝ := treeA R * treeGamma R * treeEta R / 2
def treeDelta (R : ℕ) : ℝ := 1/(2^20 * logTwo (exp 1/treeLambda R))

def treeB (h : ℕ) (U : ℝ) : ℕ :=
  let R := nodeLimit h U
  ⌊6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R)⌋₊ + 1

def treeN (R : ℕ) : ℕ := scales (treeLambda R) (treeDelta R)

private theorem log2_lower : 1/2 ≤ log 2 := by
  have h := lt_log_one_add_of_pos (by norm_num : (0:ℝ) < 1)
  norm_num at h
  linarith

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log2_upper : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- The ceiling supplies enough leaves and charges only a constant times `log (2r)`. -/
theorem treeHeight_bounds {r : ℕ} (hr : 2 ≤ r) :
    r ≤ 2^treeHeight r ∧ (treeHeight r : ℝ) + 1 ≤ 6 * log (2*r) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have pos : (0:ℝ) < r := by linarith
  have lr : 0 ≤ log r := log_nonneg (by linarith)
  constructor
  · have low := (div_le_iff₀ log2_pos).mp (Nat.le_ceil (logTwo r))
    rw [← log_pow] at low
    have h := (log_le_log_iff pos (by positivity)).mp low
    exact_mod_cast h
  · have cap : logTwo r ≤ 2 * log r := by
      apply (div_le_iff₀ log2_pos).mpr
      linarith only [mul_le_mul_of_nonneg_left log2_lower lr]
    have round := Nat.ceil_lt_add_one (show 0 ≤ logTwo r from div_nonneg lr log2_pos.le)
    rw [log_mul (by norm_num) pos.ne']
    unfold treeHeight
    linarith only [round, cap, lr, log2_lower]

theorem leafLimit_bounds {U : ℝ} (hU : 1 ≤ U) :
    8*U/gap ≤ (leafLimit U : ℝ) ∧ (leafLimit U : ℝ) ≤ (8/gap+1)*U := by
  have hg := gap_pos
  unfold leafLimit
  refine ⟨Nat.le_ceil _, ?_⟩
  have round := Nat.ceil_lt_add_one (show 0 ≤ 8*U/gap by positivity)
  simp only [div_eq_mul_inv] at round ⊢
  linarith only [round, hU]

theorem nodeLimit_bounds (h : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    8*((h:ℝ)+1)*U/gap ≤ (nodeLimit h U : ℝ) ∧
      (nodeLimit h U : ℝ) + 1 ≤ (8/gap+2)*((h:ℝ)+1)*U := by
  have hg := gap_pos
  have ht : 1 ≤ ((h:ℝ)+1)*U := one_le_mul_of_one_le_of_one_le (by simp) hU
  unfold nodeLimit
  refine ⟨Nat.le_ceil _, ?_⟩
  have round := Nat.ceil_lt_add_one (show 0 ≤ 8*((h:ℝ)+1)*U/gap by positivity)
  simp only [div_eq_mul_inv] at round ⊢
  linarith only [round, ht]

theorem treeEta_pos (R : ℕ) : 0 < treeEta R := by unfold treeEta; positivity

private theorem eta_log (R : ℕ) :
    0 ≤ -log (treeEta R) ∧ -log (treeEta R) ≤ 4*((R:ℝ)+1) := by
  unfold treeEta
  rw [one_div, log_inv, neg_neg, log_pow]
  push_cast
  constructor
  · exact mul_nonneg (by positivity) log2_pos.le
  · have h := mul_le_mul_of_nonneg_left log2_upper (by positivity : 0 ≤ 2*(R:ℝ)+4)
    linarith [Nat.cast_nonneg (α := ℝ) R]

/-- The exponent in `1/γ` is quadratic in the number of owned nodes. -/
private theorem exponent_bounds (R : ℕ) :
    1 ≤ treeA R * log 2 ∧ treeA R * log 2 ≤ 56*((R:ℝ)+1)^2 := by
  have eq : treeA R * log 2 = 8*((R:ℝ)+1)*(log 3 + 1 - log (treeEta R)) := by
    unfold treeA logTwo
    rw [mul_assoc, div_mul_cancel₀ _ log2_pos.ne', log_div (by positivity) (treeEta_pos R).ne',
      log_mul (by norm_num) (exp_ne_zero _), log_exp]
  rw [eq]
  obtain ⟨low, high⟩ := eta_log R
  have nn := Nat.cast_nonneg (α := ℝ) R
  constructor
  · apply one_le_mul_of_one_le_of_one_le
    · linarith
    · linarith only [low, log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  · have h : log 3 + 1 - log (treeEta R) ≤ 7*((R:ℝ)+1) := by
      linarith only [high, nn, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*((R:ℝ)+1))]

theorem treeA_ge_one (R : ℕ) : 1 ≤ treeA R := by
  have h := (exponent_bounds R).1
  have ha := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one h) log2_pos.le
  exact h.trans (mul_le_of_le_one_right ha.le log2_upper)

theorem treeLambda_pos (R : ℕ) : 0 < treeLambda R := by
  have ha := zero_lt_one.trans_le (treeA_ge_one R)
  have he := treeEta_pos R
  unfold treeLambda treeGamma
  positivity

private theorem lambda_log (R : ℕ) :
    log (treeLambda R) = log (treeA R) - treeA R * log 2 + log (treeEta R) - log 2 := by
  have ha := zero_lt_one.trans_le (treeA_ge_one R)
  have he := treeEta_pos R
  unfold treeLambda treeGamma
  rw [log_div (by positivity) (by norm_num), log_mul (by positivity) he.ne',
    log_mul ha.ne' (exp_ne_zero _), log_exp]
  ring

theorem treeLambda_le_half (R : ℕ) : treeLambda R ≤ 1/2 := by
  have ha := zero_lt_one.trans_le (treeA_ge_one R)
  have tangent := log_le_sub_one_of_pos (half_pos ha)
  rw [log_div ha.ne' (by norm_num)] at tangent
  apply (log_le_log_iff (treeLambda_pos R) (by norm_num)).mp
  rw [lambda_log, one_div, log_inv]
  linarith only [tangent, log2_upper, mul_le_mul_of_nonneg_left log2_lower ha.le, (eta_log R).1]

private theorem loss_bounds (R : ℕ) :
    0 ≤ log (1/treeLambda R) ∧ log (1/treeLambda R) ≤ 61*((R:ℝ)+1)^2 := by
  constructor
  · apply log_nonneg
    rw [le_div_iff₀ (treeLambda_pos R)]
    linarith only [treeLambda_le_half R]
  · rw [one_div, log_inv, lambda_log]
    have nn := Nat.cast_nonneg (α := ℝ) R
    nlinarith only [log_nonneg (treeA_ge_one R), (exponent_bounds R).2, (eta_log R).2,
      log2_upper, nn, sq_nonneg (R:ℝ)]

private theorem tolerance_log (R : ℕ) :
    1 ≤ logTwo (exp 1/treeLambda R) ∧
      logTwo (exp 1/treeLambda R) ≤ 2*(1 + log (1/treeLambda R)) := by
  unfold logTwo
  rw [log_div (exp_ne_zero _) (treeLambda_pos R).ne', log_exp,
    show 1 - log (treeLambda R) = 1 + log (1/treeLambda R) by rw [one_div, log_inv]; ring]
  have loss := (loss_bounds R).1
  constructor
  · rw [le_div_iff₀ log2_pos]
    linarith only [log2_upper, loss]
  · rw [div_le_iff₀ log2_pos]
    linarith only [mul_le_mul_of_nonneg_left log2_lower (by linarith : 0 ≤ 1 + log (1/treeLambda R))]

theorem treeDelta_bounds (R : ℕ) : 0 < treeDelta R ∧ treeDelta R ≤ 1 := by
  have h := (tolerance_log R).1
  unfold treeDelta
  have pos := zero_lt_one.trans_le h
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

/-- The envelope phase costs only a quadratic polynomial in log loss. -/
theorem treeN_bounds (R : ℕ) :
    0 < treeN R ∧ 1 < treeLambda R * (1+treeDelta R/2)^treeN R ∧
      (treeN R : ℝ) ≤ 2^23 * (1 + log (1/treeLambda R))^2 + 1 := by
  have ha := treeLambda_pos R
  obtain ⟨hd, hs⟩ := treeDelta_bounds R
  refine ⟨Nat.succ_pos _, scales_suffice ha hd hs, ?_⟩
  refine (scales_le ha (by linarith only [treeLambda_le_half R]) hd).trans ?_
  unfold treeDelta
  rw [div_div_eq_mul_div, div_one]
  have hl := (loss_bounds R).1
  have h := mul_le_mul_of_nonneg_left (tolerance_log R).2 hl
  linarith only [h, hl]

private theorem quad_ge_one (R : ℕ) : 1 ≤ ((R:ℝ)+1)^2 :=
  one_le_pow₀ (by simp)

private theorem envelope_cost (R : ℕ) :
    (treeN R : ℝ) ≤ exp ((145+gap)*((R:ℝ)+1)^2) + 1 := by
  let L := log (1/treeLambda R)
  have cost := (treeN_bounds R).2.2
  refine cost.trans (add_le_add_left ?_ _)
  have sq : (1+L)^2 ≤ exp (2*L) := by
    rw [two_mul, exp_add, sq]
    exact mul_self_le_mul_self (by linarith only [show 0 ≤ L from (loss_bounds R).1])
      (by rw [add_comm]; exact add_one_le_exp L)
  refine le_trans (mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ 2^23)) ?_
  have e : (2:ℝ)^23 = exp (23 * log 2) := by
    simpa [exp_log (by norm_num : (0:ℝ) < 2)] using (exp_nat_mul (log 2) 23).symm
  rw [e, ← exp_add, exp_le_exp]
  have hg := mul_nonneg gap_pos.le (sq_nonneg ((R:ℝ)+1))
  linarith only [log2_upper, quad_ge_one R, hg, show L ≤ 61*((R:ℝ)+1)^2 from (loss_bounds R).2]

/-- Rewriting the threshold using λ avoids a separate estimate of `1/γ`. -/
private theorem initial_cost (h : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    (treeB h U : ℝ) ≤ exp ((145+gap)*((nodeLimit h U:ℝ)+1)^2) + 1 := by
  let R := nodeLimit h U
  let t := 3*((h:ℝ)+1)*U
  have ht : 0 < t := by unfold t; positivity
  have ha := treeLambda_pos R
  have eq : 6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R) = t/treeLambda R := by
    unfold t treeLambda
    rw [div_div_eq_mul_div]
    ring
  change (↑(⌊6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R)⌋₊+1) : ℝ) ≤ _
  rw [eq, Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  refine (Nat.floor_le (div_pos ht ha).le).trans ?_
  apply (log_le_log_iff (div_pos ht ha) (exp_pos _)).mp
  rw [log_div ht.ne' ha.ne', log_exp]
  have bound : t ≤ gap * ((R:ℝ)+1)^2 := by
    have first : 8*((h:ℝ)+1)*U ≤ (R:ℝ)*gap :=
      (div_le_iff₀ gap_pos).mp (nodeLimit_bounds h hU).1
    have le : (R:ℝ) ≤ ((R:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) R]
    unfold t at ht ⊢
    linarith only [ht, first, mul_le_mul_of_nonneg_left le gap_pos.le]
  have loss := (loss_bounds R).2
  rw [one_div, log_inv] at loss
  change _ ≤ (145+gap)*((R:ℝ)+1)^2
  linarith only [loss, bound, log_le_sub_one_of_pos ht, quad_ge_one R]

private theorem both_costs (h : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    let R := nodeLimit h U
    ((treeB h U + treeN R : ℕ) : ℝ) ≤ exp ((147+gap)*((R:ℝ)+1)^2) := by
  intro R
  rw [Nat.cast_add]
  have hg := gap_pos
  have q := quad_ge_one R
  have low : 1 ≤ exp ((145+gap)*((R:ℝ)+1)^2) := one_le_exp_iff.mpr (by positivity)
  have four : (4:ℝ) ≤ exp (2*((R:ℝ)+1)^2) := by
    apply (log_le_log_iff (by norm_num) (exp_pos _)).mp
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), log_exp]
    linarith only [log2_upper, q]
  rw [show (147+gap)*((R:ℝ)+1)^2 = 2*((R:ℝ)+1)^2 + (145+gap)*((R:ℝ)+1)^2 by ring,
    exp_add]
  have base : (treeB h U : ℝ) ≤ exp ((145+gap)*((R:ℝ)+1)^2)+1 := initial_cost h hU
  linarith only [base, envelope_cost R, low, mul_le_mul_of_nonneg_right four
    (exp_pos ((145+gap)*((R:ℝ)+1)^2)).le]

/-- Quantitative last sentence of Theorem 3. The chosen `B` and `N` satisfy
both strict inequalities and are independent of the starting retention rate.
The additional room condition is exactly `2^(B+N)*u ≤ 1`. -/
theorem tree_scale_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (U : ℝ), 2 ≤ r → 1 ≤ U →
      let h := treeHeight r
      let R := nodeLimit h U
      let B := treeB h U
      let N := treeN R
      r ≤ 2^h ∧ 0 < treeLambda R ∧ treeLambda R ≤ 1/2 ∧
      0 < treeDelta R ∧ treeDelta R ≤ 1 ∧ 0 < B ∧ 0 < N ∧
      6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R) < B ∧
      1 < treeLambda R * (1+treeDelta R/2)^N ∧
      ((B+N:ℕ):ℝ) ≤ exp (C * U^2 * log (2*r)^2) := by
  have hg := gap_pos
  refine ⟨(147+gap)*((8/gap+2)*6)^2, by positivity, ?_⟩
  intro r U hr hU h R B N
  obtain ⟨cover, height⟩ := treeHeight_bounds hr
  obtain ⟨hd, small⟩ := treeDelta_bounds R
  obtain ⟨hn, long, _⟩ := treeN_bounds R
  refine ⟨cover, treeLambda_pos R, treeLambda_le_half R, hd, small, Nat.succ_pos _, hn,
    ?_, long, ?_⟩
  · change _ < (↑(⌊6*((h:ℝ)+1)*U/(treeA R*treeGamma R*treeEta R)⌋₊+1) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · refine (both_costs h hU).trans (exp_le_exp.mpr ?_)
    have bound : (R:ℝ)+1 ≤ (8/gap+2)*(6*log (2*r))*U :=
      (nodeLimit_bounds h hU).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left height (by positivity)) (by positivity))
    have sq := pow_le_pow_left₀ (by positivity) bound 2
    exact (mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ 147+gap)).trans (le_of_eq (by ring))

#print axioms treeHeight_bounds
#print axioms leafLimit_bounds
#print axioms nodeLimit_bounds
#print axioms treeN_bounds
#print axioms tree_scale_bound
end RestrictionEnvelope.Tree

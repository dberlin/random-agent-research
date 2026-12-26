module

public import BudgetPins
public import LadderConsequences

@[expose] public section
noncomputable section
namespace Multi.BudgetPins
open Finset Multi.ParityEdges Multi.QueryTail Multi.LadderConsequences

variable {b d p q : ℕ}

/-- The unpinned coordinates, with a finite numbering chosen only for the proof. -/
abbrev Free (a : Pins b) := ↥(a.fixedᶜ : Finset (Fin b))

variable (a : Pins b) (e : Free a ≃ Fin d)

def fill (y : Cube d) : Cube b := fun j =>
  if h : j ∈ a.fixedᶜ then y (e ⟨j,h⟩) else a.word j

theorem fill_respects (y : Cube d) : Respects a (fill a e y) := by
  intro j hj
  simp [fill, hj]

def pinnedOdd : Bool := decide ((∑ j ∈ a.fixed, (a.word j).toNat) % 2 = 1)

theorem fill_parity (y : Cube d) :
    parity (fill a e y) = if pinnedOdd a then !parity y else parity y := by
  have hfixed : (∑ j ∈ a.fixed, (fill a e y j).toNat) =
      ∑ j ∈ a.fixed, (a.word j).toNat :=
    sum_congr rfl fun j hj => congrArg Bool.toNat (fill_respects a e y j hj)
  have hfree : (∑ j ∈ a.fixedᶜ, (fill a e y j).toNat) = ∑ i, (y i).toNat := by
    rw [← Finset.sum_attach, ← e.sum_comp (fun i => (y i).toNat)]
    exact sum_congr rfl fun j _ => by simp [fill, j.property]
  unfold parity pinnedOdd
  rw [← sum_add_sum_compl a.fixed, hfixed, hfree]
  apply Bool.eq_iff_iff.mpr
  split <;> simp_all only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] <;> omega

/-- Correct an odd pinned prefix by complementing one residual input. -/
def orient (i : Fin d) (y : Cube d) : Cube d :=
  if pinnedOdd a then ParityEdges.flip i y else y

theorem oriented_parity (i : Fin d) (y : Cube d) :
    parity (fill a e (orient a i y)) = parity y := by
  rw [fill_parity]
  cases h : pinnedOdd a <;> simp [orient, h, parity_flip]

/-- Replace a pinned literal by its truth value and a free literal by its
renumbered (and, if necessary, complemented) version. -/
def restrictQuery (i : Fin d) : Query b → Query d
  | .stop v => .stop v
  | .lit j pol tail =>
    if h : j ∈ a.fixedᶜ then
      let k := e ⟨j,h⟩
      .lit k (if pinnedOdd a ∧ k = i then !pol else pol) (restrictQuery i tail)
    else if a.word j = pol then .stop true else restrictQuery i tail

theorem restrictQuery_eval (i : Fin d) (u : Query b) (y : Cube d) :
    evalQuery (restrictQuery a e i u) y = evalQuery u (fill a e (orient a i y)) := by
  induction u with
  | stop v => rfl
  | lit j pol tail ih =>
    by_cases hj : j ∈ a.fixedᶜ
    · simp only [restrictQuery, hj, ↓reduceDIte, evalQuery, ih, fill]
      cases h : pinnedOdd a <;> by_cases hi : e ⟨j,hj⟩ = i <;>
        simp [orient, h, ParityEdges.flip, hi]
      cases y i <;> cases pol <;> rfl
    · by_cases hv : a.word j = pol <;> simp [restrictQuery, hj, hv, evalQuery, fill, ih]

def restrictTree (i : Fin d) : {p : ℕ} → QueryTree b p → QueryTree d p
  | _, .leaf v => .leaf v
  | _, .branch u next => .branch (restrictQuery a e i u) fun z => restrictTree i (next z)

theorem restrictTree_eval (i : Fin d) (t : QueryTree b p) (y : Cube d) :
    evalTree (restrictTree a e i t) y = evalTree t (fill a e (orient a i y)) := by
  induction t with
  | leaf v => rfl
  | branch u next ih => simp only [restrictTree, evalTree, restrictQuery_eval, ih]

include e in
/-- An exact map on the full cube with a fixed budget on this fiber has the
single-output lower bound at its *residual* dimension, without a budget-bit
factor in the number of small tables. -/
theorem fiber_lower (hd : 0 < d) (hp : 1 ≤ p) (hpd : p ≤ d)
    {u : ℕ} (hu : 1 ≤ u) (ts : List (QueryTree b p)) (len : ts.length = 2^u) (s : ℕ)
    (correct : ∀ x, Respects a x →
      (HasSmallScalarCost hu 0 s (output (ts.map compileTree) x) ↔ parity x = false)) :
    let K : ℕ := (s+1)*(u+s)*(3*(u+s)^2)^s
    (1:ℝ) ≤ (16 * p * Real.logb 2 (2 * K * d / p) + 9 * p + 8 * Real.logb 2 (2^u : ℕ)) / d := by
  classical
  intro K
  let i : Fin d := ⟨0,hd⟩
  let us := ts.map (restrictTree a e i)
  let rs := us.map compileTree
  let S := (univ.image (output rs)).filter (HasSmallScalarCost hu 0 s)
  have set_eq : accepted rs S = side d false := by
    ext y
    have he : output rs y = output (ts.map compileTree) (fill a e (orient a i y)) := by
      unfold rs
      rw [output_compileTree, output_compileTree]
      simp only [us, List.map_map, Function.comp_def, restrictTree_eval]
    have mem : output rs y ∈ univ.image (output rs) := mem_image_of_mem _ (mem_univ _)
    simp only [accepted, S, side, mem_filter, mem_univ, mem, true_and]
    rw [he, correct _ (fill_respects a e (orient a i y)), oriented_parity]
  have odd : prob true (accepted rs S) = 0 := by
    have empty : side d true ∩ side d false = ∅ := by
      ext y; simp [side]
    rw [set_eq, prob, empty, card_empty, Nat.cast_zero, zero_div]
  have even : prob false (accepted rs S) = 1 := by
    rw [set_eq, prob, inter_self, side_card hd, div_self (by positivity)]
  have h := adaptive_budget_fraction_lower hd p hp hpd u 0 s hu us (by simp [us, len]) S
    (fun _ hy => (mem_filter.mp hy).2) odd
  change prob false (accepted rs S) ≤ _ at h
  rw [even] at h
  simpa only [K, pow_zero, one_mul, Nat.add_zero] using h

/-- The budget rows can use a different query depth `q` from the table rows.
The forced budget, dimension, and odd completion all come from the same pins. -/
theorem forced_budget_lower (hp : 1 ≤ p) {u : ℕ} (hu : 1 ≤ u)
    (ts : List (QueryTree b p)) (bs : List (QueryTree b q)) (len : ts.length = 2^u)
    (room : p + q * bs.length ≤ b) (decode : List Bool → ℕ)
    (correct : ∀ x, (HasSmallScalarCost hu 0 (decode (output (bs.map compileTree) x))
      (output (ts.map compileTree) x) ↔ parity x = false)) :
    let r := forceBudget (blank b) bs
    let d := b - r.1.fixed.card
    let s := decode r.2
    let K : ℕ := (s+1)*(u+s)*(3*(u+s)^2)^s
    b - q * bs.length ≤ d ∧
    (1:ℝ) ≤ (16 * p * Real.logb 2 (2 * K * d / p) + 9 * p + 8 * Real.logb 2 (2^u : ℕ)) / d ∧
    ∃ x, Respects r.1 x ∧ parity x = true ∧ output (bs.map compileTree) x = r.2 ∧
      ¬ HasSmallScalarCost hu 0 s (output (ts.map compileTree) x) := by
  intro r d s K
  obtain ⟨cost, same, ⟨i,hi⟩, edge⟩ := common_budget_edge bs (by omega)
  have lower : b - q * bs.length ≤ d := Nat.sub_le_sub_left cost b
  have pd : p ≤ d := by omega
  have spec (x) (hx : Respects r.1 x) := by
    have h := correct x
    rw [same x hx] at h
    exact h
  refine ⟨lower, ?_, ?_⟩
  · let num : Free r.1 ≃ Fin d := Fintype.equivFinOfCardEq (by
      simp [Free, d])
    exact fiber_lower r.1 num (by omega) hp pd hu ts len s spec
  · have hw : Respects r.1 r.1.word := fun _ _ => rfl
    suffices ∃ x, Respects r.1 x ∧ parity x = true by
      obtain ⟨x,hx,odd⟩ := this
      exact ⟨x,hx,odd,same x hx, fun small => Bool.noConfusion (odd.symm.trans ((spec x hx).mp small))⟩
    cases h : parity r.1.word with
    | true => exact ⟨_,hw,h⟩
    | false =>
      refine ⟨ParityEdges.flip i r.1.word, ?_, by rw [(edge i hi _ hw).1, h]; rfl⟩
      intro j hj
      have ne : j ≠ i := fun eq => hi (eq ▸ hj)
      simp [ParityEdges.flip, ne]

private theorem log_power (m : ℕ) : Real.logb 2 ((2^m : ℕ) : ℝ) = m := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

private theorem description_bits {u s t : ℕ} (hu : 1 ≤ u) (ut : u ≤ t)
    (sd : s < d) (dt : d ≤ 2^t) :
    2 * ((s+1)*(u+s)*(3*(u+s)^2)^s) * d ≤ 2^(6*t*(s+1)) := by
  have hs : s + 1 ≤ 2^t := sd.trans_le dt
  have hsum : u+s ≤ 2^(t+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := t)
    omega
  have gate : 3*(u+s)^2 ≤ 2^(2+(t+1)*2) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hsum _)
  calc
    _ ≤ 2 * (2^t * 2^(t+1) * (2^(2+(t+1)*2))^s) * 2^t := by gcongr
    _ = 2^(1+(t+(t+1)+(2+(t+1)*2)*s)+t) := by
      conv_rhs =>
        rw [pow_add, pow_add 2 1, pow_one, pow_add 2 (t+(t+1)), pow_add 2 t (t+1),
          pow_mul 2 (2+(t+1)*2) s]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right s (hu.trans ut)])

private theorem linear_bound {u s t : ℕ} (hu : 1 ≤ u) (ut : u ≤ t)
    (dt : d ≤ 2^t) (hp : 1 ≤ p) (hd : 0 < d)
    (bias : let K : ℕ := (s+1)*(u+s)*(3*(u+s)^2)^s
      (1:ℝ) ≤ (16 * p * Real.logb 2 (2 * K * d / p) + 9 * p + 8 * Real.logb 2 (2^u : ℕ)) / d) :
    d ≤ 113 * p * t * (s+1) := by
  have ht : 1 ≤ t := hu.trans ut
  have one : 1 ≤ p*t := Nat.mul_pos hp ht
  by_cases sd : s < d
  · let K : ℕ := (s+1)*(u+s)*(3*(u+s)^2)^s
    have hK : 0 < K := by unfold K; positivity
    have step : 2 * (K:ℝ) * d / p ≤ ((2^(6*t*(s+1)) : ℕ) : ℝ) := by
      apply (div_le_self (by positivity) (by exact_mod_cast hp : (1:ℝ) ≤ p)).trans
      exact_mod_cast description_bits hu ut sd dt
    have logle := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) step
    rw [log_power] at logle
    have bound := (le_div_iff₀ (by positivity : (0:ℝ) < d)).mp bias
    rw [one_mul, log_power] at bound
    have pc : p ≤ p*t*(s+1) :=
      (Nat.le_mul_of_pos_right p ht).trans (Nat.le_mul_of_pos_right _ (by omega))
    have uc : u ≤ p*t*(s+1) :=
      (ut.trans (Nat.le_mul_of_pos_left t hp)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have price := mul_le_mul_of_nonneg_left logle (by positivity : (0:ℝ) ≤ 16*p)
    have pc' : (p:ℝ) ≤ ↑(p*t*(s+1)) := by exact_mod_cast pc
    have uc' : (u:ℝ) ≤ ↑(p*t*(s+1)) := by exact_mod_cast uc
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast at price pc' uc' ⊢
    linarith only [bound, price, pc', uc']
  · have big : 1 ≤ 113*p*t := by rw [mul_assoc]; omega
    exact (show d ≤ s+1 by omega).trans (Nat.le_mul_of_pos_left _ big)

/-- A finite scalar circuit lower bound, with no restriction on the range of
the budget decoder. The forced budget itself and an actual odd table witness
use the same query answers. Here `t` can be any positive address envelope
covering both the scalar arity and the logarithm of the switch count. -/
theorem forced_scalar_cost (hp : 1 ≤ p) {u t : ℕ} (hu : 1 ≤ u) (ut : u ≤ t)
    (bt : b ≤ 2^t) (ts : List (QueryTree b p)) (bs : List (QueryTree b q))
    (room : p + q * bs.length ≤ b) (decode : List Bool → ℕ)
    (table : Cube b → Table (Fin (u-1)))
    (realize : ∀ x, output (ts.map compileTree) x =
      encodeScalarOutput hu 0 (table x, Fin.elim0))
    (correct : ∀ x, (Fits {table x} (decode (output (bs.map compileTree) x)) ↔
      parity x = false)) :
    let r := forceBudget (blank b) bs
    let s := decode r.2
    b - q * bs.length ≤ 113 * p * t * (s+1) ∧
    ∃ x, Respects r.1 x ∧ parity x = true ∧ output (bs.map compileTree) x = r.2 ∧
      ¬ Fits {table x} s := by
  intro r s
  have len : ts.length = 2^u := by
    have h := congrArg List.length (realize (blank b).word)
    simpa only [output_compileTree, List.length_map, encodeScalarOutput_length, Nat.add_zero] using h
  have model (x : Cube b) (m : ℕ) :
      HasSmallScalarCost hu 0 m (output (ts.map compileTree) x) ↔ Fits {table x} m := by
    rw [realize]
    constructor
    · rintro ⟨z,hz,eq⟩
      rw [encodeScalarOutput_injective hu 0 eq] at hz
      exact hz
    · exact fun h => ⟨_,h,rfl⟩
  obtain ⟨lower,ineq,x,hx,odd,budget,no⟩ :=
    forced_budget_lower hp hu ts bs len room decode (fun x => (model x _).trans (correct x))
  have dt : b - r.1.fixed.card ≤ 2^t := (Nat.sub_le _ _).trans bt
  have hd : 0 < b - r.1.fixed.card := lt_of_lt_of_le (by omega) lower
  exact ⟨lower.trans (linear_bound hu ut dt hp hd ineq), x,hx,odd,budget,
    fun fit => no ((model x s).mpr fit)⟩

#check forced_scalar_cost
#print axioms forced_scalar_cost
#check forced_budget_lower
#print axioms fill_parity
#print axioms oriented_parity
#print axioms restrictQuery_eval
#print axioms restrictTree_eval
#print axioms fiber_lower
#print axioms forced_budget_lower
end Multi.BudgetPins

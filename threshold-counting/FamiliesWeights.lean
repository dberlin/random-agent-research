module

public import RationalGreedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Theorem 5, the weights. Every event `S` of a family carries the weight
`∏ a ∈ S, w a`. The program stores only the atom weights `w a`; the sums over
all events are the product formulas `total` and `share` below, which this file
proves equal to the subset sums. The second half is the potential argument for
an arbitrary sequence of answer patterns, with no reference to how the
patterns were produced. -/


namespace ThresholdCounting.Families
open Finset

section One
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Weight of one event. This is never computed by the algorithm. -/
def subsetWeight (u : Ω → ℚ) (S : Finset Ω) : ℚ := ∏ a ∈ S, u a

/-- Computed sum of the weights of all events. -/
def total (u : Ω → ℚ) : ℚ := ∏ a, (1 + u a)

/-- Computed sum of the weights of the events containing `a`. -/
def share (u : Ω → ℚ) (a : Ω) : ℚ := total u * u a / (1 + u a)

omit [Fintype Ω] [DecidableEq Ω] in
lemma subsetWeight_nonneg {u : Ω → ℚ} (hu : ∀ a, 0 ≤ u a) (S : Finset Ω) :
    0 ≤ subsetWeight u S := prod_nonneg fun a _ => hu a

omit [DecidableEq Ω] in
theorem total_eq (u : Ω → ℚ) : total u = ∑ S : Finset Ω, subsetWeight u S := by
  rw [total, prod_one_add, powerset_univ]
  rfl

omit [DecidableEq Ω] in
lemma total_pos {u : Ω → ℚ} (hu : ∀ a, 0 ≤ u a) : 0 < total u :=
  prod_pos fun a _ => by linarith [hu a]

lemma share_erase (u : Ω → ℚ) (a : Ω) (h : 1 + u a ≠ 0) :
    share u a = u a * ∏ b ∈ univ.erase a, (1 + u b) := by
  rw [share, total, ← mul_prod_erase univ _ (mem_univ a)]
  field_simp

omit [DecidableEq Ω] in
lemma share_nonneg {u : Ω → ℚ} (hu : ∀ a, 0 ≤ u a) (a : Ω) : 0 ≤ share u a :=
  div_nonneg (mul_nonneg (total_pos hu).le (hu a)) (by linarith [hu a])

/-- The product formula of the bit-cost paragraph is the sum over the events
containing the pattern. -/
theorem share_eq (u : Ω → ℚ) (a : Ω) (h : 1 + u a ≠ 0) :
    share u a = ∑ S : Finset Ω, if a ∈ S then subsetWeight u S else 0 := by
  have key : ∑ S ∈ (insert a (univ.erase a)).powerset, (if a ∈ S then subsetWeight u S else 0) =
      u a * ∑ T ∈ (univ.erase a).powerset, ∏ b ∈ T, u b := by
    rw [sum_powerset_insert (notMem_erase a _)]
    have out (T : Finset Ω) (hT : T ∈ (univ.erase a).powerset) : a ∉ T :=
      fun h => notMem_erase a univ (mem_powerset.mp hT h)
    have z : ∑ T ∈ (univ.erase a).powerset, (if a ∈ T then subsetWeight u T else 0) = 0 :=
      sum_eq_zero fun T hT => ite_eq_right (out T hT)
    rw [z, zero_add, mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [ite_eq_left (mem_insert_self a T), subsetWeight, prod_insert (out T hT)]
  rw [insert_erase (mem_univ a), powerset_univ] at key
  rw [share_erase u a h, prod_one_add, key]

/-- Dotting the computed shares with a table of numbers is the sum, over all
events, of weight times the total of the table on the event. -/
theorem share_dot (u ν : Ω → ℚ) (h : ∀ a, 1 + u a ≠ 0) :
    ∑ a, share u a * ν a = ∑ S : Finset Ω, subsetWeight u S * ∑ a ∈ S, ν a := by
  simp only [share_eq u _ (h _), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp only [ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

/-- Two tables agreeing within `τ` on every event have dot products with the
shares within `τ` times the sum of all weights. -/
theorem share_error {u ν p : Ω → ℚ} {τ : ℚ} (hu : ∀ a, 0 ≤ u a)
    (close : ∀ S : Finset Ω, |∑ a ∈ S, ν a - ∑ a ∈ S, p a| ≤ τ) :
    |∑ a, share u a * ν a - ∑ a, share u a * p a| ≤ τ * total u := by
  have h (a : Ω) : 1 + u a ≠ 0 := by linarith [hu a]
  rw [share_dot u ν h, share_dot u p h, ← sum_sub_distrib, total_eq, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (subsetWeight_nonneg hu S), mul_comm]
  exact mul_le_mul_of_nonneg_right (close S) (subsetWeight_nonneg hu S)

/-- Multiply the weight of the observed pattern by `1 + η`. -/
def reweigh (η : ℚ) (u : Ω → ℚ) (y a : Ω) : ℚ := u a * (1 + η * if y = a then 1 else 0)

theorem total_reweigh (η : ℚ) (u : Ω → ℚ) (y : Ω) (h : 1 + u y ≠ 0) :
    total (reweigh η u y) = total u + η * share u y := by
  rw [share_erase u y h, total, total, ← mul_prod_erase univ _ (mem_univ y),
    ← mul_prod_erase univ (fun a => 1 + u a) (mem_univ y)]
  have rest : ∏ a ∈ univ.erase y, (1 + reweigh η u y a) = ∏ a ∈ univ.erase y, (1 + u a) :=
    prod_congr rfl fun a ha => by
      have ne : ¬ y = a := fun e => (mem_erase.mp ha).1 e.symm
      simp [reweigh, ne]
  rw [rest]
  simp only [reweigh, ite_true]
  ring

/-- Divide by the estimated expected update. -/
def discount (η : ℚ) (μ w : Ω → ℚ) (a : Ω) : ℚ := w a / (1 + η * μ a)

omit [Fintype Ω] in
lemma one_add_sum_le_prod (S : Finset Ω) (g : Ω → ℚ) (hg : ∀ a, 0 ≤ g a) :
    1 + ∑ a ∈ S, g a ≤ ∏ a ∈ S, (1 + g a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert c S hc ih =>
    rw [sum_insert hc, prod_insert hc]
    have s : 0 ≤ ∑ a ∈ S, g a := sum_nonneg fun a _ => hg a
    nlinarith [hg c, mul_nonneg (hg c) s]

omit [Fintype Ω] [DecidableEq Ω] in
lemma discount_nonneg {η : ℚ} {μ w : Ω → ℚ} (hη : 0 ≤ η) (hμ : ∀ a, 0 ≤ μ a)
    (hw : ∀ a, 0 ≤ w a) (a : Ω) : 0 ≤ discount η μ w a :=
  div_nonneg (hw a) (by linarith [mul_nonneg hη (hμ a)])

/-- The expected update with respect to the estimated law does not increase the
sum of all weights. -/
theorem total_discount {η : ℚ} {μ w : Ω → ℚ} (hη : 0 ≤ η) (hμ : ∀ a, 0 ≤ μ a)
    (hw : ∀ a, 0 ≤ w a) :
    total (discount η μ w) + η * ∑ a, share (discount η μ w) a * μ a ≤ total w := by
  have hu := discount_nonneg hη hμ hw
  have pos (a : Ω) : 0 < 1 + η * μ a := by linarith [mul_nonneg hη (hμ a)]
  rw [share_dot _ μ (fun a => by linarith [hu a]), total_eq, total_eq, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have e : subsetWeight w S =
      subsetWeight (discount η μ w) S * ∏ a ∈ S, (1 + η * μ a) := by
    rw [subsetWeight, subsetWeight, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [discount, div_mul_cancel₀ _ (pos a).ne']
  have one := one_add_sum_le_prod S (fun a => η * μ a) (fun a => mul_nonneg hη (hμ a))
  rw [← mul_sum] at one
  rw [e]
  calc
    _ = subsetWeight (discount η μ w) S * (1 + η * ∑ a ∈ S, μ a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left one (subsetWeight_nonneg hu S)

end One

section Many
variable {F : Type} [Fintype F] {Ω : F → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- One rational per family and answer pattern. -/
abbrev Weights (Ω : F → Type) := ∀ i, Ω i → ℚ

def potential (w : Weights Ω) : ℚ := ∑ i, total (w i)

def inter (η : ℚ) (μ w : Weights Ω) : Weights Ω := fun i => discount η (μ i) (w i)

/-- The payoff of the paper, `∑ i, ∑ S, U i S * 1{y i ∈ S}`, by the product formula. -/
def payoff (u : Weights Ω) (y : ∀ i, Ω i) : ℚ := ∑ i, share (u i) (y i)

/-- The mean of the payoff under a table of pattern laws. -/
def estimate (u ν : Weights Ω) : ℚ := ∑ i, ∑ a, share (u i) a * ν i a

def advance (η : ℚ) (μ w : Weights Ω) (y : ∀ i, Ω i) : Weights Ω :=
  fun i => reweigh η (inter η μ w i) (y i)

/-- The stored weights after the given answer patterns. -/
def weights (η : ℚ) (μ : Weights Ω) (ys : ℕ → ∀ i, Ω i) : ℕ → Weights Ω
  | 0 => fun _ _ => 1
  | t + 1 => advance η μ (weights η μ ys t) (ys t)

/-- The payoff is literally the sum over families and events of the
intermediate event weight times the indicator of the event. -/
theorem payoff_eq (u : Weights Ω) (hu : ∀ i a, 0 ≤ u i a) (y : ∀ i, Ω i) :
    payoff u y = ∑ i, ∑ S : Finset (Ω i), subsetWeight (u i) S * if y i ∈ S then 1 else 0 := by
  refine sum_congr rfl fun i _ => ?_
  rw [share_eq _ _ (by linarith [hu i (y i)])]
  exact sum_congr rfl fun S _ => by split <;> simp

/-- The estimated mean is the sum over families and events of the intermediate
event weight times the estimated probability of the event. -/
theorem estimate_eq (u ν : Weights Ω) (hu : ∀ i a, 0 ≤ u i a) :
    estimate u ν = ∑ i, ∑ S : Finset (Ω i), subsetWeight (u i) S * ∑ a ∈ S, ν i a :=
  sum_congr rfl fun i _ => share_dot _ _ fun a => by linarith [hu i a]

omit [(i : F) → DecidableEq (Ω i)] in
/-- The total intermediate weight `Z'` is the sum over all families and events. -/
theorem potential_eq (u : Weights Ω) :
    potential u = ∑ i, ∑ S : Finset (Ω i), subsetWeight (u i) S :=
  sum_congr rfl fun _ _ => total_eq _

variable {η β : ℚ} {μ : Weights Ω}

omit [(i : F) → Fintype (Ω i)] [(i : F) → DecidableEq (Ω i)] in
omit [Fintype F] in
lemma inter_nonneg (hη : 0 ≤ η) (hμ : ∀ i a, 0 ≤ μ i a) {w : Weights Ω}
    (hw : ∀ i a, 0 ≤ w i a) (i : F) (a : Ω i) : 0 ≤ inter η μ w i a :=
  discount_nonneg hη (hμ i) (hw i) a

omit [(i : F) → Fintype (Ω i)] in
omit [Fintype F] in
lemma advance_nonneg (hη : 0 ≤ η) (hμ : ∀ i a, 0 ≤ μ i a) {w : Weights Ω}
    (hw : ∀ i a, 0 ≤ w i a) (y : ∀ i, Ω i) (i : F) (a : Ω i) : 0 ≤ advance η μ w y i a := by
  refine mul_nonneg (inter_nonneg hη hμ hw i a) ?_
  split <;> linarith

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma weights_nonneg (hη : 0 ≤ η) (hμ : ∀ i a, 0 ≤ μ i a) (ys : ℕ → ∀ i, Ω i) (t : ℕ)
    (i : F) (a : Ω i) : 0 ≤ weights η μ ys t i a := by
  induction t generalizing i a with
  | zero => exact zero_le_one
  | succ t ih => exact advance_nonneg hη hμ ih _ _ a

omit [(i : F) → DecidableEq (Ω i)] in
lemma potential_nonneg {w : Weights Ω} (hw : ∀ i a, 0 ≤ w i a) : 0 ≤ potential w :=
  sum_nonneg fun i _ => (total_pos (hw i)).le

/-- One round: a word whose payoff is at most the estimated mean plus
`β` times the total multiplies the potential by at most `1 + η β`. -/
theorem potential_advance (hη : 0 ≤ η) (hβ : 0 ≤ β) (hμ : ∀ i a, 0 ≤ μ i a) {w : Weights Ω}
    (hw : ∀ i a, 0 ≤ w i a) (y : ∀ i, Ω i)
    (good : payoff (inter η μ w) y ≤
      estimate (inter η μ w) μ + β * potential (inter η μ w)) :
    potential (advance η μ w y) ≤ (1 + η * β) * potential w := by
  have hu := inter_nonneg hη hμ hw
  have new : potential (advance η μ w y) =
      potential (inter η μ w) + η * payoff (inter η μ w) y := by
    rw [potential, potential, payoff, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => total_reweigh η _ _ (by linarith [hu i (y i)])
  have old : potential (inter η μ w) + η * estimate (inter η μ w) μ ≤ potential w := by
    rw [potential, estimate, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => total_discount hη (hμ i) (hw i)
  have est : 0 ≤ estimate (inter η μ w) μ :=
    sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (share_nonneg (hu i) a) (hμ i a)
  have small : potential (inter η μ w) ≤ potential w := by
    linarith [mul_nonneg hη est]
  have p := potential_nonneg hu
  rw [new]
  nlinarith [mul_le_mul_of_nonneg_left good hη, mul_nonneg hη hβ,
    mul_le_mul_of_nonneg_left small (mul_nonneg hη hβ)]

/-- The condition on the word chosen in round `t`. -/
def GoodRound (η β : ℚ) (μ : Weights Ω) (ys : ℕ → ∀ i, Ω i) (t : ℕ) : Prop :=
  payoff (inter η μ (weights η μ ys t)) (ys t) ≤
    estimate (inter η μ (weights η μ ys t)) μ + β * potential (inter η μ (weights η μ ys t))

theorem potential_weights (hη : 0 ≤ η) (hβ : 0 ≤ β) (hμ : ∀ i a, 0 ≤ μ i a)
    (ys : ℕ → ∀ i, Ω i) (m : ℕ) (good : ∀ t < m, GoodRound η β μ ys t) :
    potential (weights η μ ys m) ≤ (∑ i, (2 : ℚ) ^ Fintype.card (Ω i)) * (1 + η * β) ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, potential, total, weights, prod_const, card_univ]
    norm_num
  | succ m ih =>
    have step := potential_advance hη hβ hμ (weights_nonneg hη hμ ys m) (ys m)
      (good m (Nat.lt_succ_self m))
    have pos : 0 ≤ 1 + η * β := by linarith [mul_nonneg hη hβ]
    calc
      _ ≤ (1 + η * β) * potential (weights η μ ys m) := step
      _ ≤ (1 + η * β) * ((∑ i, (2 : ℚ) ^ Fintype.card (Ω i)) * (1 + η * β) ^ m) :=
        mul_le_mul_of_nonneg_left (ih fun t ht => good t (Nat.lt_succ_of_lt ht)) pos
      _ = _ := by ring

/-- Number of the first `m` rounds whose pattern in family `i` lies in `S`. -/
def hits (ys : ℕ → ∀ i, Ω i) (i : F) (S : Finset (Ω i)) (m : ℕ) : ℕ :=
  ((range m).filter fun t => ys t i ∈ S).card

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma hits_succ (ys : ℕ → ∀ i, Ω i) (i : F) (S : Finset (Ω i)) (m : ℕ) :
    hits ys i S (m + 1) = hits ys i S m + if ys m i ∈ S then 1 else 0 := by
  unfold hits
  rw [range_add_one, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma hits_le (ys : ℕ → ∀ i, Ω i) (i : F) (S : Finset (Ω i)) (m : ℕ) : hits ys i S m ≤ m :=
  (card_filter_le _ _).trans_eq (card_range m)

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
/-- Each event's weight is multiplied by exactly `1 + η` on a hit, and divided
by the same product in every round. -/
theorem event_weight (hη : 0 ≤ η) (hμ : ∀ i a, 0 ≤ μ i a) (ys : ℕ → ∀ i, Ω i) (i : F)
    (S : Finset (Ω i)) (m : ℕ) :
    subsetWeight (weights η μ ys m i) S * (∏ a ∈ S, (1 + η * μ i a)) ^ m =
      (1 + η) ^ hits ys i S m := by
  have pos (a : Ω i) : 0 < 1 + η * μ i a := by linarith [mul_nonneg hη (hμ i a)]
  induction m with
  | zero => simp [subsetWeight, weights, hits]
  | succ m ih =>
    have step : subsetWeight (weights η μ ys (m + 1) i) S * ∏ a ∈ S, (1 + η * μ i a) =
        subsetWeight (weights η μ ys m i) S * if ys m i ∈ S then 1 + η else 1 := by
      have hit : (∏ a ∈ S, (1 + η * if ys m i = a then 1 else 0)) =
          if ys m i ∈ S then 1 + η else 1 := by
        rw [← prod_ite_eq S (ys m i) fun _ => 1 + η]
        exact prod_congr rfl fun a _ => by split <;> simp
      rw [← hit, subsetWeight, subsetWeight, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun a _ => ?_
      simp only [weights, advance, reweigh, inter, discount]
      field_simp [(pos a).ne']
    rw [pow_succ, ← mul_assoc, mul_right_comm, step, mul_right_comm, ih, hits_succ, pow_add]
    split <;> simp

/-- The potential argument of Theorem 5 for an arbitrary sequence of patterns.
If every round satisfies `GoodRound`, each event occurs with frequency at most
its estimated probability plus `β + η/2 + ln(∑ᵢ 2^|Ωᵢ|) / (m η)`. -/
theorem regret (hη : 0 < η) (hβ : 0 ≤ β) (hμ : ∀ i a, 0 ≤ μ i a) (ys : ℕ → ∀ i, Ω i)
    {m : ℕ} (hm : 0 < m) (good : ∀ t < m, GoodRound η β μ ys t) (i : F) (S : Finset (Ω i)) :
    (hits ys i S m : ℝ) / m - ((∑ a ∈ S, μ i a : ℚ) : ℝ) ≤
      β + η / 2 + Real.log (∑ j, (2 : ℝ) ^ Fintype.card (Ω j)) / (m * η) := by
  set h := hits ys i S m
  set P : ℝ := ∑ j, (2 : ℝ) ^ Fintype.card (Ω j)
  set M : ℝ := ((∑ a ∈ S, μ i a : ℚ) : ℝ)
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  have hβr : (0 : ℝ) ≤ β := by exact_mod_cast hβ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := weights_nonneg hη.le hμ ys m
  have dpos : (0 : ℚ) < ∏ a ∈ S, (1 + η * μ i a) :=
    prod_pos fun a _ => by linarith [mul_nonneg hη.le (hμ i a)]
  -- the weight of the event is one term of the potential
  have term : subsetWeight (weights η μ ys m i) S ≤ potential (weights η μ ys m) := by
    refine le_trans ?_ (single_le_sum (f := fun j => total (weights η μ ys m j))
      (fun j _ => (total_pos (hw j)).le) (mem_univ i))
    rw [total_eq]
    exact single_le_sum (f := fun T => subsetWeight (weights η μ ys m i) T)
      (fun T _ => subsetWeight_nonneg (hw i) T) (mem_univ S)
  have upper := term.trans (potential_weights hη.le hβ hμ ys m good)
  have rat : (1 + η) ^ h ≤ (∑ j, (2 : ℚ) ^ Fintype.card (Ω j)) * (1 + η * β) ^ m *
      (∏ a ∈ S, (1 + η * μ i a)) ^ m := by
    rw [← event_weight hη.le hμ ys i S m]
    exact mul_le_mul_of_nonneg_right upper (pow_nonneg dpos.le m)
  have real : (1 + (η : ℝ)) ^ h ≤ P * (1 + η * β) ^ m *
      (∏ a ∈ S, (1 + (η : ℝ) * μ i a)) ^ m := by
    have c := (Rat.cast_le (K := ℝ)).mpr rat
    push_cast at c
    exact c
  have Ppos : 0 < P := sum_pos' (fun j _ => by positivity)
    (by
      obtain ⟨j⟩ : Nonempty F := ⟨i⟩
      exact ⟨j, mem_univ j, by positivity⟩)
  have bpos : (0 : ℝ) < 1 + η * β := by positivity
  have Dpos : (0 : ℝ) < ∏ a ∈ S, (1 + (η : ℝ) * μ i a) := by
    have c := (Rat.cast_lt (K := ℝ)).mpr dpos
    push_cast at c
    exact c
  have logs := Real.log_le_log (by positivity) real
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul Ppos.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at logs
  have lb : Real.log (1 + (η : ℝ) * β) ≤ η * β := by
    have := Real.log_le_sub_one_of_pos bpos
    linarith
  have lD : Real.log (∏ a ∈ S, (1 + (η : ℝ) * μ i a)) ≤ η * M := by
    have e := Real.prod_one_add_le_exp_sum S (f := fun a => (η : ℝ) * μ i a)
      (fun a => mul_nonneg hηr.le (by exact_mod_cast hμ i a))
    have := (Real.log_le_log Dpos e).trans_eq (Real.log_exp _)
    refine this.trans_eq ?_
    rw [← mul_sum]
    simp [M]
  have lη : (η : ℝ) - η ^ 2 / 2 ≤ Real.log (1 + η) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hηr.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hηr 3]
  have hle : (h : ℝ) ≤ m := by exact_mod_cast hits_le ys i S m
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have key : (h : ℝ) * η ≤ Real.log P + m * η * (β + M + η / 2) := by
    have a1 := mul_le_mul_of_nonneg_left lη h0
    have a2 := mul_le_mul_of_nonneg_left lb hmr.le
    have a3 := mul_le_mul_of_nonneg_left lD hmr.le
    have a4 : (h : ℝ) * (η ^ 2 / 2) ≤ m * (η ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    nlinarith
  have fin : (h : ℝ) / m ≤ β + η / 2 + Real.log P / (m * η) + M := by
    rw [div_le_iff₀ hmr]
    calc
      (h : ℝ) = h * η / η := by field_simp
      _ ≤ (Real.log P + m * η * (β + M + η / 2)) / η := by gcongr
      _ = _ := by field_simp; ring
  linarith

end Many
end ThresholdCounting.Families

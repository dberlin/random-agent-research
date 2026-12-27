module

public import FamiliesSearch

@[expose] public section

/-! Theorem 5, the list. The algorithm is `list`. It is stated relative to an
arbitrary estimator of conditional answer laws; `list_spec` assumes only that
the estimator is nonnegative and within `ε / (16 (v + 1))` of the true
conditional law on every event of every family, at every supported prefix.
Events are never enumerated: the scores use `share` and `total`. -/


namespace ThresholdCounting.Families
open Finset ProductPanel

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    {F : Type} [Fintype F] {Ω : F → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- For a prefix (pinned set and word) and a family, a table on answer patterns. -/
abbrev Estimator (I : Type) (A : I → Type) {F : Type} (Ω : F → Type) :=
  Finset I → Word A → Weights Ω

/-- `τ = ε / (16 (v + 1))`. -/
def tolerance (I : Type) [Fintype I] (ε : ℚ) : ℚ := ε / (16 * ((Fintype.card I : ℚ) + 1))

/-- `η = ε / 2`. -/
def rate (ε : ℚ) : ℚ := ε / 2

/-- `m = ⌈8 (K + ⌈log₂ H⌉) / ε²⌉`. -/
def listLength (K H : ℕ) (ε : ℚ) : ℕ := ⌈8 * ((K : ℚ) + Nat.clog 2 H) / ε ^ 2⌉₊

section Algorithm
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (out : ∀ i, Word A → Ω i) (est : Estimator I A Ω) (η : ℚ)

/-- The estimated unconditional laws `μ`. -/
def rootLaw : Weights Ω := est ∅ fun i => (letters i).head

/-- Estimated conditional mean of the payoff at a prefix. -/
def score (u : Weights Ω) (s : Finset I) (x : Word A) : ℚ := estimate u (est s x)

/-- The word of one round, from the stored weights. -/
def chooseWord (W : Weights Ω) : Word A :=
  search w letters (score est (inter η (rootLaw letters est) W)) io.items

/-- The stored weights `w i a` after `t` rounds. -/
def state : ℕ → Weights Ω
  | 0 => fun _ _ => 1
  | t + 1 => advance η (rootLaw letters est) (state t)
      fun i => out i (chooseWord w letters io est η (state t))

/-- The word output in round `t`. -/
def word (t : ℕ) : Word A := chooseWord w letters io est η (state w letters io out est η t)

/-- The list of Theorem 5. -/
def list (m : ℕ) : Fin m → Word A := fun j => word w letters io out est η j

omit [(i : I) → DecidableEq (A i)] in
lemma state_eq (t : ℕ) :
    state w letters io out est η t =
      weights η (rootLaw letters est) (fun t i => out i (word w letters io out est η t)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, weights, ← ih]
    rfl

end Algorithm

variable [Fintype I] [∀ i, Fintype (A i)]

/-- Probability of one answer pattern. -/
def atom {Ω : Type} [DecidableEq Ω] (w : ∀ i, A i → ℚ) (out : Word A → Ω) (a : Ω) : ℚ :=
  ∑ y, if out y = a then wordMass w y else 0

omit [(i : I) → DecidableEq (A i)] in
lemma atom_sum {Ω : Type} [DecidableEq Ω] (w : ∀ i, A i → ℚ) (out : Word A → Ω)
    (S : Finset Ω) : ∑ a ∈ S, atom w out a = eventMass w fun y => decide (out y ∈ S) := by
  unfold atom eventMass
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq]
  simp

omit [(i : I) → DecidableEq (A i)] in
lemma mean_payoff (w : ∀ i, A i → ℚ) (out : ∀ i, Word A → Ω i) (u : Weights Ω) :
    mean w (fun y => payoff u fun i => out i y) = estimate u fun i => atom w (out i) := by
  unfold mean payoff estimate atom
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp [mul_comm]

/-- What is assumed of the estimator: at every supported prefix it returns
nonnegative tables whose total on every event of every family is within `τ`
of the true conditional probability of that event. -/
def Valid (w : ∀ i, A i → ℚ) (out : ∀ i, Word A → Ω i) (est : Estimator I A Ω) (τ : ℚ) :
    Prop :=
  ∀ s x, Supported w s x → (∀ i a, 0 ≤ est s x i a) ∧
    ∀ i (S : Finset (Ω i)),
      |∑ a ∈ S, est s x i a - eventMass (pin w s x) (fun y => decide (out i y ∈ S))| ≤ τ

variable {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {out : ∀ i, Word A → Ω i}
    {est : Estimator I A Ω} {τ : ℚ}

lemma score_error (valid : Valid w out est τ) {u : Weights Ω} (hu : ∀ i a, 0 ≤ u i a)
    (s : Finset I) (x : Word A) (hs : Supported w s x) :
    |score est u s x - mean (pin w s x) (fun y => payoff u fun i => out i y)| ≤
      τ * potential u := by
  rw [mean_payoff, score, estimate, estimate, ← sum_sub_distrib, potential, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine share_error (hu i) fun S => ?_
  rw [atom_sum]
  exact (valid s x hs).2 i S

/-- One round of the algorithm: the chosen word is supported and its payoff
is at most the estimated mean plus `(2 v + 1) τ Z'`. -/
theorem round (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1)
    (valid : Valid w out est τ) (io : Order I) {u : Weights Ω} (hu : ∀ i a, 0 ≤ u i a) :
    let x := search w letters (score est u) io.items
    0 < wordMass w x ∧ payoff u (fun i => out i x) ≤
      estimate u (rootLaw letters est) + (2 * Fintype.card I + 1) * τ * potential u := by
  intro x
  obtain ⟨supp, bound⟩ := search_word (letters := letters) hw total (score_error valid hu) io
  refine ⟨supp, ?_⟩
  have root := score_error valid hu ∅ (fun i => (letters i).head) (by simp [Supported])
  rw [pin_empty] at root
  change |estimate u (rootLaw letters est) - _| ≤ _ at root
  change payoff u (fun i => out i x) ≤ _ at bound
  linarith only [bound, (abs_le.mp root).1]

omit [(i : I) → DecidableEq (A i)] [Fintype I] [(i : I) → Fintype (A i)] in
lemma frequency_eq (io : Order I) (η : ℚ) (m : ℕ) (i : F) (S : Finset (Ω i)) :
    eventFrequency (list w letters io out est η m) (fun y => decide (out i y ∈ S)) =
      (hits (fun t i => out i (word w letters io out est η t)) i S m : ℚ) / m := by
  unfold eventFrequency list hits
  rw [Fin.sum_univ_eq_sum_range
    (fun t => if decide (out i (word w letters io out est η t) ∈ S) = true then (m : ℚ)⁻¹ else 0) m,
    card_filter]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun t _ => by split <;> simp_all

omit [(i : I) → DecidableEq (A i)] in
lemma total_mass {w : ∀ i, A i → ℚ} (total : ∀ i, ∑ a, w i a = 1) : ∑ x, wordMass w x = 1 := by
  unfold wordMass
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => total i

lemma listLength_pos {K H : ℕ} {ε : ℚ} (he : 0 < ε) (hK : 0 < K) : 0 < listLength K H ε :=
  Nat.ceil_pos.mpr (by positivity)

omit [(i : F) → DecidableEq (Ω i)] in
/-- The numerical step: the logarithmic term is at most `ε / 4`. -/
lemma log_term {K : ℕ} {ε : ℚ} (he : 0 < ε) (hK : ∀ i, Fintype.card (Ω i) ≤ K) (i : F)
    (hm : 0 < listLength K (Fintype.card F) ε) :
    Real.log (∑ j, (2 : ℝ) ^ Fintype.card (Ω j)) /
      ((listLength K (Fintype.card F) ε : ℝ) * (rate ε : ℝ)) ≤ (ε : ℝ) / 4 := by
  set c := Nat.clog 2 (Fintype.card F)
  set m := listLength K (Fintype.card F) ε
  have her : (0 : ℝ) < ε := by exact_mod_cast he
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have Ppos : (0 : ℝ) < ∑ j, (2 : ℝ) ^ Fintype.card (Ω j) :=
    sum_pos' (fun j _ => by positivity) ⟨i, mem_univ i, by positivity⟩
  have hP : (∑ j, (2 : ℝ) ^ Fintype.card (Ω j)) ≤ (2 : ℝ) ^ (c + K) := by
    calc
      _ ≤ ∑ _j : F, (2 : ℝ) ^ K :=
        sum_le_sum fun j _ => pow_le_pow_right₀ (by norm_num) (hK j)
      _ = (Fintype.card F : ℝ) * 2 ^ K := by simp
      _ ≤ (2 : ℝ) ^ c * 2 ^ K := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.le_pow_clog (by norm_num) (Fintype.card F)
      _ = _ := (pow_add _ _ _).symm
  have two : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have logP : Real.log (∑ j, (2 : ℝ) ^ Fintype.card (Ω j)) ≤ (c : ℝ) + K := by
    refine (Real.log_le_log Ppos hP).trans ?_
    rw [Real.log_pow]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (c : ℝ) + K by positivity]
  have big : 8 * ((K : ℝ) + c) ≤ m * (ε : ℝ) ^ 2 := by
    have h := Nat.le_ceil (8 * ((K : ℚ) + c) / ε ^ 2)
    rw [div_le_iff₀ (by positivity)] at h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  rw [div_le_iff₀ (by unfold rate; push_cast; positivity)]
  unfold rate
  push_cast
  nlinarith

/-- **Theorem 5**, relative to any valid estimator. The list `list` of length
`⌈8 (K + ⌈log₂ H⌉) / ε²⌉` consists of supported words, and for every family
separately the empirical law of the answers is within `ε` of the true law on
every event. -/
theorem list_spec (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1) (io : Order I)
    {ε : ℚ} (he : 0 < ε) {K : ℕ} (hK : ∀ i, Fintype.card (Ω i) ≤ K)
    (valid : Valid w out est (tolerance I ε)) :
    let xs := list w letters io out est (rate ε) (listLength K (Fintype.card F) ε)
    (∀ j, 0 < wordMass w (xs j)) ∧
      ∀ (i : F) (event : Ω i → Bool),
        |eventFrequency xs (event ∘ out i) - eventMass w (event ∘ out i)| ≤ ε := by
  set τ := tolerance I ε
  set η := rate ε
  set m := listLength K (Fintype.card F) ε
  intro xs
  have hxs : xs = list w letters io out est η m := rfl
  set μ : Weights Ω := rootLaw letters est
  set ys : ℕ → ∀ i, Ω i := fun t i => out i (word w letters io out est η t)
  have hτ : 0 < τ := by unfold τ tolerance; positivity
  have hη : 0 < η := by unfold η rate; positivity
  have hμ : ∀ i a, 0 ≤ μ i a := (valid ∅ _ (by simp [Supported])).1
  have hu (t : ℕ) := inter_nonneg hη.le hμ (weights_nonneg hη.le hμ ys t)
  have rounds (t : ℕ) := round (letters := letters) hw total valid io (hu t)
  have words (t : ℕ) : word w letters io out est η t =
      search w letters (score est (inter η μ (weights η μ ys t))) io.items := by
    rw [word, chooseWord, state_eq]
  refine ⟨fun j => ?_, ?_⟩
  · change 0 < wordMass w (word w letters io out est η j)
    rw [words]
    exact (rounds j).1
  have good (t : ℕ) : GoodRound η ((2 * Fintype.card I + 1) * τ) μ ys t := by
    have h := (rounds t).2
    rw [← words] at h
    exact h
  have upper (i : F) (S : Finset (Ω i)) :
      eventFrequency xs (fun y => decide (out i y ∈ S)) -
        eventMass w (fun y => decide (out i y ∈ S)) ≤ ε := by
    have hm : 0 < m := listLength_pos he
      (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨out i fun j => (letters j).head⟩) (hK i))
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have reg := regret hη (by positivity) hμ ys hm (fun t _ => good t) i S
    have lg := log_term he hK i hm
    have root := (abs_le.mp ((valid ∅ (fun j => (letters j).head) (by simp [Supported])).2 i S)).2
    rw [pin_empty] at root
    change (∑ a ∈ S, μ i a) - _ ≤ τ at root
    have rootr := (Rat.cast_le (K := ℝ)).mpr root
    rw [hxs, frequency_eq]
    refine (Rat.cast_le (K := ℝ)).mp ?_
    have τe : ((2 * (Fintype.card I : ℝ) + 1) * (τ : ℝ)) + τ = ε / 8 := by
      unfold τ tolerance
      push_cast
      field_simp
      ring
    have ηe : (η : ℝ) = ε / 2 := by unfold η rate; push_cast; rfl
    have her : (0 : ℝ) < ε := by exact_mod_cast he
    push_cast at reg rootr lg ⊢
    change _ / ((m : ℝ) * (η : ℝ)) ≤ _ at lg
    linarith
  intro i event
  have asSet (e : Ω i → Bool) : e ∘ out i = fun y => decide (out i y ∈ univ.filter fun o => e o = true) := by
    funext y
    simp
  let neg := fun o => !event o
  have hm : 0 < m := listLength_pos he
    (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨out i fun j => (letters j).head⟩) (hK i))
  have emp : eventFrequency xs (event ∘ out i) + eventFrequency xs (neg ∘ out i) = 1 := by
    rw [eventFrequency, eventFrequency, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => (m : ℚ)⁻¹) fun j _ => ?_).trans ?_
    · by_cases h : event (out i (xs j)) = true <;> simp [neg, h]
    · simp [mul_inv_cancel₀ (by positivity : (m : ℚ) ≠ 0)]
  have mass : eventMass w (event ∘ out i) + eventMass w (neg ∘ out i) = 1 := by
    rw [eventMass, eventMass, ← sum_add_distrib]
    refine (sum_congr rfl (g := wordMass w) fun x _ => ?_).trans (total_mass total)
    by_cases h : event (out i x) = true <;> simp [neg, h]
  have u1 := upper i (univ.filter fun o => event o = true)
  have u2 := upper i (univ.filter fun o => neg o = true)
  rw [← asSet] at u1 u2
  exact abs_le.mpr ⟨by linarith only [emp, mass, u2], by linarith only [u1]⟩

end ThresholdCounting.Families

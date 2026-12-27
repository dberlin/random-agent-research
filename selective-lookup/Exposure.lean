module

public import Restrict

/-!
# Adaptive exposure of address bits

Probability here is counting on finite types. For an event `E` on `α` the
probability is `((univ.filter E).card : ℝ) / Fintype.card α`, and expectations
are `𝔼 x, f x` (`Finset.expect` over `univ`). On `Addr b B` this is the law of
independent fair address bits.

* Part A: runs of an arbitrary strategy. `Strategy.agrees_run`,
  `Strategy.run_eq_of_agrees` (the transcript depends only on the revealed
  bits), `Strategy.step_leaf` / `Strategy.leaf_stop` (the leaf is stable), and
  adaptive averaging `Strategy.expect_run_le` / `Strategy.expect_leaf_le`.
* Part B: the greedy strategy `priceStrategy` exposing a bit whose surviving
  load is at least one. `load_leaf_lt` and the step tail `steps_tail`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B : ℕ}

/-! ## Generalities -/

/-- Markov's inequality, by counting. -/
theorem card_filter_le_sum {α : Type*} [Fintype α] (E : α → Prop) [DecidablePred E] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hE : ∀ x, E x → 1 ≤ f x) :
    ((univ.filter E).card : ℝ) ≤ ∑ x, f x :=
  calc ((univ.filter E).card : ℝ) = ∑ x ∈ univ.filter E, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ univ.filter E, f x :=
      Finset.sum_le_sum fun x hx => hE x (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => hf x

/-! ## Partial assignments -/

theorem PA.set_apply (π : PA b B) (i : Fin B) (j : Fin b) (v : Bool) (i' : Fin B) (j' : Fin b) :
    (π.set i j v) i' j' = if i' = i ∧ j' = j then some v else π i' j' := by
  unfold PA.set
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

theorem PA.set_self (π : PA b B) (i : Fin B) (j : Fin b) (v : Bool) :
    (π.set i j v) i j = some v := by simp [PA.set_apply]

theorem PA.set_row_of_ne (π : PA b B) {i i' : Fin B} (j : Fin b) (v : Bool) (h : i' ≠ i) :
    (π.set i j v) i' = π i' := by
  funext j'; simp [PA.set_apply, h]

theorem PA.agrees_empty (X : Addr b B) : (PA.empty : PA b B).Agrees X := by
  intro i j v h; simp [PA.empty] at h

theorem PA.agrees_set {π : PA b B} {X : Addr b B} (h : π.Agrees X) (i : Fin B) (j : Fin b) :
    (π.set i j (X i j)).Agrees X := by
  intro i' j' v hv
  rw [PA.set_apply] at hv
  split_ifs at hv with hc
  · obtain ⟨rfl, rfl⟩ := hc
    exact Option.some.inj hv
  · exact h i' j' v hv

theorem PA.agrees_of_set {π : PA b B} {X : Addr b B} {i : Fin B} {j : Fin b} {v : Bool}
    (hn : π i j = none) (h : (π.set i j v).Agrees X) : π.Agrees X ∧ X i j = v := by
  refine ⟨fun i' j' w hw => h i' j' w ?_, h i j v (PA.set_self π i j v)⟩
  rw [PA.set_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    rw [hn] at hw; cases hw
  · exact hw

theorem PA.rowCount_le (π : PA b B) (i : Fin B) : π.rowCount i ≤ b := by
  unfold PA.rowCount
  calc _ ≤ (univ : Finset (Fin b)).card := Finset.card_filter_le _ _
    _ = b := by simp

theorem PA.count_le (π : PA b B) : π.count ≤ B * b := by
  unfold PA.count
  calc ∑ i, π.rowCount i ≤ ∑ _i : Fin B, b := Finset.sum_le_sum fun i _ => π.rowCount_le i
    _ = B * b := by simp

theorem PA.rowCount_empty (i : Fin B) : (PA.empty : PA b B).rowCount i = 0 := by
  simp [PA.rowCount, PA.empty]

theorem PA.count_empty : (PA.empty : PA b B).count = 0 := by
  simp [PA.count, PA.rowCount_empty]

theorem PA.rowCount_set_self {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none) (v : Bool) :
    (π.set i j v).rowCount i = π.rowCount i + 1 := by
  unfold PA.rowCount
  have : (univ.filter fun j' => ((π.set i j v) i j').isSome) =
      insert j (univ.filter fun j' => (π i j').isSome) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, PA.set_apply]
    by_cases hj : j' = j
    · simp [hj]
    · simp [hj]
  rw [this, Finset.card_insert_of_notMem]
  simp [hn]

theorem PA.rowCount_set_of_ne (π : PA b B) {i i' : Fin B} (j : Fin b) (v : Bool) (h : i' ≠ i) :
    (π.set i j v).rowCount i' = π.rowCount i' := by
  unfold PA.rowCount; rw [PA.set_row_of_ne π j v h]

theorem PA.count_set {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none) (v : Bool) :
    (π.set i j v).count = π.count + 1 := by
  unfold PA.count
  have : ∀ i', (π.set i j v).rowCount i' = π.rowCount i' + if i' = i then 1 else 0 := by
    intro i'
    by_cases h : i' = i
    · subst h; simp [PA.rowCount_set_self hn]
    · simp [PA.rowCount_set_of_ne π j v h, h]
  simp [this, Finset.sum_add_distrib]

/-! ## Part A: runs of a strategy -/

namespace Strategy

variable (S : Strategy b B)

@[simp] theorem run_zero (X : Addr b B) : S.run X 0 = PA.empty := rfl

theorem run_succ (X : Addr b B) (n : ℕ) : S.run X (n + 1) = S.step X (S.run X n) := rfl

theorem step_of_none (X : Addr b B) {π : PA b B} (h : S π = none) : S.step X π = π := by
  simp [Strategy.step, h]

theorem step_of_exposed (X : Addr b B) {π : PA b B} {i : Fin B} {j : Fin b}
    (h : S π = some (i, j)) (hn : π i j ≠ none) : S.step X π = π := by
  simp [Strategy.step, h, hn]

theorem step_of_fresh (X : Addr b B) {π : PA b B} {i : Fin B} {j : Fin b}
    (h : S π = some (i, j)) (hn : π i j = none) : S.step X π = π.set i j (X i j) := by
  simp [Strategy.step, h, hn]

/-- A step either changes nothing or exposes a fresh bit with its actual value. -/
theorem step_cases (X : Addr b B) (π : PA b B) :
    S.step X π = π ∨
      ∃ i j, S π = some (i, j) ∧ π i j = none ∧ S.step X π = π.set i j (X i j) := by
  cases h : S π with
  | none => exact Or.inl (S.step_of_none X h)
  | some p =>
    obtain ⟨i, j⟩ := p
    by_cases hn : π i j = none
    · exact Or.inr ⟨i, j, rfl, hn, S.step_of_fresh X h hn⟩
    · exact Or.inl (S.step_of_exposed X h hn)

theorem agrees_step (X : Addr b B) {π : PA b B} (h : π.Agrees X) : (S.step X π).Agrees X := by
  rcases S.step_cases X π with h1 | ⟨i, j, -, -, h1⟩
  · rw [h1]; exact h
  · rw [h1]; exact PA.agrees_set h i j

/-- **A1.** The transcript agrees with the actual assignment. -/
theorem agrees_run (X : Addr b B) (n : ℕ) : (S.run X n).Agrees X := by
  induction n with
  | zero => exact PA.agrees_empty X
  | succ n ih => rw [run_succ]; exact S.agrees_step X ih

theorem agrees_of_agrees_step (X : Addr b B) {π : PA b B} {X' : Addr b B}
    (h : (S.step X π).Agrees X') : π.Agrees X' ∧ S.step X' π = S.step X π := by
  cases hS : S π with
  | none =>
    rw [S.step_of_none X hS] at h
    rw [S.step_of_none X hS, S.step_of_none X' hS]
    exact ⟨h, rfl⟩
  | some p =>
    obtain ⟨i, j⟩ := p
    by_cases hn : π i j = none
    · rw [S.step_of_fresh X hS hn] at h
      obtain ⟨h1, h2⟩ := PA.agrees_of_set hn h
      rw [S.step_of_fresh X hS hn, S.step_of_fresh X' hS hn, h2]
      exact ⟨h1, rfl⟩
    · rw [S.step_of_exposed X hS hn] at h
      rw [S.step_of_exposed X hS hn, S.step_of_exposed X' hS hn]
      exact ⟨h, rfl⟩

/-- **A2.** The transcript depends only on the revealed bits: every assignment
agreeing with the transcript of `X` has the same transcript. -/
theorem run_eq_of_agrees {X X' : Addr b B} (n : ℕ) (h : (S.run X n).Agrees X') :
    S.run X' n = S.run X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ] at h
    obtain ⟨h1, h2⟩ := S.agrees_of_agrees_step X h
    rw [run_succ, run_succ, ih h1, h2]

theorem count_step_le (X : Addr b B) (π : PA b B) : (S.step X π).count ≤ π.count + 1 := by
  rcases S.step_cases X π with h1 | ⟨i, j, -, hn, h1⟩
  · rw [h1]; exact Nat.le_succ _
  · rw [h1, PA.count_set hn]

theorem count_le_count_step (X : Addr b B) (π : PA b B) : π.count ≤ (S.step X π).count := by
  rcases S.step_cases X π with h1 | ⟨i, j, -, hn, h1⟩
  · rw [h1]
  · rw [h1, PA.count_set hn]; exact Nat.le_succ _

/-- **A3.** At most `n` bits are exposed after `n` steps. -/
theorem count_run_le (X : Addr b B) (n : ℕ) : (S.run X n).count ≤ n := by
  induction n with
  | zero => simp [PA.count_empty]
  | succ n ih => rw [run_succ]; exact (S.count_step_le X _).trans (Nat.succ_le_succ ih)

/-- **A3.** The number of exposed bits is nondecreasing along the run. -/
theorem count_run_mono (X : Addr b B) : Monotone fun n => (S.run X n).count :=
  monotone_nat_of_le_succ fun n => S.count_le_count_step X (S.run X n)

theorem run_eq_of_step_eq (X : Addr b B) {n : ℕ} (h : S.step X (S.run X n) = S.run X n)
    (m : ℕ) (hm : n ≤ m) : S.run X m = S.run X n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [run_succ, ih, h]

theorem count_run_of_ne (X : Addr b B) (n : ℕ)
    (h : ∀ k < n, S.step X (S.run X k) ≠ S.run X k) : (S.run X n).count = n := by
  induction n with
  | zero => simp [PA.count_empty]
  | succ n ih =>
    have ih' := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    rcases S.step_cases X (S.run X n) with h1 | ⟨i, j, -, hn, h1⟩
    · exact absurd h1 (h n (Nat.lt_succ_self n))
    · rw [run_succ, h1, PA.count_set hn, ih']

/-- **A3.** The leaf is stable. -/
theorem step_leaf (X : Addr b B) : S.step X (S.leaf X) = S.leaf X := by
  by_contra hne
  have hall : ∀ k < B * b + 1, S.step X (S.run X k) ≠ S.run X k := by
    intro k hk heq
    apply hne
    unfold Strategy.leaf
    rw [S.run_eq_of_step_eq X heq (B * b) (Nat.lt_succ_iff.1 hk), heq]
  have h1 := S.count_run_of_ne X (B * b + 1) hall
  have h2 := (S.run X (B * b + 1)).count_le
  rw [h1] at h2
  exact Nat.not_succ_le_self _ h2

/-- **A3.** At the leaf the strategy stops or points at an exposed bit. -/
theorem leaf_stop (X : Addr b B) :
    S (S.leaf X) = none ∨ ∃ i j, S (S.leaf X) = some (i, j) ∧ S.leaf X i j ≠ none := by
  have hst := S.step_leaf X
  cases hS : S (S.leaf X) with
  | none => exact Or.inl rfl
  | some p =>
    obtain ⟨i, j⟩ := p
    refine Or.inr ⟨i, j, rfl, fun hn => ?_⟩
    rw [S.step_of_fresh X hS hn] at hst
    have h := congrFun (congrFun hst i) j
    rw [PA.set_self, hn] at h
    cases h

end Strategy

/-- Flip one address bit. -/
def flipBit (X : Addr b B) (i : Fin B) (j : Fin b) : Addr b B :=
  Function.update X i (Function.update (X i) j (!X i j))

theorem flipBit_apply (X : Addr b B) (i : Fin B) (j : Fin b) (i' : Fin B) (j' : Fin b) :
    flipBit X i j i' j' = if i' = i ∧ j' = j then !X i j else X i' j' := by
  unfold flipBit
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

theorem flipBit_flipBit (X : Addr b B) (i : Fin B) (j : Fin b) :
    flipBit (flipBit X i j) i j = X := by
  funext i' j'
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc; simp [flipBit_apply]
  · simp [flipBit_apply, hc]

theorem agrees_flipBit {π : PA b B} {X : Addr b B} {i : Fin B} {j : Fin b} (h : π.Agrees X)
    (hn : π i j = none) : π.Agrees (flipBit X i j) := by
  intro i' j' v hv
  rw [flipBit_apply]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    rw [hn] at hv; cases hv
  · exact h i' j' v hv

namespace Strategy

variable (S : Strategy b B)

/-- Flip the bit that the strategy exposes at step `n` on `X`, if any. -/
def flipAt (n : ℕ) (X : Addr b B) : Addr b B :=
  match S (S.run X n) with
  | some (i, j) => if S.run X n i j = none then flipBit X i j else X
  | none => X

theorem flipAt_of_none {n : ℕ} {X : Addr b B} (h : S (S.run X n) = none) : S.flipAt n X = X := by
  simp [Strategy.flipAt, h]

theorem flipAt_of_exposed {n : ℕ} {X : Addr b B} {i : Fin B} {j : Fin b}
    (h : S (S.run X n) = some (i, j)) (hn : S.run X n i j ≠ none) : S.flipAt n X = X := by
  simp [Strategy.flipAt, h, hn]

theorem flipAt_of_fresh {n : ℕ} {X : Addr b B} {i : Fin B} {j : Fin b}
    (h : S (S.run X n) = some (i, j)) (hn : S.run X n i j = none) :
    S.flipAt n X = flipBit X i j := by
  simp [Strategy.flipAt, h, hn]

theorem run_flipAt (n : ℕ) (X : Addr b B) : S.run (S.flipAt n X) n = S.run X n := by
  apply S.run_eq_of_agrees n
  cases hS : S (S.run X n) with
  | none => rw [S.flipAt_of_none hS]; exact S.agrees_run X n
  | some p =>
    obtain ⟨i, j⟩ := p
    by_cases hn : S.run X n i j = none
    · rw [S.flipAt_of_fresh hS hn]; exact agrees_flipBit (S.agrees_run X n) hn
    · rw [S.flipAt_of_exposed hS hn]; exact S.agrees_run X n

theorem flipAt_involutive (n : ℕ) : Function.Involutive (S.flipAt n) := by
  intro X
  have hr := S.run_flipAt n X
  cases hS : S (S.run X n) with
  | none => rw [S.flipAt_of_none hS, S.flipAt_of_none hS]
  | some p =>
    obtain ⟨i, j⟩ := p
    by_cases hn : S.run X n i j = none
    · have hS' : S (S.run (S.flipAt n X) n) = some (i, j) := by rw [hr]; exact hS
      have hn' : S.run (S.flipAt n X) n i j = none := by rw [hr]; exact hn
      rw [S.flipAt_of_fresh hS' hn', S.flipAt_of_fresh hS hn, flipBit_flipBit]
    · rw [S.flipAt_of_exposed hS hn, S.flipAt_of_exposed hS hn]

theorem pair_le (Φ : PA b B → ℝ)
    (hΦ : ∀ π i j, S π = some (i, j) → π i j = none →
      (Φ (π.set i j false) + Φ (π.set i j true)) / 2 ≤ Φ π) (n : ℕ) (X : Addr b B) :
    Φ (S.run X (n + 1)) + Φ (S.run (S.flipAt n X) (n + 1)) ≤ 2 * Φ (S.run X n) := by
  have hr := S.run_flipAt n X
  rw [run_succ, run_succ, hr]
  cases hS : S (S.run X n) with
  | none => rw [S.step_of_none X hS, S.step_of_none (S.flipAt n X) hS]; linarith
  | some p =>
    obtain ⟨i, j⟩ := p
    by_cases hn : S.run X n i j = none
    · rw [S.step_of_fresh X hS hn, S.step_of_fresh (S.flipAt n X) hS hn,
        S.flipAt_of_fresh hS hn]
      have h := hΦ _ i j hS hn
      have hf : flipBit X i j i j = !X i j := by simp [flipBit_apply]
      rw [hf]
      cases X i j
      · simp only [Bool.not_false]; linarith
      · simp only [Bool.not_true]; linarith
    · rw [S.step_of_exposed X hS hn, S.step_of_exposed (S.flipAt n X) hS hn]; linarith

theorem sum_run_succ_le (Φ : PA b B → ℝ)
    (hΦ : ∀ π i j, S π = some (i, j) → π i j = none →
      (Φ (π.set i j false) + Φ (π.set i j true)) / 2 ≤ Φ π) (n : ℕ) :
    ∑ X, Φ (S.run X (n + 1)) ≤ ∑ X, Φ (S.run X n) := by
  have h1 : ∑ X, Φ (S.run (S.flipAt n X) (n + 1)) = ∑ X, Φ (S.run X (n + 1)) :=
    Equiv.sum_comp (Function.Involutive.toPerm (S.flipAt n) (S.flipAt_involutive n))
      fun X => Φ (S.run X (n + 1))
  have h2 : ∑ X, (Φ (S.run X (n + 1)) + Φ (S.run (S.flipAt n X) (n + 1))) ≤
      ∑ X, 2 * Φ (S.run X n) :=
    Finset.sum_le_sum fun X _ => S.pair_le Φ hΦ n X
  rw [Finset.sum_add_distrib, h1, ← Finset.mul_sum] at h2
  linarith

/-- **A4**, as a sum. -/
theorem sum_run_le (Φ : PA b B → ℝ)
    (hΦ : ∀ π i j, S π = some (i, j) → π i j = none →
      (Φ (π.set i j false) + Φ (π.set i j true)) / 2 ≤ Φ π) (n : ℕ) :
    ∑ X, Φ (S.run X n) ≤ Fintype.card (Addr b B) * Φ PA.empty := by
  induction n with
  | zero => simp
  | succ n ih => exact (S.sum_run_succ_le Φ hΦ n).trans ih

end Strategy

theorem card_addr_pos : (0 : ℝ) < Fintype.card (Addr b B) := Nat.cast_pos.2 Fintype.card_pos

namespace Strategy

variable (S : Strategy b B)

/-- **A4.** Adaptive averaging: a potential that does not increase on average
when the chosen fresh bit is exposed has mean at most its initial value. -/
theorem expect_run_le (Φ : PA b B → ℝ)
    (hΦ : ∀ π i j, S π = some (i, j) → π i j = none →
      (Φ (π.set i j false) + Φ (π.set i j true)) / 2 ≤ Φ π) (n : ℕ) :
    𝔼 X, Φ (S.run X n) ≤ Φ PA.empty := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ card_addr_pos]
  have := S.sum_run_le Φ hΦ n
  linarith

/-- **A4** at the leaf. -/
theorem expect_leaf_le (Φ : PA b B → ℝ)
    (hΦ : ∀ π i j, S π = some (i, j) → π i j = none →
      (Φ (π.set i j false) + Φ (π.set i j true)) / 2 ≤ Φ π) :
    𝔼 X, Φ (S.leaf X) ≤ Φ PA.empty :=
  S.expect_run_le Φ hΦ (B * b)

end Strategy

/-! ## Part B: greedy exposure by prices -/

section Price

variable {J : Type*} (kills : J → Fin B → Fin b → Bool → Prop)

/-- No exposed bit has decided the occurrence. -/
def survives (π : PA b B) (e : J) : Prop := ∀ i j v, π i j = some v → ¬ kills e i j v

/-- Some value of the bit decides the occurrence. -/
def touches (e : J) (i : Fin B) (j : Fin b) : Prop := ∃ v, kills e i j v

theorem survives_set {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none) (v : Bool)
    (e : J) : survives kills (π.set i j v) e ↔ survives kills π e ∧ ¬ kills e i j v := by
  constructor
  · intro h
    refine ⟨fun i' j' w hw => h i' j' w ?_, h i j v (PA.set_self π i j v)⟩
    rw [PA.set_apply]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      rw [hn] at hw; cases hw
    · exact hw
  · rintro ⟨h1, h2⟩ i' j' w hw
    rw [PA.set_apply] at hw
    split_ifs at hw with hc
    · obtain ⟨rfl, rfl⟩ := hc
      cases hw
      exact h2
    · exact h1 i' j' w hw

variable [Fintype J] (price : J → ℝ)

/-- Total price of the surviving occurrences touching a bit. -/
def load (π : PA b B) (i : Fin B) (j : Fin b) : ℝ :=
  ∑ e ∈ univ.filter (fun e => survives kills π e ∧ touches kills e i j), price e

/-- Total price of the surviving occurrences. -/
def surv (π : PA b B) : ℝ := ∑ e ∈ univ.filter (fun e => survives kills π e), price e

/-- Total price of the surviving occurrences decided by giving a bit the value `v`. -/
def killed (π : PA b B) (i : Fin B) (j : Fin b) (v : Bool) : ℝ :=
  ∑ e ∈ univ.filter (fun e => survives kills π e ∧ kills e i j v), price e

/-- Expose an unexposed bit of surviving load at least one, while there is one. -/
def priceStrategy : Strategy b B := fun π =>
  if h : ∃ ij : Fin B × Fin b, π ij.1 ij.2 = none ∧ 1 ≤ load kills price π ij.1 ij.2 then
    some (Classical.choose h) else none

theorem priceStrategy_spec (π : PA b B) :
    (priceStrategy kills price π = none ∧
        ∀ i j, π i j = none → load kills price π i j < 1) ∨
      ∃ i j, priceStrategy kills price π = some (i, j) ∧ π i j = none ∧
        1 ≤ load kills price π i j := by
  unfold priceStrategy
  split_ifs with hex
  · right
    exact ⟨(Classical.choose hex).1, (Classical.choose hex).2, rfl, Classical.choose_spec hex⟩
  · left
    refine ⟨rfl, fun i j hn => ?_⟩
    by_contra hlt
    exact hex ⟨(i, j), hn, not_lt.1 hlt⟩

theorem priceStrategy_some {π : PA b B} {i : Fin B} {j : Fin b}
    (h : priceStrategy kills price π = some (i, j)) :
    π i j = none ∧ 1 ≤ load kills price π i j := by
  rcases priceStrategy_spec kills price π with ⟨h0, -⟩ | ⟨i', j', hS, hn, hl⟩
  · rw [h0] at h; cases h
  · rw [hS] at h; cases h; exact ⟨hn, hl⟩

/-- **B1.** At the leaf every unexposed bit has surviving load less than one. -/
theorem load_leaf_lt (X : Addr b B) (i : Fin B) (j : Fin b)
    (h : (priceStrategy kills price).leaf X i j = none) :
    load kills price ((priceStrategy kills price).leaf X) i j < 1 := by
  rcases priceStrategy_spec kills price ((priceStrategy kills price).leaf X) with
    ⟨-, h1⟩ | ⟨i', j', hS, hn, -⟩
  · exact h1 i j h
  · rcases (priceStrategy kills price).leaf_stop X with h0 | ⟨i'', j'', hS', hn'⟩
    · rw [h0] at hS; cases hS
    · rw [hS] at hS'; cases hS'; exact absurd hn hn'

theorem surv_nonneg (hp : ∀ e, 0 ≤ price e) (π : PA b B) : 0 ≤ surv kills price π :=
  Finset.sum_nonneg fun e _ => hp e

theorem killed_nonneg (hp : ∀ e, 0 ≤ price e) (π : PA b B) (i : Fin B) (j : Fin b) (v : Bool) :
    0 ≤ killed kills price π i j v :=
  Finset.sum_nonneg fun e _ => hp e

theorem surv_empty : surv kills price (PA.empty : PA b B) = ∑ e, price e := by
  unfold surv
  rw [Finset.filter_true_of_mem]
  intro e _ i j v h
  simp [PA.empty] at h

theorem surv_set {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none) (v : Bool) :
    surv kills price (π.set i j v) = surv kills price π - killed kills price π i j v := by
  unfold surv killed
  simp only [Finset.sum_filter]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [survives_set kills hn]
  by_cases h1 : survives kills π e <;> by_cases h2 : kills e i j v <;> simp [h1, h2]

theorem load_le_killed (hp : ∀ e, 0 ≤ price e) (π : PA b B) (i : Fin B) (j : Fin b) :
    load kills price π i j ≤ killed kills price π i j false + killed kills price π i j true := by
  unfold load killed touches
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have := hp e
  split_ifs with ha <;>
    first
    | linarith
    | (exfalso; obtain ⟨hs, v, hv⟩ := ha; cases v <;> tauto)

end Price

theorem exp_pair_le {k₀ k₁ : ℝ} (h0 : 0 ≤ k₀) (h1 : 0 ≤ k₁) (h : 1 ≤ k₀ + k₁) :
    Real.exp (-k₀) + Real.exp (-k₁) ≤ 1 + Real.exp (-1) := by
  by_cases hk : 1 ≤ k₀
  · have a1 : Real.exp (-k₀) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have a2 : Real.exp (-k₁) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  · have hk := not_le.1 hk
    have a1 : Real.exp (-k₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have a2 : Real.exp (k₀ - 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have a3 : Real.exp (-k₁) ≤ Real.exp (k₀ - 1) := Real.exp_le_exp.2 (by linarith)
    have a4 : Real.exp (-k₀) * Real.exp (k₀ - 1) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2)]

/-- The base of the step tail. -/
def rho : ℝ := (1 + Real.exp (-1)) / 2

theorem rho_pos : 0 < rho := by unfold rho; positivity

theorem rho_le_one : rho ≤ 1 := by
  unfold rho
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

theorem pot_arith (A E r x0 x1 : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hr : 0 < r)
    (hx : (x0 + x1) / 2 ≤ r) : (A * r⁻¹ * (E * x0) + A * r⁻¹ * (E * x1)) / 2 ≤ A * E := by
  have h1 : r⁻¹ * ((x0 + x1) / 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ hr]; linarith
  calc (A * r⁻¹ * (E * x0) + A * r⁻¹ * (E * x1)) / 2
      = A * E * (r⁻¹ * ((x0 + x1) / 2)) := by ring
    _ ≤ A * E * 1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hE)
    _ = A * E := mul_one _

section PriceTail

variable {J : Type*} [Fintype J] (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)

/-- The potential of the step tail. -/
def pricePot (π : PA b B) : ℝ := rho⁻¹ ^ π.count * Real.exp (surv kills price π)

theorem pricePot_empty :
    pricePot kills price (PA.empty : PA b B) = Real.exp (∑ e, price e) := by
  unfold pricePot
  rw [PA.count_empty, surv_empty, pow_zero, one_mul]

theorem pricePot_set {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none) (v : Bool) :
    pricePot kills price (π.set i j v) =
      rho⁻¹ ^ π.count * rho⁻¹ *
        (Real.exp (surv kills price π) * Real.exp (-killed kills price π i j v)) := by
  unfold pricePot
  rw [PA.count_set hn, surv_set kills price hn, sub_eq_add_neg, Real.exp_add, pow_succ]

theorem pricePot_step (hp : ∀ e, 0 ≤ price e) (π : PA b B) (i : Fin B) (j : Fin b)
    (hS : priceStrategy kills price π = some (i, j)) (hn : π i j = none) :
    (pricePot kills price (π.set i j false) + pricePot kills price (π.set i j true)) / 2 ≤
      pricePot kills price π := by
  have hl := (priceStrategy_some kills price hS).2
  have hk := load_le_killed kills price hp π i j
  have hexp := exp_pair_le (killed_nonneg kills price hp π i j false)
    (killed_nonneg kills price hp π i j true) (by linarith)
  rw [pricePot_set kills price hn, pricePot_set kills price hn]
  refine pot_arith _ _ _ _ _ (pow_nonneg (inv_nonneg.2 rho_pos.le) _) (Real.exp_pos _).le
    rho_pos ?_
  unfold rho
  linarith

/-- **B2.** The step tail of the greedy exposure. -/
theorem steps_tail (hp : ∀ e, 0 ≤ price e) (t : ℕ) :
    ((univ.filter fun X : Addr b B =>
        t ≤ ((priceStrategy kills price).leaf X).count).card : ℝ) / Fintype.card (Addr b B) ≤
      Real.exp (∑ e, price e) * ((1 + Real.exp (-1)) / 2) ^ t := by
  have hsum := (priceStrategy kills price).sum_run_le (pricePot kills price)
    (fun π i j hS hn => pricePot_step kills price hp π i j hS hn) (B * b)
  have hinv : 1 ≤ rho⁻¹ := (one_le_inv₀ rho_pos).2 rho_le_one
  have hmark := card_filter_le_sum
    (fun X : Addr b B => t ≤ ((priceStrategy kills price).leaf X).count)
    (fun X => rho ^ t * pricePot kills price ((priceStrategy kills price).leaf X))
    (fun X => mul_nonneg (pow_nonneg rho_pos.le _)
      (mul_nonneg (pow_nonneg (inv_nonneg.2 rho_pos.le) _) (Real.exp_pos _).le))
    (fun X hX => by
      have h1 : rho⁻¹ ^ t ≤ rho⁻¹ ^ ((priceStrategy kills price).leaf X).count :=
        pow_le_pow_right₀ hinv hX
      have h2 : 1 ≤ Real.exp (surv kills price ((priceStrategy kills price).leaf X)) :=
        Real.one_le_exp (surv_nonneg kills price hp _)
      have h3 : rho ^ t * rho⁻¹ ^ t = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ rho_pos.ne', one_pow]
      calc (1 : ℝ) = rho ^ t * (rho⁻¹ ^ t * 1) := by rw [mul_one, h3]
        _ ≤ rho ^ t * pricePot kills price ((priceStrategy kills price).leaf X) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 zero_le_one (pow_nonneg (inv_nonneg.2 rho_pos.le) _))
            (pow_nonneg rho_pos.le _))
  rw [div_le_iff₀ card_addr_pos]
  calc ((univ.filter fun X : Addr b B =>
        t ≤ ((priceStrategy kills price).leaf X).count).card : ℝ)
      ≤ ∑ X, rho ^ t * pricePot kills price ((priceStrategy kills price).leaf X) := hmark
    _ = rho ^ t * ∑ X, pricePot kills price ((priceStrategy kills price).run X (B * b)) := by
      rw [Finset.mul_sum]; rfl
    _ ≤ rho ^ t * (Fintype.card (Addr b B) * pricePot kills price PA.empty) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg rho_pos.le _)
    _ = Real.exp (∑ e, price e) * ((1 + Real.exp (-1)) / 2) ^ t * Fintype.card (Addr b B) := by
      rw [pricePot_empty]; unfold rho; ring

end PriceTail

end

end SelectiveLookup

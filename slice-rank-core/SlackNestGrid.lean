module

public import SlackNestBox
public import JointExponent
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Joint
variable {I F : Type} [Field F] {X : I → Type} [Fintype I]

/-- The one-box input. At this point no compatibility of the choices is assumed.
Only grid points are needed. The two protected boxes can be empty on the edges. -/
def Protected (Good : ℕ → ℕ → Box F X → Prop) (n s C : ℕ) : Prop :=
  ∀ i j : ℕ, j ≤ i → ∀ A B : Box F X, ∃ D : Box F X,
    Good (16^i) (16^j-1) D ∧ A.Inside D ∧ B.Inside D ∧
    ∃ m : ℕ, m^2 ≤ (C*s)^2 * (16^i)^(twicePower n-1) * 16^j ∧
      D.side ≤ m + 2*(A.side+B.side)

variable {Good : ℕ → ℕ → Box F X → Prop} {n s C : ℕ}

/-- Exact square root of the intrinsic estimate at powers of sixteen. -/
def weight (n s C i j : ℕ) := C*s * (4^i)^(twicePower n-1) * 4^j

theorem weight_sq (n s C i j : ℕ) :
    weight n s C i j ^ 2 = (C*s)^2 * (16^i)^(twicePower n-1) * 16^j := by
  rw [weight, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (twicePower n-1) 2,
    pow_mul, ← pow_mul 4 i, Nat.mul_comm i 2, pow_mul, ← pow_mul 4 j, Nat.mul_comm j 2, pow_mul]
  rfl

private theorem exponent (hn : 3 ≤ n) : 2 ≤ twicePower n - 1 := by
  have h : 7 ≤ twicePower n := by
    rw [power_sum]
    exact (show 7 ≤ ∑ i ∈ Finset.range 3, increment i by decide).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono hn))
  omega

/-- The clipped horizontal predecessor is no more expensive than the unclipped one.
We only need growth by sixteen, although the true growth is at least 4096. -/
private theorem horizontal (hn : 3 ≤ n) (i j : ℕ) :
    16 * weight n s C i (min j i) ≤ weight n s C (i+1) j := by
  have factor : 16 ≤ 4^(twicePower n-1) :=
    Nat.pow_le_pow_right (by decide : 0 < 4) (exponent hn)
  unfold weight
  rw [pow_succ, mul_pow]
  calc
    _ ≤ 4^(twicePower n-1) * (C*s * (4^i)^(twicePower n-1) * 4^j) :=
      Nat.mul_le_mul factor (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (min_le_left _ _)))
    _ = _ := by ring

private theorem vertical (i j : ℕ) :
    4 * weight n s C i j = weight n s C i (j+1) := by rw [weight, weight, pow_succ]; ring

namespace Protected
variable (h : Protected Good n s C)

private def step (i j : ℕ) (A B : Box F X) : Box F X :=
  if hj : j ≤ i then (h i j hj A B).choose else Box.empty F X

/-- Recursion uses the original problem at both predecessors, not the predecessor's
restricted tensors. Only the lower triangle ever contributes to a valid cell. -/
private def grid (i j : ℕ) : Box F X :=
  h.step i j
    (if _ : 0 < i then grid (i-1) (min j (i-1)) else Box.empty F X)
    (if _ : 0 < j then grid i (j-1) else Box.empty F X)
termination_by i + j
decreasing_by all_goals omega

private theorem cell (hn : 3 ≤ n) (i j : ℕ) (valid : j ≤ i) :
    Good (16^i) (16^j-1) (h.grid i j) ∧
    (h.grid i j).side ≤ 4 * weight n s C i j ∧
    ∀ k l, k ≤ i → l ≤ j → l ≤ k → (h.grid k l).Inside (h.grid i j) := by
  let A := if _ : 0 < i then h.grid (i-1) (min j (i-1)) else Box.empty F X
  let B := if _ : 0 < j then h.grid i (j-1) else Box.empty F X
  have eq : h.grid i j = (h i j valid A B).choose := by
    rw [grid, step, dite_eq_left valid]
  obtain ⟨good, left, down, m, hm, cost⟩ := (h i j valid A B).choose_spec
  rw [← eq] at good left down cost
  rw [← weight_sq, Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)] at hm
  refine ⟨good, ?_, ?_⟩
  · have ha : 4 * A.side ≤ weight n s C i j := by
      unfold A
      split
      · have prev := (cell hn (i-1) (min j (i-1)) (min_le_right _ _)).2.1
        have growth := horizontal (s := s) (C := C) hn (i-1) j
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at growth
        omega
      · rw [Box.side_empty]; simp
    have hb : B.side ≤ weight n s C i j := by
      unfold B
      split
      · have prev := (cell hn i (j-1) (by omega)).2.1
        rw [vertical, Nat.sub_add_cancel (by omega : 1 ≤ j)] at prev
        exact prev
      · rw [Box.side_empty]; exact Nat.zero_le _
    omega
  · intro k l hk hl hkl
    rcases hk.eq_or_lt with rfl | lt
    · rcases hl.eq_or_lt with rfl | lt
      · exact Box.Inside.refl _
      · apply Box.Inside.trans _ down
        unfold B
        rw [dite_eq_left (by omega : 0 < j)]
        exact (cell hn _ _ (by omega)).2.2 _ _ le_rfl (by omega) hkl
    · apply Box.Inside.trans _ left
      unfold A
      rw [dite_eq_left (by omega : 0 < i)]
      exact (cell hn _ _ (min_le_right _ _)).2.2 k l (by omega) (by omega) hkl
termination_by i + j
decreasing_by all_goals omega

/-- One simultaneous choice for all points, including the clipped diagonal. -/
theorem grid_nesting (hn : 3 ≤ n) (localStep : Protected Good n s C) :
    ∃ G : ℕ → ℕ → Box F X, ∀ i j, j ≤ i →
      Good (16^i) (16^j-1) (G i j) ∧ (G i j).side ≤ 4 * weight n s C i j ∧
      ∀ k l, k ≤ i → l ≤ j → l ≤ k → (G k l).Inside (G i j) :=
  ⟨localStep.grid, localStep.cell hn⟩

#check grid_nesting
#print axioms grid_nesting
end Protected

/-- Round the threshold and the *number* of available slack levels, not `e` itself. -/
def level (q e : ℕ) := Nat.clog 16 (1 + min e (q-1))

theorem level_mono {q e r f : ℕ} (hq : q ≤ r) (he : e ≤ f) : level q e ≤ level r f :=
  Nat.clog_mono_right _ (by omega)

theorem level_le {q : ℕ} (hq : 0 < q) (e : ℕ) : level q e ≤ Nat.clog 16 q :=
  Nat.clog_mono_right _ (by omega)

theorem rounded_list {q e l ρ : ℕ} (hl : l < q) (he : l ≤ ρ + e) :
    l < 16 ^ Nat.clog 16 q ∧ l ≤ ρ + (16 ^ level q e - 1) := by
  have := Nat.le_pow_clog (by decide : 1 < 16) (1 + min e (q-1))
  unfold level
  exact ⟨hl.trans_le (Nat.le_pow_clog (by decide) _), by omega⟩

private theorem round_cost {q : ℕ} (hq : 0 < q) : 16 ^ Nat.clog 16 q ≤ 16*q := by
  by_cases h : 1 < q
  · have adj := Nat.pow_pred_clog_lt_self 16 h
    have pos := Nat.clog_pos (by decide : 1 < 16) h
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos pos, pow_succ]
    omega
  · rw [show q = 1 by omega, Nat.clog_one_right]; decide

/-- Squared side bound, using the same exponent convention as `Joint.box_square`.
The extra constant depends only on the order, never on `s`, `q` or `e`. -/
def budget (n s C q e : ℕ) :=
  16 ^ (twicePower n + 1) * (C*s)^2 * q^(twicePower n-1) * (1 + min e q)

theorem rounded_cost {q e : ℕ} (hn : 3 ≤ n) (hq : 0 < q) :
    (4 * weight n s C (Nat.clog 16 q) (level q e))^2 ≤ budget n s C q e := by
  have h : 16 ^ level q e ≤ 16 * (1 + min e q) :=
    (round_cost (by omega : 0 < 1 + min e (q-1))).trans (by omega)
  rw [mul_pow, weight_sq, budget]
  calc
    _ ≤ 4^2 * ((C*s)^2 * (16*q)^(twicePower n-1) * (16 * (1+min e q))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (round_cost hq) _)) h)
    _ = _ := by
      have := exponent hn
      rw [show twicePower n + 1 = twicePower n - 1 + 2 by omega, pow_add, mul_pow 16 q]
      ring

/-- The reusable reduction needs only downward closure for the actual length
and slack tests. It does not assume monotonicity of the one-step choices. -/
theorem Protected.rounded (hn : 3 ≤ n) (localStep : Protected Good n s C)
    (weaken : ∀ q e r f A, q ≤ r →
      (∀ l ρ : ℕ, l < q → l ≤ ρ+e → l ≤ ρ+f) → Good r f A → Good q e A) :
    ∃ D : ℕ → ℕ → Box F X,
      (∀ q e, 0 < q → Good q e (D q e) ∧ (D q e).side^2 ≤ budget n s C q e) ∧
      (∀ q e r f, q ≤ r → e ≤ f → (D q e).Inside (D r f)) ∧
      ∀ e, D 0 e = Box.empty F X := by
  obtain ⟨G,hG⟩ := localStep.grid_nesting hn
  let D (q e : ℕ) := if 0 < q then G (Nat.clog 16 q) (level q e) else Box.empty F X
  refine ⟨D, ?_, ?_, fun e => by simp [D]⟩
  · intro q e hq
    simp only [D, ite_eq_left hq]
    obtain ⟨good, size, _⟩ := hG _ _ (level_le hq e)
    exact ⟨weaken _ _ _ _ _ (Nat.le_pow_clog (by decide) _)
      (fun _ _ hl he => (rounded_list hl he).2) good,
      (Nat.pow_le_pow_left size 2).trans (rounded_cost hn hq)⟩
  · intro q e r f hq he
    by_cases pos : 0 < q
    · have hr := pos.trans_le hq
      simp only [D, ite_eq_left pos, ite_eq_left hr]
      exact (hG _ _ (level_le hr f)).2.2 _ _ (Nat.clog_mono_right _ hq)
        (level_mono hq he) (level_le pos e)
    · simp only [D, ite_eq_right pos]
      exact Box.empty_inside _

#check rounded_list
#print axioms rounded_list
#check rounded_cost
#print axioms rounded_cost
#check Protected.rounded
#print axioms Protected.rounded
end SliceCore.Block.Rectangular.Slack

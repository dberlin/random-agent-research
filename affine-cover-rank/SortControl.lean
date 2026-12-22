import Walsh

/-!
# The Sort control (Section 2 of the paper)

`Sort(x₁,x₂,x₃,x₄) = 1` iff `x₁ ≥ x₂ ≥ x₃ ≥ x₄` or `x₁ ≤ x₂ ≤ x₃ ≤ x₄`. Its sign
`(-1)^Sort` has exactly four nonzero Walsh coefficients, all of absolute value `1/2`, at the
frequencies `{1,2}`, `{2,3}`, `{3,4}`, `{1,4}` (indices from one); in particular no constant term.

* `sort_walsh`: the sixteen unnormalized coefficients (an exact finite computation by `decide`
  over the integers, transferred to the real Walsh transform).
* `sort_sp`: `sp((-1)^Sort) = 4`.
* `sortSparsity_eq`, `sort_log_le`: the recurrence `k_{d+1} = 4 k_d²`, `k_1 = 4`, has solution
  `k_d = 4^(2^d - 1)`, so `log₂ k_d = 2(2^d - 1) < 2 √(4^d)`.
-/

namespace AffineCoverRank

open Finset

/-- The Sort function on four bits, as a Boolean. -/
def sortBool (x : Cube 4) : Bool :=
  (decide ((x 0).val ≥ (x 1).val ∧ (x 1).val ≥ (x 2).val ∧ (x 2).val ≥ (x 3).val)) ||
  (decide ((x 0).val ≤ (x 1).val ∧ (x 1).val ≤ (x 2).val ∧ (x 2).val ≤ (x 3).val))

/-- The sign `(-1)^Sort` with integer values. -/
def sortZ (x : Cube 4) : ℤ := if sortBool x then -1 else 1

/-- Integer character. -/
def chiZ {d : ℕ} (u x : Cube d) : ℤ := if dot u x = 0 then 1 else -1

/-- Integer Walsh coefficient. -/
def walshZ {d : ℕ} (g : Cube d → ℤ) (u : Cube d) : ℤ := ∑ x, g x * chiZ u x

/-- The four frequencies of Sort and their signs, as an integer table: `16 · (±1/2) = ±8`. -/
def sortTable (u : Cube 4) : ℤ :=
  if u = ![1, 1, 0, 0] then -8 else
  if u = ![0, 1, 1, 0] then -8 else
  if u = ![0, 0, 1, 1] then -8 else
  if u = ![1, 0, 0, 1] then 8 else 0

theorem sort_walshZ : ∀ u : Cube 4, walshZ sortZ u = sortTable u := by
  decide

lemma chi_eq_chiZ {d : ℕ} (u x : Cube d) : chi u x = (chiZ u x : ℝ) := by
  unfold chi chiZ sgn
  split_ifs <;> simp

/-- **Sort spectrum.** The unnormalized real Walsh coefficients of `(-1)^Sort` are `±8`
(normalized `±1/2`) at four frequencies and `0` elsewhere. -/
theorem sort_walsh (u : Cube 4) :
    walsh (fun x => (sortZ x : ℝ)) u = (sortTable u : ℝ) := by
  rw [← sort_walshZ u, walsh, walshZ]
  push_cast
  exact sum_congr rfl (fun x _ => by rw [chi_eq_chiZ])

/-- `(-1)^Sort` has Walsh sparsity four. -/
theorem sort_sp : sp (fun x => (sortZ x : ℝ)) = 4 := by
  have h : wsupp (fun x => (sortZ x : ℝ)) =
      univ.filter (fun u : Cube 4 => sortTable u ≠ 0) := by
    ext u
    simp only [wsupp, mem_filter, mem_univ, true_and, sort_walsh]
    exact_mod_cast Iff.rfl
  rw [sp, h]
  decide

/-- The sparsity of the `d`-fold Sort composition, by the recurrence `k_{d+1} = 4 k_d²`. -/
def sortSparsity : ℕ → ℕ
  | 0 => 1
  | d + 1 => 4 * sortSparsity d ^ 2

theorem sortSparsity_eq (d : ℕ) : sortSparsity d = 4 ^ (2 ^ d - 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [sortSparsity, ih, ← pow_mul, ← pow_succ']
    congr 1
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- `log₂ k_d = 2(2^d - 1)`, which is less than `2 √n` for `n = 4^d` bits. -/
theorem sort_log_le (d : ℕ) :
    sortSparsity d = 2 ^ (2 * (2 ^ d - 1)) ∧ 2 * (2 ^ d - 1) < 2 * 2 ^ d ∧
      (2 ^ d) ^ 2 = 4 ^ d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sortSparsity_eq, pow_mul]; norm_num
  · have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  · rw [← pow_mul, mul_comm, pow_mul]; norm_num

end AffineCoverRank

import Representation

/-! # Restriction to the cyclic subgroup of order five -/
namespace WiredThresholds
open Finset Filter Real
noncomputable section

abbrev Letter := Equiv.Perm (ZMod 5)

/-- The bit zero supplies the identity; one supplies a five-cycle. -/
def cycleLetter (z : ZMod 2) : Letter := Equiv.addRight (z.val : ZMod 5)

lemma cycle_ordered {n : ℕ} (x : Bits (Fin n)) :
    ordered (fun i => cycleLetter (x i)) = Equiv.addRight (weight x) := by
  induction n with
  | zero => ext a; simp [ordered, weight]
  | succ n ih =>
    unfold ordered
    rw [List.ofFn_succ, List.prod_cons, ← ordered, ih (fun i => x i.succ)]
    ext a
    rw [Equiv.Perm.mul_apply]
    simp only [cycleLetter, Equiv.coe_addRight, weight]
    rw [Fin.sum_univ_succ (fun i => ((x i).val : ZMod 5))]
    abel

lemma cycle_identity {n : ℕ} (x : Bits (Fin n)) :
    ordered (fun i => cycleLetter (x i)) = 1 ↔ weight x = 0 := by
  rw [cycle_ordered]
  constructor
  · intro h; simpa using DFunLike.congr_fun h 0
  · intro h; ext a; simp [h]

namespace Wiring
variable {n b d : ℕ} (W : Wiring (Fin n × Fin b) d) (code : ZMod 2 → Bits (Fin b))

/-- Restrict each letter to two codewords. Absorb constants in the tables. -/
def onLetters : Wiring (Fin n) d where
  tables := W.tables
  port j p i := ∑ k, W.port j p (i,k) * (code 1 k - code 0 k)
  value j z := W.value j fun p => (∑ v, W.port j p v * code 0 v.2) + z p
  tests := W.tests
  fan := W.fan
  source := W.source
  coeff := W.coeff
  score := W.score
  bias := W.bias

lemma onLetters_cost : (W.onLetters code).cost ≤ W.cost := by
  unfold cost
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  unfold load
  rw [sum_comm (s := (univ : Finset (Fin b)))]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin b)))]
  refine sum_le_sum fun p _ => ?_
  change (if (∑ k, W.port j p (i,k) * (code 1 k - code 0 k)) = 0 then 0 else 1) ≤ _
  split
  · exact Nat.zero_le _
  · rename_i h
    obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    have hp : W.port j p (i,k) ≠ 0 := left_ne_zero_of_mul hne
    refine le_trans ?_ (single_le_sum (fun k _ => Nat.zero_le _) hk)
    simp [hp]

private lemma onLetters_value (x : Bits (Fin n)) (j : Fin W.tables) :
    (W.onLetters code).value j ((W.onLetters code).args x j) =
      W.value j (W.args (fun v => code (x v.1) v.2) j) := by
  change W.value j _ = _
  apply congrArg (W.value j)
  funext p
  change (∑ v, W.port j p v * code 0 v.2) +
    (∑ i, (∑ k, W.port j p (i,k) * (code 1 k - code 0 k)) * x i) =
    ∑ v, W.port j p v * code (x v.1) v.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun v => W.port j p v * code (x v.1) v.2),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (x i) with h|h <;> simp [h]
  ring

lemma onLetters_score (x : Bits (Fin n)) :
    (W.onLetters code).bias + (∑ i, (W.onLetters code).score i
      ((W.onLetters code).test i ((W.onLetters code).args x))) =
      W.bias + (∑ i, W.score i (W.test i (W.args (fun v => code (x v.1) v.2)))) := by
  apply congrArg (W.bias + ·)
  apply sum_congr (s₁ := (univ : Finset (Fin W.tests))) rfl
  intro i _
  apply congrArg (W.score i)
  unfold test
  apply sum_congr (s₁ := (univ : Finset (Fin (W.fan i)))) rfl
  intro e _
  exact congrArg (W.coeff i e * ·) (W.onLetters_value code x (W.source i e))

end Wiring

/-- Theorem 1 on valid permutation words. Even the code width and encoding
may vary with length. Only values on encoded words are constrained. -/
theorem permutation_lower_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (b : ℕ) (enc : Letter ↪ Bits (Fin b))
      (R : Representation (Fin n × Fin b) d),
      (∀ u : Fin n → Letter, R.accepts (fun v => enc (u v.1) v.2) ↔ ordered u = 1) →
      (n : ℝ) ^ ((4 : ℝ) / 3) * exp (-B * √(log (n + 2))) ≤ R.cost := by
  obtain ⟨B, hb, h⟩ := wired_four_thirds d hd
  refine ⟨B, hb, ?_⟩
  filter_upwards [h] with n hn b enc R hr
  obtain ⟨W, hc, he⟩ := R.normalize
  let code (z : ZMod 2) := enc (cycleLetter z)
  have hw : (W.onLetters code).Computes := by
    intro x
    rw [W.onLetters_score, he, ← cycle_identity]
    exact hr (fun i => cycleLetter (x i))
  rw [← hc]
  exact (hn _ hw).trans (by exact_mod_cast W.onLetters_cost code)

end
end WiredThresholds

module

public import Recursive

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset

/-- Character in turns, with an unrestricted integer frequency. -/
def turn (x : ℝ) := Complex.exp (x * (2 * (Real.pi : ℂ) * Complex.I))

lemma turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  simp [turn, add_mul, Complex.exp_add]

lemma turn_nat (n : ℕ) : turn n = 1 := by
  simp [turn, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]

structure Digit where
  m : ℕ
  pos : 0 < m
  value : ℕ → ℂ
  budget : ℝ
  nonneg : 0 ≤ budget
  twisted : ∀ θ : ℝ, ∃ c : Fin m → ℂ, (∑ a, ‖c a‖) ≤ budget ∧
    ∀ j : ℕ, j < m → value j * turn (θ * j) = ∑ a, c a * turn ((a.val : ℝ) * j / m)

def period : List Digit → ℕ
  | [] => 1
  | b :: l => b.m * period l

def budget : List Digit → ℝ
  | [] => 1
  | b :: l => b.budget * budget l

def packed : List Digit → ℕ → ℂ
  | [], _ => 1
  | b :: l, t => b.value (t % b.m) * packed l (t / b.m)

lemma period_pos (l : List Digit) : 0 < period l := by
  induction l with
  | nil => simp [period]
  | cons b _ ih => exact Nat.mul_pos b.pos ih

/-- The carry contributes only an integral turn. No coprimality is needed. -/
lemma carry_turn (m D v a t : ℕ) (hm : 0 < m) (hd : 0 < D) :
    turn (((v + D * a : ℕ) : ℝ) * t / ((m * D : ℕ) : ℝ)) =
      turn ((v : ℝ) / (m * (D : ℝ)) * (t % m : ℕ)) *
      turn ((a : ℝ) * (t % m : ℕ) / m) * turn ((v : ℝ) * (t / m : ℕ) / D) := by
  rw [← turn_add, ← turn_add]
  let j := t % m
  let k := t / m
  have eq : (t : ℝ) = (j : ℝ) + m * (k : ℝ) := by exact_mod_cast (Nat.mod_add_div t m).symm
  have ar : ((v + D * a : ℕ) : ℝ) * t / ((m * D : ℕ) : ℝ) =
      (v : ℝ) / (m * (D : ℝ)) * j + (a : ℝ) * j / m + (v : ℝ) * k / D + ((a*k : ℕ) : ℝ) := by
    rw [eq]; push_cast; field_simp; ring
  rw [ar, turn_add, turn_nat, mul_one]

/-- Mixed-radix part of Lemma 5. Frequencies and coefficients are constructed
recursively, with exactly one coefficient per residue in cardinality. -/
theorem packed_expansion (l : List Digit) :
    ∃ (U : Type) (_ : Fintype U) (k : U → ℕ) (c : U → ℂ), Fintype.card U = period l ∧
      (∑ u, ‖c u‖) ≤ budget l ∧ ∀ t : ℕ, packed l t =
        ∑ u, c u * turn ((k u : ℝ) * t / period l) := by
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;>
      simp [budget, period, packed, turn]
  | cons b l ih =>
    obtain ⟨U, inst, k, c, hc, hn, he⟩ := ih
    let θ := fun u => (k u : ℝ) / (b.m * (period l : ℝ))
    choose r hr eq using fun u => b.twisted (-θ u)
    refine ⟨U × Fin b.m, inferInstance, fun p => k p.1 + period l * p.2.val,
      fun p => r p.1 p.2 * c p.1, by simp [hc, period, mul_comm], ?_, ?_⟩
    · rw [Fintype.sum_prod_type, budget]
      simp only [norm_mul, ← sum_mul]
      exact (sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hr u) (norm_nonneg _)).trans
        (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hn b.nonneg)
    · intro t
      rw [packed, he, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      have e : turn (θ u * (t % b.m : ℕ)) * (∑ a, r u a * turn ((a.val : ℝ) * (t % b.m : ℕ) / b.m)) =
          b.value (t % b.m) := by
        rw [← eq u _ (Nat.mod_lt t b.pos), mul_left_comm, ← turn_add, neg_mul, add_neg_cancel]
        simp [turn]
      rw [← e, mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [period, carry_turn _ _ _ _ _ b.pos (period_pos l)]
      unfold θ; ring

/-- Any sampler controlling cyclic characters pays its accuracy only once,
regardless of the number of digits. -/
theorem packed_sampling (l : List Digit) {w : Fin (period l) → ℝ}
    (hw : ∀ j, 0 ≤ w j) (h : ∑ j, w j = 1) {η : ℝ} (hη : 0 ≤ η)
    (bias : ∀ k : ℕ, ‖mix w (fun t => turn ((k : ℝ) * t.val / period l)) -
      mix (uniform (period l)) (fun t => turn ((k : ℝ) * t.val / period l))‖ ≤ η) :
    ‖mix w (fun t => packed l t.val) - mix (uniform (period l)) (fun t => packed l t.val)‖ ≤ budget l * η := by
  obtain ⟨U, inst, k, c, _, hn, he⟩ := packed_expansion l
  have err := expansion_transfer (F := fun u (t : Fin (period l)) => turn ((k u : ℝ) * t.val / period l))
    (t := fun t => packed l t.val) (δ := 0) (fun _ => by unfold uniform; positivity)
    (uniform_mass (period_pos l)) hw h hη hn (fun t => by rw [he]; simp) (fun u => bias (k u))
  simpa using err

end
end ThresholdCounting

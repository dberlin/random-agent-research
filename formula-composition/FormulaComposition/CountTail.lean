module

public import FormulaComposition.CountBucket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Real Finset
open scoped Classical
noncomputable section

variable {k u d n m L : ℕ} {e r : ℝ}

def info (u : ℕ) := log 2 * (2 : ℝ) ^ u
def price (k u : ℕ) := log (alpha k u) / info u

theorem info_pos (u : ℕ) : 0 < info u := mul_pos (log_pos (by norm_num)) (by positivity)

theorem table_count (k u : ℕ) : ((2 : ℝ) ^ (2 ^ u : ℕ)) ^ k = exp (k * info u) := by
  rw [exp_nat_mul, info, mul_comm (log 2), show (2 : ℝ) ^ u = ((2 ^ u : ℕ) : ℝ) by simp,
    exp_nat_mul, exp_log (by norm_num)]

theorem alpha_count (k u n : ℕ) : (alpha k u) ^ (n + 1) =
    exp ((n * price k u) * info u + log (alpha k u)) := by
  have hp := info_pos u
  have ha : 0 < alpha k u := by unfold alpha; positivity
  rw [price, mul_assoc, div_mul_cancel₀ _ hp.ne', exp_add, exp_nat_mul, exp_log ha, pow_succ]

def overhead (k u d : ℕ) : ℝ := 2 * log (alpha k u) +
    3 * ((k : ℝ) * ((2 * (2 ^ u / d) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1)) +
    log (Fintype.card (Option Rule))

theorem plan_count (k u d : ℕ) : (Fintype.card (Plan k u d) : ℝ) ≤
    exp ((k : ℝ) * ((2 * (2 ^ u / d) : ℕ) : ℝ) * log ((Fintype.card (Letter k u) : ℝ) + 1)) := by
  unfold Plan
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have h := Nat.pow_le_pow_left (messages_card k u (2 * (2 ^ u / d))) k
  refine (Nat.cast_le.mpr h).trans ?_
  rw [mul_assoc (k : ℝ), exp_nat_mul, exp_nat_mul, exp_log (by positivity)]
  simp

theorem cause_tail (J K : Finset (Fin k))
    (hsmall : n * price k u + m * price k u < 2 * (k : ℝ) - J.card - K.card - 2 * e) :
    prob (Cause u d n m J K) ≤ exp (-e * info u + overhead k u d / 2) := by
  have hq : 0 < (Fintype.card (Option Rule) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := cause_sq u d n m J K
  rw [table_count, table_count, alpha_count, alpha_count] at hh
  have hb := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (plan_count k u d) 3)
    (show 0 ≤ exp (J.card * info u) * exp (K.card * info u) *
      exp ((n * price k u) * info u + log (alpha k u)) *
      exp ((m * price k u) * info u + log (alpha k u)) by positivity)) hq.le)
  have hs := hh.trans hb
  rw [prob_card, show (Fintype.card (Tables k (Bits u)) : ℝ) = exp (k * info u) by
    simpa [Tables, Bits] using table_count k u, div_le_iff₀ (exp_pos _)]
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  rw [← exp_log hq, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add,
    ← exp_add, ← exp_nat_mul, exp_le_exp]
  unfold overhead
  push_cast
  linarith [mul_lt_mul_of_pos_right hsmall (info_pos u)]

def buckets (k L : ℕ) : ℝ := ((L : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ k) ^ 2

theorem good_tail (h : log (buckets k L) + overhead k u d / 2 ≤ (e - r) * info u) :
    prob (fun R : Tables k (Bits u) => ¬ Good d L (price k u) e R) ≤ exp (-r * info u) := by
  let I := (range (L+1) ×ˢ range (L+1)) ×ˢ (univ : Finset (Finset (Fin k) × Finset (Fin k)))
  let bad (p : (ℕ × ℕ) × Finset (Fin k) × Finset (Fin k)) (R : Tables k (Bits u)) :=
    p.1.1 * price k u + p.1.2 * price k u < 2 * (k : ℝ) - p.2.1.card - p.2.2.card - 2 * e ∧
    Cause u d p.1.1 p.1.2 p.2.1 p.2.2 R
  have hb (p) (_ : p ∈ I) : prob (bad p) ≤ exp (-e * info u + overhead k u d / 2) := by
    by_cases hs : p.1.1 * price k u + p.1.2 * price k u <
        2 * (k : ℝ) - p.2.1.card - p.2.2.card - 2 * e
    · exact (prob_mono fun _ h' => h'.2).trans (cause_tail p.2.1 p.2.2 hs)
    · have he : bad p = fun _ => False := funext fun _ => propext (by simp [bad, hs])
      rw [he]; simp [prob, expUnif, (exp_pos _).le]
  refine le_trans (prob_mono ?_) ((prob_union I bad _ hb).trans ?_)
  · intro R hR
    unfold Good at hR
    push Not at hR
    obtain ⟨n, hn, m, hm, J, K, A, B, f, ha, hb, pa, pb, pc, hs⟩ := hR
    exact ⟨((n,m),J,K), by simp [I]; omega, hs, A, B, f, ha, hb, pa, pb, pc⟩
  · have hi : (I.card : ℝ) = buckets k L := by simp [I, buckets, sq]
    rw [hi, ← exp_log (show 0 < buckets k L by unfold buckets; positivity), ← exp_add, exp_le_exp]
    linarith

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.good_tail

module

public import Theorem7Statement
public import SketchEntropy

/-!
# Theorem 7, entropy: from the per-total bound to the entropy bound

Paper, "Entropy and sharpness": `r ≤ ∑_w min(p_w, K₀)` and
`H(w) ≥ (r - K₀)/(1 - K₀) log(1/K₀)`.

* `selCorr_le_sum_term`: the selected correlation is at most the sum over the
  totals of the per-total quantities.
* `msgEntropy_ge_of_term_le`: if every per-total quantity is at most
  `min (p_w, K₀)` then `(r - K₀)/(1 - K₀) log₂(1/K₀) ≤ H(w)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {b B d : ℕ} {G : Type*} [AddCommGroup G]

/-- The set of totals that occur. -/
def totals (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) : Finset G :=
  (univ : Finset (LookupInput b B)).image fun x => u x.2 + v x.1

theorem mem_totals (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) (x : LookupInput b B) :
    u x.2 + v x.1 ∈ totals u v :=
  mem_image_of_mem (fun x : LookupInput b B => u x.2 + v x.1) (mem_univ x)

theorem sum_indicator_totals (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (x : LookupInput b B) (c : G → ℝ) :
    ∑ w ∈ totals u v, (if u x.2 + v x.1 = w then 1 else 0) * c w = c (u x.2 + v x.1) := by
  have h : ∀ w ∈ totals u v, (if u x.2 + v x.1 = w then (1 : ℝ) else 0) * c w =
      if u x.2 + v x.1 = w then c w else 0 := fun w _ => by split_ifs <;> simp
  rw [sum_congr rfl h, sum_ite_eq]
  exact ite_eq_left_of_eq_true _ _ (eq_true (mem_totals u v x))

theorem sum_prob (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) :
    ∑ w ∈ totals u v, prob u v w = 1 := by
  unfold prob
  rw [← expect_sum_comm]
  have h (x : LookupInput b B) :
      ∑ w ∈ totals u v, (if u x.2 + v x.1 = w then (1 : ℝ) else 0) = 1 := by
    have := sum_indicator_totals u v x (fun _ => 1)
    simpa using this
  simp only [h, Fintype.expect_const]

theorem prob_nonneg (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) (w : G) :
    0 ≤ prob u v w :=
  expect_nonneg fun x _ => by split_ifs <;> norm_num

/-- `r ≤ ∑_w |E[1[u(X)+v(Y)=w] C_w F]|`. -/
theorem selCorr_le_sum_term (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (Cf : G → Circuit b B d) :
    selCorr u v Cf ≤ ∑ w ∈ totals u v, term u v (Cf w) w := by
  unfold selCorr term
  have h (x : LookupInput b B) :
      tableSign ((Cf (u x.2 + v x.1)).eval x) * ∏ i, tableSign (x.1 (x.2 i)) =
        ∑ w ∈ totals u v, (if u x.2 + v x.1 = w then 1 else 0) *
          (tableSign ((Cf w).eval x) * ∏ i, tableSign (x.1 (x.2 i))) :=
    (sum_indicator_totals u v x
      (fun w => tableSign ((Cf w).eval x) * ∏ i, tableSign (x.1 (x.2 i)))).symm
  simp only [h]
  rw [expect_sum_comm]
  exact abs_sum_le_sum_abs _ _

/-- **Entropy from the per-total bound.** -/
theorem msgEntropy_ge_of_term_le (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G)
    (Cf : G → Circuit b B d) {K₀ : ℝ} (hK0 : 0 < K₀) (hK1 : K₀ < 1)
    (h : ∀ w, term u v (Cf w) w ≤ min (prob u v w) K₀) :
    (selCorr u v Cf - K₀) / (1 - K₀) * Real.logb 2 (1 / K₀) ≤ msgEntropy u v := by
  let p : {w // w ∈ totals u v} → ℝ := fun w => prob u v w.1
  have hp : ∀ w, 0 ≤ p w := fun w => prob_nonneg u v w.1
  have hsum : ∑ w, p w = 1 := by
    rw [sum_coe_sort (totals u v) (prob u v)]
    exact sum_prob u v
  have hr : selCorr u v Cf ≤ ∑ w, min (p w) K₀ := by
    refine (selCorr_le_sum_term u v Cf).trans ?_
    rw [sum_coe_sort (totals u v) (fun w => min (prob u v w) K₀)]
    exact sum_le_sum fun w _ => h w
  have key := shannonEntropy_ge_of_corr_le p hp hsum hK0 hK1 hr
  have he : shannonEntropy p = msgEntropy u v := by
    unfold shannonEntropy msgEntropy
    exact sum_coe_sort (totals u v) (fun w => -(prob u v w) * Real.logb 2 (prob u v w))
  rw [he] at key
  exact key

end Thm7

end

end SelectiveLookup

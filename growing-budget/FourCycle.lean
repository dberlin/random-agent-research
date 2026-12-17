module

public import Deadlines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

section Trace
variable {X Y : Type} [Fintype X] [Fintype Y]

def gram (M : X → Y → ℝ) (p : X × X) := ∑ y, M p.1 y * M p.2 y

def trace4 (M : X → Y → ℝ) := ∑ p, (gram M p)^2

lemma trace4_nonneg (M : X → Y → ℝ) : 0 ≤ trace4 M :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Testing the fourth trace moment against a monochromatic product.
This avoids introducing a spectral norm or a singular value decomposition. -/
theorem trace4_rectangle (M : X → Y → ℝ) (U : Finset X) (V : Finset Y)
    (h : ∀ x ∈ U, ∀ y ∈ V, M x y = 1) :
    ((U.card : ℝ) * V.card)^2 ≤ trace4 M := by
  have iden : ∑ p ∈ U ×ˢ U, gram M p = ∑ y, (∑ x ∈ U, M x y)^2 := by
    unfold gram
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sq, sum_product, sum_mul]
    exact sum_congr rfl (fun x _ => (mul_sum U (fun i => M i y) (M x y)).symm)
  have lo : (V.card : ℝ) * (U.card:ℝ)^2 ≤ ∑ p ∈ U ×ˢ U, gram M p := by
    rw [iden]
    have sub := sum_le_sum_of_subset_of_nonneg (subset_univ V)
      (f := fun y => (∑ x ∈ U, M x y)^2) (fun _ _ _ => sq_nonneg _)
    refine le_trans (le_of_eq ?_) sub
    have e (y) (hy : y ∈ V) : ∑ x ∈ U, M x y = (U.card:ℝ) := by
      rw [sum_congr rfl (fun x hx => h x hx y hy)]; simp
    rw [sum_congr rfl (fun y hy => congrArg (fun t : ℝ => t^2) (e y hy))]
    simp
  have cs := sum_mul_sq_le_sq_mul_sq (U ×ˢ U) (fun _ => (1:ℝ)) (gram M)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul] at cs
  have up := sum_le_sum_of_subset_of_nonneg (subset_univ (U ×ˢ U))
    (f := fun p => (gram M p)^2) (fun _ _ _ => sq_nonneg _)
  by_cases he : U.card = 0
  · simpa [he] using trace4_nonneg M
  have hu : 0 < (U.card:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  calc
    _ = ((V.card : ℝ) * (U.card:ℝ)^2)^2 := by ring
    _ ≤ (∑ p ∈ U ×ˢ U, gram M p)^2 := by gcongr
    _ ≤ _ := by rw [sq (U.card:ℝ)]; exact cs.trans (mul_le_mul_of_nonneg_left up (by positivity))
end Trace

abbrev Bits {m : ℕ} (A : Finset (Fin m)) := A → Bool

def box {m : ℕ} (A B : Finset (Fin m)) (z : Input m) (u : Bits A) (v : Bits B) : Input m :=
  fun i => if a : i ∈ A then u ⟨i,a⟩ else if b : i ∈ B then v ⟨i,b⟩ else z i

/-- Negative of the centered divisibility test, so forbidden primes give +1. -/
def centered (Q : Finset ℕ) (n : ℕ) : ℝ :=
  1 - (∑ q ∈ Q, if q ∣ n then (q:ℝ) else 0) / Q.card

def lifted {m : ℕ} (A B : Finset (Fin m)) (z : Input m) (Q : Finset ℕ)
    (t : ℕ) (u : Fin t → Bits A) (v : Bits B) :=
  ∏ i, centered Q (value (box A B z (u i) v))

/-- Finite arithmetic step: any product accepted by the deadline yields a
large lifted four-cycle count for *every* bin of forbidden primes. -/
theorem lifted_lower_bound {m N T : ℕ} {P : Program m N} (hs : P.Sound T)
    {A B : Finset (Fin m)} {z : Input m} (U : Finset (Bits A)) (V : Finset (Bits B))
    (acc : ∀ u ∈ U, ∀ v ∈ V, P.Accept T (box A B z u v))
    (Q : Finset ℕ) (hq : ∀ q ∈ Q, q.Prime ∧ q ≤ 2^((m+1)/6)) (t : ℕ) :
    ((U.card:ℝ)^t * V.card)^2 ≤ trace4 (lifted A B z Q t) := by
  let rows := Fintype.piFinset (fun _ : Fin t => U)
  have hr : (rows.card:ℝ) = (U.card:ℝ)^t := by simp [rows]
  rw [← hr]
  apply trace4_rectangle _ rows V
  intro u hu v hv
  apply prod_eq_one
  intro i _
  have hit := acc (u i) (Fintype.mem_piFinset.mp hu i) v hv
  have hz (q : ℕ) (h : q ∈ Q) : ¬ q ∣ value (box A B z (u i) v) :=
    hs _ hit q (hq q h).1 (hq q h).2
  unfold centered
  rw [sum_eq_zero (fun q h => ite_eq_right (hz q h)), zero_div, sub_zero]

#print axioms trace4_rectangle
#print axioms lifted_lower_bound
end GrowingBudget

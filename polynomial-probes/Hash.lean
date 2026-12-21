module

public import Model
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace Probes
noncomputable section
open Finset Polynomial
open scoped Classical BigOperators

variable {n : ℕ} {K : Type} [Field K]

private def poly (K : Type) [Field K] (x : Addr n) : K[X] :=
  ∑ i : Fin n, if x i then X ^ i.val else 0

private theorem at_coeff (x : Addr n) (i : Fin n) :
    (poly K x).coeff i.val = if x i then 1 else 0 := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · split <;> simp [coeff_X_pow]
  · intro j _ h
    have hne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    split <;> simp [coeff_X_pow, hne]
  · simp

private theorem deg (x : Addr n) : (poly K x).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  split
  · rw [natDegree_X_pow]; exact i.isLt.le
  · simp

private theorem at_eval (t : K) (x : Addr n) : (poly K x).eval t = evalAddr t x := by
  rw [poly, eval_finsetSum, evalAddr]
  exact sum_congr rfl fun i _ => by split <;> simp

/-- Distinct addresses give distinct coefficient vectors, even in characteristic two. -/
theorem collision {B n : ℕ} (hB : 4 ≤ B) (hn : n ≤ B) {K : Type} [Field K] [Fintype K]
    (hk : Fintype.card K = B^10) {x y : Addr n} (hxy : x ≠ y) :
    (𝔼 t : K, if evalAddr t x = evalAddr t y then (1:ℝ) else 0) ≤ 1 / (B : ℝ)^9 := by
  have hne : poly K x - poly K y ≠ 0 := by
    intro h
    apply hxy
    funext i
    have he := congrArg (fun p : K[X] => p.coeff i.val) (sub_eq_zero.mp h)
    rw [at_coeff, at_coeff] at he
    cases hx : x i <;> cases hy : y i <;> first | rfl | simp [hx, hy] at he
  have hsub : (univ.filter fun t : K => evalAddr t x = evalAddr t y) ⊆
      (poly K x - poly K y).roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, at_eval, at_eval]
    exact sub_eq_zero.mpr (mem_filter.mp ht).2
  have hcount := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (deg x) (deg y)))))
  rw [expect_eq_sum_div_card, sum_boole, card_univ, hk, Nat.cast_pow]
  have hb : 0 < (B : ℝ) := by positivity
  calc
    _ ≤ (B : ℝ) / (B : ℝ)^10 := by gcongr; exact hcount.trans hn
    _ = _ := by field_simp

end
end Probes

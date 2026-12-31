module

public import ToeplitzMoments

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open Finset
open scoped Classical
variable {m : ℕ} {J : Type}

lemma probability (a : J ↪ Word m) (j : Fin m) (T : Finset J)
    (lo : 1/4 ≤ T.card*rate j.val) (hi : T.card*rate j.val ≤ 1/2) :
    1/8 ≤ ∑ r, if (hits T (choose a j r)).card = 1 then charge r else 0 := by
  refine isolate charge (fun r => (hits T (choose a j r)).card) _ nonnegative lo hi ?_ ?_
  · simp only [count,Finset.mul_sum]
    rw [sum_comm]
    simp only [first,sum_const,nsmul_eq_mul]
  · simp only [factorial,Finset.mul_sum]
    rw [sum_comm,mul_pow]
    calc
      _ ≤ ∑ _i ∈ T, (T.card:ℝ)*rate j.val^2 := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        refine le_trans (b:=∑ _k ∈ T.erase i, rate j.val^2) (sum_le_sum fun k hk => ?_) ?_
        · rw [second a j (Ne.symm (mem_erase.mp hk).1)]
        · rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) (sq_nonneg _)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

def average (q : Fin m → Random m → ℝ) := (∑ j, ∑ r, charge r*q j r)/m

lemma average_le (hm : 0 < m) {q : Fin m → Random m → ℝ} (h : ∀ j r, q j r ≤ 1) :
    average q ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hm : (0:ℝ) < m)).mpr
  refine le_trans (b:=∑ _j : Fin m, (1:ℝ)) (sum_le_sum ?_) (by simp)
  exact fun j _ => (sum_le_sum fun r _ => mul_le_of_le_one_right (nonnegative r) (h j r)).trans_eq (mass m)

lemma average_ge [Fintype J] (a : J ↪ Word m) (hm : m = levels (Fintype.card J))
    (T : Finset J) (ht : T.Nonempty) {q : Fin m → Random m → ℝ} (pos : ∀ j r, 0 ≤ q j r)
    (single : ∀ j r, (hits T (choose a j r)).card = 1 → 1/9 ≤ q j r) :
    1/(72*m) ≤ average q := by
  obtain ⟨j,hj,hlo,hhi⟩ := choose_scale (card_pos.mpr ht) (card_le_univ T)
  let k : Fin m := ⟨j,by rw [hm]; exact mem_range.mp hj⟩
  have h := probability a k T hlo hhi
  rw [← div_div,average]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ r, charge r*q i r)
    (fun i _ => sum_nonneg fun r _ => mul_nonneg (nonnegative r) (pos i r)) (mem_univ k))
  refine le_trans (b:=(∑ r, if (hits T (choose a k r)).card = 1 then charge r else 0)*(1/9))
    (by linarith only [h]) ?_
  rw [sum_mul]
  apply sum_le_sum
  intro r _
  split
  · exact mul_le_mul_of_nonneg_left (single k r (by assumption)) (nonnegative r)
  · rw [zero_mul]; exact mul_nonneg (nonnegative r) (pos k r)

end PartialComposition.Isolation.Toeplitz

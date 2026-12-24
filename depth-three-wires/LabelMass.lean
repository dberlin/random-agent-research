import WeightedIP

namespace DepthThree
open Finset

/-- Weighted inversion on the original samples, before taking the image of the label map. -/
theorem walsh_atom {k a : ℕ} {ι : Type*} [Fintype ι] (f : ι → Fin k → Bool) (w : ι → ℕ)
    (large : ∀ S : Finset (Fin k), a < S.card →
      |∑ x, (w x : ℤ) * chi S (f x)| * 2 ^ k ≤ ↑(∑ x, w x)) (z : Fin k → Bool) :
    2 ^ k * (∑ x, if f x = z then w x else 0) ≤ (smallSets k a + 1) * ∑ x, w x := by
  classical
  let M : ℤ := ↑(∑ x, w x)
  let T := fun S => ∑ x, (w x : ℤ) * chi S (f x)
  have inv : (2 : ℤ) ^ k * (∑ x, if f x = z then (w x : ℤ) else 0) =
      ∑ S, T S * chi S z := by
    simp only [T, sum_mul, mul_assoc]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, sum_chi_mul_chi]
    split <;> ring
  have term (S : Finset (Fin k)) : (T S * chi S z) * 2 ^ k ≤
      (if S.card ≤ a then M * 2 ^ k else 0) + M := by
    have base : T S * chi S z ≤ |T S| := by
      simpa only [abs_mul, abs_chi, mul_one] using le_abs_self (T S * chi S z)
    refine (mul_le_mul_of_nonneg_right base (by positivity : (0 : ℤ) ≤ 2 ^ k)).trans ?_
    split
    · have triv : |T S| ≤ M := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        simp [M, abs_mul, abs_chi]
      exact (mul_le_mul_of_nonneg_right triv (by positivity)).trans
        (le_add_of_nonneg_right (Int.natCast_nonneg _))
    · rw [zero_add]; exact large S (by omega)
  have cap := sum_le_sum (s := univ) fun S _ => term S
  rw [← sum_mul, sum_add_distrib, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, ← inv] at cap
  have count : (univ : Finset (Finset (Fin k))).card = 2 ^ k := by simp
  rw [count] at cap
  change _ ≤ (smallSets k a : ℤ) * (M * 2 ^ k) + ↑(2 ^ k : ℕ) * M at cap
  push_cast at cap
  have result := le_of_mul_le_mul_right (cap.trans_eq (show _ =
    ((smallSets k a : ℤ) + 1) * M * 2 ^ k by ring)) (by positivity : (0 : ℤ) < 2 ^ k)
  unfold M at result
  exact_mod_cast result

/-- A joint test can discard samples, but cannot increase the mass of a fixed label.
The input weights count physical witnesses, not just distinct child labels. -/
theorem weighted_label_atom {k q a U V : ℕ}
    (u v : (Fin k → Fin q → Bool) → ℕ) (hu : ∀ x, u x ≤ U) (hv : ∀ y, v y ≤ V)
    (budget : 2 ^ (2 * (k * q) + 2 * k) * U * V ≤
      2 ^ ((a + 1) * q) * (∑ x, u x) * (∑ y, v y))
    (keep : (Fin k → Fin q → Bool) → (Fin k → Fin q → Bool) → ℕ)
    (hkeep : ∀ x y, keep x y ≤ u x * v y) (z : Fin k → Bool) :
    2 ^ k * (∑ x, ∑ y, if label x y = z then keep x y else 0) ≤
      (smallSets k a + 1) * (∑ x, u x) * ∑ y, v y := by
  classical
  let A := ∑ x, u x
  let B := ∑ y, v y
  have high (S : Finset (Fin k)) (hs : a < S.card) :
      |∑ x, ∑ y, (u x : ℤ) * v y * chi S (label x y)| * 2 ^ k ≤ (A : ℤ) * B := by
    let C := ∑ x, ∑ y, (u x : ℤ) * v y * chi S (label x y)
    have b : (2 : ℤ) ^ (2 * (k * q) + 2 * k) * U * V ≤ 2 ^ (S.card * q) * A * B := by
      exact_mod_cast (budget.trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right A
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right q hs)))))
    have h : (|C| * 2 ^ k) ^ 2 ≤ ((A : ℤ) * B) ^ 2 := by
      apply le_of_mul_le_mul_left _ (by positivity : (0 : ℤ) < 2 ^ (S.card * q))
      rw [mul_pow, sq_abs, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (weighted_lindsey S u v hu hv rfl rfl)
        (by positivity : (0 : ℤ) ≤ (2 ^ k) ^ 2)).trans ?_
      calc
        _ = ((2 : ℤ) ^ (2 * (k * q) + 2 * k) * U * V) * A * B := by
          rw [pow_add, Nat.mul_comm 2 (k * q), Nat.mul_comm 2 k, pow_mul, pow_mul]
          unfold A B
          ring
        _ ≤ (2 ^ (S.card * q) * A * B) * A * B := by gcongr
        _ = _ := by ring
    simpa only [abs_mul, abs_abs, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ k)] using
      abs_le_of_sq_le_sq h (by positivity)
  have bound := walsh_atom (a := a) (fun p => label p.1 p.2)
    (fun p : (Fin k → Fin q → Bool) × (Fin k → Fin q → Bool) => u p.1 * v p.2)
    (by
      intro S hs
      simp only [Fintype.sum_prod_type, Nat.cast_mul, ← mul_sum, ← sum_mul]
      exact high S hs) z
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at bound
  simp only [← mul_sum, ← sum_mul] at bound
  rw [mul_assoc]
  refine le_trans ?_ bound
  apply Nat.mul_le_mul_left
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · exact hkeep x y
  · exact le_rfl

#print axioms walsh_atom
#print axioms weighted_label_atom
end DepthThree

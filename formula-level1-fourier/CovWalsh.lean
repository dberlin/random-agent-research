module

public import CovThreshold

/-! Walsh characters. We defer the normalization until the final step, using
orthogonality to compute the energy of one derivative of the symmetric sum. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Function
open scoped BigOperators
noncomputable section
variable {n j : ℕ} {C : ℝ}

def chi (A : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ A, sign (x i)

def walsh (f : Cube n → Bool) (A : Finset (Fin n)) : ℝ := 𝔼 x, val f x * chi A x

def poly (j : ℕ) (x : Cube n) : ℝ := ∑ A ∈ univ.powersetCard j, chi A x

theorem poly_sym (j : ℕ) : Symmetric (poly (n := n) j) := by
  intro i k x
  apply sum_equiv (Equiv.swap i k).finsetCongr
  · intro A; simp [mem_powersetCard, Equiv.finsetCongr_apply]
  · intro A _; simp [Equiv.finsetCongr_apply, chi, prod_map, swap]

private theorem chi_out (x : Cube n) {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) :
    chi A (flip i x) = chi A x := by
  apply prod_congr rfl
  intro k hk
  simp [flip, show k ≠ i from fun h => hi (h ▸ hk)]

private theorem chi_in (x : Cube n) {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) :
    chi A (flip i x) = -chi A x := by
  have e (y : Cube n) : chi A y = sign (y i) * chi (A.erase i) y :=
    (mul_prod_erase _ (fun k => sign (y k)) hi).symm
  rw [e, e x, sign_flip, chi_out _ (notMem_erase _ _), neg_mul]

theorem poly_mean (hj : 0 < j) : (𝔼 x : Cube n, poly j x) = 0 := by
  unfold poly
  rw [expect_sum_comm]
  apply sum_eq_zero
  intro A hA
  obtain ⟨i,hi⟩ := card_pos.mp (hj.trans_eq (mem_powersetCard.mp hA).2.symm)
  exact odd_mean _ i (fun x => chi_in x hi)

private theorem chi_pair (A B : Finset (Fin n)) :
    (𝔼 x, chi A x * chi B x) = if A = B then 1 else 0 := by
  split
  · subst B
    have e (x : Cube n) : chi A x * chi A x = 1 := by
      rw [← sq, chi, ← prod_pow]
      simp [sign_sq]
    simp only [e, Fintype.expect_const]
  · next hab =>
      have h : ¬ (∀ i, i ∈ A ↔ i ∈ B) := fun he => hab (Finset.ext he)
      push Not at h
      obtain ⟨i,hi⟩ := h
      apply odd_mean _ i
      intro x
      rcases hi with ⟨a,b⟩ | ⟨a,b⟩
      · rw [chi_in _ a, chi_out _ b, neg_mul]
      · rw [chi_out _ a, chi_in _ b, mul_neg]

private def slice (j : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard j).filter fun A => i ∈ A

private theorem slice_eq (j : ℕ) (i k : Fin n) : (slice j i).card = (slice j k).card := by
  apply card_equiv (Equiv.swap i k).finsetCongr
  intro A
  simp [slice, mem_powersetCard, Equiv.finsetCongr_apply, mem_map_equiv]

private theorem slice_count (j : ℕ) (i : Fin n) :
    (n : ℝ) * (slice j i).card = (j : ℝ) * n.choose j := by
  calc
    _ = ∑ k : Fin n, ∑ A ∈ univ.powersetCard j, if k ∈ A then (1 : ℝ) else 0 := by
      have e (k : Fin n) : (∑ A ∈ univ.powersetCard j, if k ∈ A then (1 : ℝ) else 0) =
          (slice j i).card := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, slice_eq j i k]; rfl
      simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ _A ∈ (univ.powersetCard j : Finset (Finset (Fin n))), (j : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter]
      simp [(mem_powersetCard.mp hA).2]
    _ = _ := by simp [card_powersetCard, mul_comm]

private theorem diff_sq (j : ℕ) (i : Fin n) (x : Cube n) :
    diff (poly j) i x ^ 2 = (∑ A ∈ slice j i, chi A x) ^ 2 := by
  have e : (poly j x - poly j (flip i x)) / 2 = ∑ A ∈ slice j i, chi A x := by
    unfold poly slice
    rw [← sum_sub_distrib, sum_div, sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : i ∈ A
    · rw [chi_in _ h]; simp only [h, ite_true]; ring
    · rw [chi_out _ h]; simp [h]
  rw [← e]
  have self := update_eq_self i x
  unfold diff flip
  cases hx : x i <;> rw [hx] at self <;> simp [self]
  ring

theorem derivative_energy (j : ℕ) (i : Fin n) :
    (𝔼 x, diff (poly j) i x ^ 2) = (j : ℝ) * n.choose j / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  calc
    _ = ((slice j i).card : ℝ) := by
      simp only [diff_sq]
      simp only [sq, sum_mul, mul_sum, expect_sum_comm, chi_pair]
      simp
    _ = _ := by rw [eq_div_iff hn.ne', mul_comm]; exact slice_count j i

theorem poly_envelope (j : ℕ) :
    Envelope (poly (n := n) j) (Real.sqrt ((j : ℝ) * n.choose j / n)) := by
  intro S hs
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun x => |first (pin S x (poly j)) i|, ?_, ?_⟩
  · intro x k hk; rw [symmetric_pin (poly_sym j) S x hk hi]
  · apply (first_pin_abs S (poly j) hi).trans
    have e := expect_mul_sq_le_sq_mul_sq univ (fun x => |diff (poly j) i x|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Fintype.expect_const, derivative_energy] at e
    exact Real.le_sqrt_of_sq_le e

theorem walsh_sum (f : Cube n → Bool) (hj : 0 < j) :
    covariance (val f) (poly j) = ∑ A ∈ univ.powersetCard j, walsh f A := by
  rw [covariance, poly_mean hj, mul_zero, sub_zero]
  simp only [walsh, poly, mul_sum, expect_sum_comm]

/-- Corollary 3.2, with the normalization by the square root of the binomial coefficient. -/
theorem normalized_walsh (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    (1 / Real.sqrt (n.choose j)) * |∑ A ∈ univ.powersetCard j, walsh f.eval A| ≤
      3 * C * Real.sqrt ((j : ℝ) * f.leaves / (n * ell f.leaves)) := by
  have b := covariance_bound h hc f (Real.sqrt_nonneg _) (poly_envelope j)
  rw [walsh_sum f.eval hj] at b
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1 / Real.sqrt (n.choose j))).trans_eq
  have cp : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hjn
  rw [show (j : ℝ) * n.choose j / n = j / (n : ℝ) * n.choose j by ring,
    Real.sqrt_mul (by positivity : 0 ≤ j / (n : ℝ)),
    show (j : ℝ) * f.leaves / (n * ell f.leaves) = (j / (n : ℝ)) * (f.leaves / ell f.leaves) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ j / (n : ℝ))]
  have hp := Real.sqrt_pos.mpr cp
  unfold phi ell
  field_simp

#print axioms normalized_walsh

end
end LevelOne.Cov

module

public import FEICube

/-! Isolate a frequency by repeatedly projecting onto the characters that
agree with it at a point. The first projection preserves integrality because
both values being averaged are odd. -/

@[expose] public section
namespace FEI
open Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

namespace Sparse

private theorem inversion (f : Cube n → Bool) (x : Cube n) :
    ∑ S, coeff f S * walsh x S = sign (f x) := by
  have kernel (y : Cube n) :
      ∑ S : Finset (Fin n), walsh x S * walsh y S =
        if x = y then (Fintype.card (Cube n) : ℝ) else 0 := by
    simp only [walsh, ← prod_mul_distrib]
    rw [← powerset_univ, ← prod_one_add]
    by_cases h : x = y
    · subst y
      have e (i : Fin n) : 1 + sign (x i) * sign (x i) = 2 := by cases x i <;> norm_num [sign]
      simp [e, Cube]
    rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by cases hx : x i <;> cases hy : y i <;> simp_all [sign])
  unfold coeff
  simp only [expect_mul, ← expect_sum_comm]
  calc
    _ = 𝔼 y, (if x = y then (Fintype.card (Cube n) : ℝ) else 0) * sign (f y) := by
      refine expect_congr rfl fun y _ => ?_
      rw [← kernel, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := expect_boole_mul (fun y => sign (f y)) x

private theorem unit (x : Cube n) (S : Finset (Fin n)) :
    walsh x S = 1 ∨ walsh x S = -1 := by
  have h : walsh x S * walsh x S = 1 := by
    unfold walsh
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => by cases x i <;> norm_num [sign]
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa [sq] using h)

private def shift (x y : Cube n) : Cube n := fun i => decide (x i = y i)

private theorem shift_walsh (x y : Cube n) (T : Finset (Fin n)) :
    walsh (shift x y) T = walsh x T * walsh y T := by
  unfold walsh
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by unfold shift; cases x i <;> cases y i <;> norm_num [sign]

private theorem orthogonal {S T : Finset (Fin n)} (hne : T ≠ S) :
    ∑ y : Cube n, walsh y S * walsh y T = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ S) := by
    by_contra! h
    exact hne (Finset.ext h)
  let x : Cube n := fun j => decide (j ≠ i)
  have hw (U : Finset (Fin n)) : walsh x U = if i ∈ U then -1 else 1 := by
    have he (V : Finset (Fin n)) (hv : i ∉ V) : walsh x V = 1 := by
      refine prod_eq_one fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [x, hji, sign]
    split
    next hu =>
      have d := he (U.erase i) (notMem_erase _ _)
      unfold walsh at *
      rw [← mul_prod_erase U _ hu, d]
      simp [x, sign]
    next hu => exact he U hu
  have neg : walsh x S * walsh x T = -1 := by
    rw [hw, hw]
    split <;> split <;> simp_all
  have inv : Function.Involutive (shift x) := by
    intro y
    funext j
    unfold shift
    cases x j <;> cases y j <;> decide
  have h : (∑ y : Cube n, walsh y S * walsh y T) = -∑ y : Cube n, walsh y S * walsh y T := by
    rw [← sum_neg_distrib]
    symm
    refine Fintype.sum_bijective (shift x) inv.bijective _ _ ?_
    intro y
    rw [shift_walsh, shift_walsh, mul_mul_mul_comm, neg]
    ring
  linarith

/-- The chosen character contributes one to the mean correlation; all others contribute zero. -/
private theorem halve (A : Finset (Finset (Fin n))) {S : Finset (Fin n)} (hs : S ∈ A)
    {k : ℕ} (hk : A.card ≤ 2 * k) :
    ∃ y : Cube n, (A.filter fun T => walsh y T = walsh y S).card ≤ k := by
  have hzero : ∑ y : Cube n, ∑ T ∈ A.erase S, walsh y S * walsh y T = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun _ ht => orthogonal (mem_erase.mp ht).1
  obtain ⟨y, hy⟩ : ∃ y : Cube n, ∑ T ∈ A.erase S, walsh y S * walsh y T ≤ 0 := by
    by_contra! h
    exact (sum_pos (fun y _ => h y) univ_nonempty).ne' hzero
  have hsum : ∑ T ∈ A, walsh y S * walsh y T ≤ 1 := by
    rw [← add_sum_erase _ _ hs]
    rcases unit y S with e | e <;> rw [e] at hy ⊢ <;> linarith
  have hc : 2 * ((A.filter fun T => walsh y T = walsh y S).card : ℝ) ≤ A.card + 1 := by
    calc
      _ = ∑ T ∈ A, (1 + walsh y S * walsh y T) := by
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
        refine sum_congr rfl fun T _ => ?_
        rcases unit y S with h | h <;> rcases unit y T with e | e <;> norm_num [h, e]
      _ ≤ _ := by rw [sum_add_distrib]; simp only [sum_const, nsmul_eq_mul, mul_one]; linarith
  have hc' : 2 * (A.filter fun T => walsh y T = walsh y S).card ≤ A.card + 1 := by exact_mod_cast hc
  exact ⟨y, by omega⟩

private def eval (a : Spectrum n) (A : Finset (Finset (Fin n))) (x : Cube n) : ℝ :=
  ∑ T ∈ A, a T * walsh x T

private theorem project (a : Spectrum n) (A : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (x y : Cube n) :
    2 * eval a (A.filter fun T => walsh y T = walsh y S) x =
      eval a A x + walsh y S * eval a A (shift x y) := by
  unfold eval
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [shift_walsh]
  rcases unit y S with h | h <;> rcases unit y T with e | e <;> norm_num [h, e] <;> ring

private theorem isolate (a : Spectrum n) (S : Finset (Fin n)) (g : ℕ)
    (A : Finset (Finset (Fin n))) (hs : S ∈ A) (hc : A.card ≤ 2 ^ g)
    (hi : ∀ x, ∃ z : ℤ, eval a A x = (z : ℝ)) : ∃ z : ℤ, 2 ^ g * a S = (z : ℝ) := by
  induction g generalizing A a with
  | zero =>
    have h : A = {S} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hs) (by simpa using hc)).symm
    subst A
    simpa [eval, walsh, sign] using hi (fun _ => true)
  | succ g ih =>
    rw [pow_succ, mul_comm] at hc
    obtain ⟨y, hy⟩ := halve A hs hc
    rw [pow_succ, mul_assoc]
    refine ih (fun T => 2 * a T) (A.filter fun T => walsh y T = walsh y S)
      (mem_filter.mpr ⟨hs, rfl⟩) hy ?_
    intro x
    have h := project a A S x y
    obtain ⟨u, hu⟩ := hi x
    obtain ⟨v, hv⟩ := hi (shift x y)
    rw [hu, hv] at h
    simp only [eval, mul_assoc, ← mul_sum] at h ⊢
    rcases unit y S with e | e
    · exact ⟨u + v, by simpa [e] using h⟩
    · exact ⟨u - v, by simpa [e, sub_eq_add_neg] using h⟩

end Sparse

open Sparse in
theorem sparse_granular (g : ℕ) (f : Cube n → Bool)
    (hs : (univ.filter fun S => coeff f S ≠ 0).card ≤ 2 ^ (g + 1)) :
    ∀ S, ∃ z : ℤ, (2 : ℝ) ^ g * coeff f S = (z : ℝ) := by
  intro S
  by_cases h : coeff f S = 0
  · exact ⟨0, by simp [h]⟩
  let A := univ.filter fun T => coeff f T ≠ 0
  have hm : S ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [pow_succ, mul_comm] at hs
  obtain ⟨y, hy⟩ := halve A hm hs
  refine isolate (coeff f) S g (A.filter fun T => walsh y T = walsh y S)
    (mem_filter.mpr ⟨hm, rfl⟩) hy ?_
  have he (x : Cube n) : eval (coeff f) A x = sign (f x) := by
    rw [← inversion f x]
    exact sum_subset (filter_subset _ _) fun T ht hn => by
      have hz : coeff f T = 0 := by by_contra e; exact hn (mem_filter.mpr ⟨ht, e⟩)
      rw [hz, zero_mul]
  intro x
  have hp := project (coeff f) A S x y
  rw [he, he] at hp
  have hu : walsh y S * sign (f (shift x y)) = 1 ∨ walsh y S * sign (f (shift x y)) = -1 := by
    rcases unit y S with e | e <;> cases f (shift x y) <;> norm_num [e, sign]
  rcases hu with e | e <;> rw [e] at hp <;> cases hx : f x <;> rw [hx] at hp <;>
    norm_num [sign] at hp
  · exact ⟨0, by simpa using hp⟩
  · exact ⟨1, by simpa using hp⟩
  · exact ⟨-1, by norm_num; linarith⟩
  · exact ⟨0, by simpa using hp⟩

#print axioms sparse_granular

end
end FEI

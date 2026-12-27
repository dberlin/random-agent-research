module

public import FEI

/-! Walsh normalization on the sign cube. The kernel and toggle arguments
also appear in the formula-level-one development. -/

@[expose] public section
namespace FEI
noncomputable section
open Finset
open scoped BigOperators
variable {n : ℕ}

def toggle (i : Fin n) (x : Cube n) : Cube n := fun j => if j = i then !x j else x j

@[simp] theorem toggle_twice (i : Fin n) (x : Cube n) : toggle i (toggle i x) = x := by
  funext j; by_cases h : j = i <;> simp [toggle, h]

theorem avg_toggle (i : Fin n) (f : Cube n → ℝ) :
    (𝔼 x, f (toggle i x)) = 𝔼 x, f x :=
  Fintype.expect_bijective _ (Function.Involutive.bijective (toggle_twice i)) _ _ fun _ => rfl

private theorem kernel (x y : Cube n) :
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

theorem parseval (f g : Cube n → Bool) :
    ∑ S, coeff f S * coeff g S = 𝔼 x, sign (f x) * sign (g x) := by
  simp only [coeff, Fintype.expect_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  calc
    _ = 𝔼 y, (if x = y then (Fintype.card (Cube n) : ℝ) else 0) * (sign (f x) * sign (g y)) := by
      refine expect_congr rfl fun y _ => ?_
      rw [← kernel, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := expect_boole_mul (fun y => sign (f x) * sign (g y)) x

theorem energy (f : Cube n → Bool) : ∑ S, coeff f S ^ 2 = 1 := by
  simp only [sq, parseval]
  have e (x : Cube n) : sign (f x) * sign (f x) = 1 := by cases f x <;> norm_num [sign]
  simp [e]

private theorem walsh_toggle (i : Fin n) (x : Cube n) (S : Finset (Fin n)) :
    walsh (toggle i x) S = if i ∈ S then -walsh x S else walsh x S := by
  have e : ∀ T : Finset (Fin n), i ∉ T → walsh (toggle i x) T = walsh x T := by
    intro T hi; exact prod_congr rfl fun j hj => by
      simp [toggle, show j ≠ i by rintro rfl; contradiction]
  split
  next hi =>
    have d := e (S.erase i) (notMem_erase _ _)
    have neg : sign (toggle i x i) = -sign (x i) := by simp [toggle]; cases x i <;> norm_num [sign]
    unfold walsh at *
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase S (fun j => sign (x j)) hi, d, neg, neg_mul]
  next hi => exact e S hi

theorem law (f : Cube n → Bool) : Law (spectrum f) :=
  ⟨fun _ => sq_nonneg _,energy f⟩

def diff (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
  if f x = f (toggle i x) then 0 else 1

theorem spectral_influence (f : Cube n → Bool) (i : Fin n) :
    (𝔼 x, diff f i x) = marginal (spectrum f) i := by
  let g := fun x => f (toggle i x)
  have eg (S : Finset (Fin n)) : coeff g S = if i ∈ S then -coeff f S else coeff f S := by
    unfold coeff
    rw [← avg_toggle i (fun x => sign (g x) * walsh x S)]
    by_cases h : i ∈ S <;> simp [g, walsh_toggle, h]
  have ed (x : Cube n) : diff f i x = (1 - sign (f x) * sign (g x)) / 2 := by
    unfold diff g; cases f x <;> cases f (toggle i x) <;> norm_num [sign]
  unfold marginal spectrum
  simp only [ed, ← expect_div, expect_sub_distrib, Fintype.expect_const, ← parseval]
  rw [← energy f, ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun S _ => by rw [eg]; split <;> ring

def derivative (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
  (sign (f x) - sign (f (toggle i x))) * sign (x i) / 2

def transform (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ := 𝔼 x, g x * walsh x S

theorem derivative_coeff (f : Cube n → Bool) (i : Fin n) {S : Finset (Fin n)} (hi : i ∈ S) :
    transform (derivative f i) (S.erase i) = coeff f S := by
  have he (x : Cube n) : derivative f i x * walsh x (S.erase i) =
      (sign (f x) * walsh x S - sign (f (toggle i x)) * walsh x S) / 2 := by
    unfold derivative walsh
    rw [← mul_prod_erase S (fun j => sign (x j)) hi]
    ring
  have ht : (𝔼 x, sign (f (toggle i x)) * walsh x S) = -coeff f S := by
    rw [← avg_toggle i (fun x => sign (f (toggle i x)) * walsh x S)]
    simp [walsh_toggle,hi,coeff]
  unfold transform
  simp only [he,← expect_div,expect_sub_distrib,ht]
  unfold coeff
  ring

theorem derivative_pow (f : Cube n → Bool) (i : Fin n) {q : ℝ} (hq : 0 < q) :
    (𝔼 x, |derivative f i x| ^ q) = marginal (spectrum f) i := by
  rw [← spectral_influence]
  refine expect_congr rfl fun x _ => ?_
  unfold derivative diff
  cases f x <;> cases f (toggle i x) <;> cases x i <;> norm_num [sign, Real.zero_rpow hq.ne']

end
end FEI

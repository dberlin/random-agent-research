module

public import Move

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I : Type*} [DecidableEq I]

theorem subsets (U S : Finset I) (a : ℝ) :
    (∑ T ∈ U.powerset, if T ⊆ S then a ^ T.card else 0) = (1+a) ^ (U ∩ S).card := by
  have he : U.powerset.filter (· ⊆ S) = (U ∩ S).powerset := by
    ext T; simp [subset_inter_iff]
  rw [← sum_filter, he]
  simpa using (prod_one_add (f := fun _ : I => a) (U ∩ S)).symm

theorem contain (U : Finset I) (q c : ℝ) [Fintype I] :
    splitAvg univ q (fun V => if U ⊆ V then c else 0) = q ^ U.card * c := by
  simp_rw [← inter_eq_left]
  rw [split_inter (subset_univ U) q (fun B => if B = U then c else 0)]
  simp [splitAvg, mul_ite]

variable [Fintype I] {ν : Finset I → ℝ} {π : I → ℝ} {p : ℝ}

/-- Joint upper inclusion probabilities; no product or exchangeability assumption. -/
structure Law (ν : Finset I → ℝ) (π : I → ℝ) (p : ℝ) : Prop where
  nonneg : ∀ U, 0 ≤ ν U
  total : ∑ U, ν U = 1
  site : ∀ i, 0 ≤ π i ∧ π i ≤ p
  bound : 0 ≤ p
  inclusion : ∀ T, (∑ U, if T ⊆ U then ν U else 0) ≤ ∏ i ∈ T, π i

theorem Law.single (h : Law ν π p) (i : I) :
    (∑ U, if i ∈ U then ν U else 0) ≤ π i := by simpa using h.inclusion {i}

theorem Law.first (h : Law ν π p) : (∑ U, ν U * U.card) ≤ ∑ i, π i := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => h.single i)
  rw [sum_comm (s := univ) (t := univ) (f := fun i U => if i ∈ U then ν U else 0)]
  simp [mul_comm]

theorem Law.second (h : Law ν π p) :
    (∑ U, ν U * (U.card : ℝ)^2) ≤ (∑ i, π i) + (∑ i, π i)^2 := by
  have pair (i j : I) : (∑ U, if i ∈ U then (if j ∈ U then ν U else 0) else 0) ≤
      (if j = i then π i else 0) + π i * π j := by
    by_cases he : j = i
    · subst j
      have hs (U : Finset I) : (if i ∈ U then (if i ∈ U then ν U else 0) else 0) =
          (if i ∈ U then ν U else 0) := by split <;> simp_all
      simpa only [hs, ite_true] using (h.single i).trans (le_add_of_nonneg_right (mul_self_nonneg (π i)))
    simpa only [ite_eq_right he, zero_add, prod_insert (show i ∉ ({j} : Finset I) by simp [Ne.symm he]),
      prod_singleton, insert_subset_iff, singleton_subset_iff, ite_and] using h.inclusion {i,j}
  have hu := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pair i j
  conv_lhs at hu => arg 2; ext i; rw [sum_comm]
  rw [sum_comm] at hu
  simpa [← sum_filter, sum_add_distrib, ← mul_sum, ← sum_mul, sq, mul_assoc, mul_comm, mul_left_comm] using hu

/-- Expansion against a fixed first mask uses the joint bound on the second. -/
theorem Law.overlap (h : Law ν π p) (U : Finset I) {z : ℝ} (hz : 0 ≤ z) :
    (∑ B, ν B * ((1+z) ^ (U ∩ B).card - 1)) ≤ (1+z*p) ^ U.card - 1 := by
  simp only [mul_sub, mul_one, sum_sub_distrib, h.total]
  refine sub_le_sub ?_ le_rfl
  simp_rw [← subsets, mul_sum]
  rw [sum_comm, ← show (∑ T ∈ U.powerset, if T ⊆ U then (z*p) ^ T.card else 0) =
    (1+z*p) ^ U.card by simpa using subsets U U (z*p)]
  apply sum_le_sum
  intro T hT
  rw [ite_eq_left (mem_powerset.mp hT), mul_pow]
  have hi := (h.inclusion T).trans (show (∏ i ∈ T, π i) ≤ p ^ T.card by
    simpa using prod_le_prod₀ (s := T) (fun i _ => (h.site i).1) (fun i _ => (h.site i).2))
  rw [mul_comm (z ^ T.card)]
  simpa only [sum_mul, ite_mul, mul_ite, mul_zero, zero_mul] using
    mul_le_mul_of_nonneg_right hi (pow_nonneg hz T.card)

end AllJump
#check AllJump.Law.overlap
#print axioms AllJump.Law.second
#print axioms AllJump.Law.overlap

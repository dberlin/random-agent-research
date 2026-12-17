module
public import PrimePeriods
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open LeastPrimeBitBounds Finset

def mass (a : Finset ℕ) := ∏ p ∈ a, (1:ℝ)/(p-1)

variable {U a d : Finset ℕ} {p : ℕ}

theorem coprime_product (hU : ∀ q ∈ U, Nat.Prime q) (hp : p.Prime) (he : p ∉ U) :
    p.Coprime (∏ q ∈ U, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes hp (hU q hq)).mpr (fun e => he (e.symm ▸ hq))

theorem independent_product (hU : ∀ q ∈ U, Nat.Prime q) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p, Period p (f p)) :
    avg (∏ p ∈ U, p) (fun n => ∏ p ∈ U, f p n) = ∏ p ∈ U, avg p (f p) := by
  induction U using Finset.induction_on with
  | empty => simp [avg]
  | @insert p U he ih =>
    have hu : ∀ q ∈ U, Nat.Prime q := fun q hq => hU q (mem_insert_of_mem hq)
    have hp := hU p (mem_insert_self _ _)
    have hper : Period (∏ q ∈ U, q) (fun n => ∏ q ∈ U, f q n) := by
      intro x y eq
      exact prod_congr rfl fun q hq => (hf q).mono (dvd_prod_of_mem id hq) eq
    simp only [prod_insert he]
    rw [avg_mul hp.pos (prod_pos fun q hq => (hu q hq).pos)
      (coprime_product hu hp he) (hf p) hper,ih hu]

theorem local_mean (hp : p.Prime) : avg p (basis p) = 0 ∧
    avg p (fun n => basis p n * basis p n) = 1 / ((p:ℝ)-1) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hz : (p:ℝ)-1 ≠ 0 := by linarith
  have hs : (∑ n ∈ range p, hit p n) = 1 := by
    exact (div_left_inj' (by positivity : (p:ℝ) ≠ 0)).mp (avg_hit hp.pos)
  have e (n) : basis p n * basis p n =
      (1 + ((p:ℝ)^2-2*p)*hit p n) / ((p:ℝ)-1)^2 := by
    unfold basis hit
    split <;> field_simp <;> ring
  constructor
  · simp only [avg,basis,← sum_div,sum_sub_distrib,← mul_sum,hs,sum_const,card_range,
      nsmul_eq_mul,mul_one,sub_self,zero_div]
  · simp only [avg,e,← sum_div,sum_add_distrib,← mul_sum,hs,sum_const,card_range,
      nsmul_eq_mul,mul_one]
    field_simp
    ring

private def entry (a : Finset ℕ) (p n : ℕ) := if p ∈ a then basis p n else 1

private theorem fill (ha : a ⊆ U) (n : ℕ) :
    (∏ p ∈ U, entry a p n) = ∏ p ∈ a, basis p n := by
  unfold entry
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]

theorem orthogonal (hU : ∀ p ∈ U, Nat.Prime p) (ha : a ⊆ U) (hd : d ⊆ U) :
    avg (∏ p ∈ U, p) (fun n => (∏ p ∈ a, basis p n) * ∏ p ∈ d, basis p n) =
      if d = a then mass a else 0 := by
  let f := fun p n => entry a p n * entry d p n
  have he (p : ℕ) : Period p (f p) := by
    intro x y eq
    simp only [f,entry,period_basis p eq]
  simp_rw [← fill ha,← fill hd,← prod_mul_distrib]
  rw [independent_product hU f he]
  split
  next e =>
    subst d
    have H (p) (hp : p ∈ U) : avg p (f p) = if p ∈ a then (1:ℝ)/(p-1) else 1 := by
      by_cases h : p ∈ a
      · simpa [f,entry,h] using (local_mean (hU p hp)).2
      · simpa [f,entry,h] using avg_const (hU p hp).pos 1
    rw [prod_congr rfl H,← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]
    rfl
  next e =>
    by_contra hn
    apply e
    ext p
    constructor
    · intro h
      by_contra k
      apply hn
      apply prod_eq_zero (hd h)
      simpa [f,entry,h,k] using (local_mean (hU p (hd h))).1
    · intro h
      by_contra k
      apply hn
      apply prod_eq_zero (ha h)
      simpa [f,entry,h,k] using (local_mean (hU p (ha h))).1

theorem avg_weight (U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p) (A : Finset (Finset ℕ))
    (ha : ∀ a ∈ A, a ⊆ U) (b : Finset ℕ → ℝ) :
    avg (∏ p ∈ U, p) (weight A b) = ∑ a ∈ A, b a ^ 2 * mass a := by
  let M := ∏ p ∈ U, p
  unfold avg weight
  simp only [sq,sum_mul_sum]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro a h
  rw [sum_comm,sum_div]
  have e (d) (hd : d ∈ A) :
      (∑ n ∈ range M, b a * (∏ p ∈ a, basis p n) * (b d * ∏ p ∈ d, basis p n)) / (M:ℝ) =
        b a * b d * (if d = a then mass a else 0) := by
    rw [← orthogonal hU (ha a h) (ha d hd),avg,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun n _ => mul_mul_mul_comm _ _ _ _
  rw [sum_congr rfl e]
  simp [mul_ite,h]


/-- Conditioning on a prime hit pairs terms differing by that prime. -/
theorem avg_weight_hit (U : Finset ℕ) (hU : ∀ p ∈ U, Nat.Prime p) (t : ℕ) (ht : t ∈ U)
    (b : Finset ℕ → ℝ) :
    avg (∏ p ∈ U, p) (fun n => hit t n * weight U.powerset b n) =
      (1:ℝ)/t * ∑ a ∈ (U.erase t).powerset, (b a-b (insert t a))^2 * mass a := by
  let V := U.erase t
  let c := fun a => b a - b (insert t a)
  have hv : ∀ q ∈ V, Nat.Prime q := fun q hq => hU q (mem_erase.mp hq).2
  have ht' : t ∉ V := notMem_erase _ _
  have sub : ∀ a ∈ V.powerset, a ⊆ V := fun a ha => mem_powerset.mp ha
  have he : (fun n => hit t n * weight U.powerset b n) =
      fun n => hit t n * weight V.powerset c n := by
    funext n
    by_cases h : t ∣ n
    · have ht1 : (1:ℝ) < t := by exact_mod_cast (hU t ht).one_lt
      have hz : basis t n = -1 := by
        rw [basis, hit,ite_eq_left h]
        field_simp
        ring
      congr 1
      unfold weight
      congr 1
      conv_lhs => rw [← insert_erase ht,sum_powerset_insert ht', ← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      rw [prod_insert (show t ∉ a from fun h => ht' (sub a ha h)),hz]
      unfold c
      ring
    · simp [hit,h]
  rw [he,← mul_prod_erase _ _ ht, avg_mul (hU t ht).pos (prod_pos fun q hq => (hv q hq).pos)
    (coprime_product hv (hU t ht) ht') (period_hit t) (period_weight V sub c),
    avg_hit (hU t ht).pos,avg_weight V hv V.powerset sub c]

#print axioms avg_weight
#print axioms avg_weight_hit
end LeastPrimeBitBounds.SieveModel

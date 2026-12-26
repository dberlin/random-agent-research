module

public import PathMoment

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

variable {I A U P X : Type*} [Fintype A]

private theorem tableSign_sq (b : Bool) : tableSign b ^ 2 = 1 := by
  cases b <;> norm_num [tableSign]

def fiberCharacter (T : Finset A) (g : A → Bool) : ℝ := ∏ a ∈ T, tableSign (g a)

/-- Orthogonality under the unconditioned fair table, including the empty character. -/
theorem fiberCharacter_orthogonal (S T : Finset A) :
    (𝔼 g, fiberCharacter S g * fiberCharacter T g) = if S = T then 1 else 0 := by
  let k (a : A) (b : Bool) := (if a ∈ S then tableSign b else 1) *
    (if a ∈ T then tableSign b else 1)
  have hk (a : A) : (∑ b, k a b) = if (a ∈ S ↔ a ∈ T) then 2 else 0 := by
    rw [Fintype.sum_bool]
    by_cases hs : a ∈ S <;> by_cases ht : a ∈ T <;> norm_num [k, hs, ht, tableSign]
  have hc (g : A → Bool) (R : Finset A) : fiberCharacter R g =
      ∏ a, if a ∈ R then tableSign (g a) else 1 := by
    rw [← prod_filter]
    simp [fiberCharacter]
  rw [expect_eq_sum_div_card]
  have hsum : (∑ g, fiberCharacter S g * fiberCharacter T g) = ∏ a, ∑ b, k a b := by
    rw [Fintype.prod_sum k]
    exact sum_congr rfl fun g _ => by rw [hc, hc, ← prod_mul_distrib]
  rw [hsum]
  simp only [hk, prod_ite_zero, mem_univ, forall_const, ← Finset.ext_iff, prod_const,
    card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  split <;> simp

/-- Parseval for a polynomial indexed by finite subsets of the address alphabet. -/
theorem fiberCharacter_parseval (c : Finset A → ℝ) :
    (𝔼 g, (∑ T, c T * fiberCharacter T g) ^ 2) = ∑ T, c T ^ 2 := by
  have expand (g : A → Bool) : (∑ T, c T * fiberCharacter T g) ^ 2 =
      ∑ S, ∑ T, c S * c T * (fiberCharacter S g * fiberCharacter T g) := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun T _ => mul_mul_mul_comm _ _ _ _
  simp only [expand, expect_sum_comm, ← mul_expect, fiberCharacter_orthogonal, mul_ite,
    mul_one, mul_zero, Fintype.sum_ite_eq, sq]

/-- Only odd multiplicities among the free rows survive, even with repeated addresses. -/
def fiberOdd (R : Finset I) (x : I → A) : Finset A :=
  univ.filter fun a => Odd (∑ i ∈ R, if x i = a then 1 else 0 : ℕ)

theorem fiberCharacter_odd (R : Finset I) (x : I → A) (g : A → Bool) :
    fiberCharacter (fiberOdd R x) g = ∏ i ∈ R, tableSign (g (x i)) := by
  have hp (b : Bool) (n : ℕ) : (if Odd n then tableSign b else 1) = tableSign b ^ n := by
    cases b
    · simp [tableSign]
    · by_cases h : Odd n
      · simp [tableSign, h, h.neg_one_pow]
      · simp [tableSign, h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
  unfold fiberCharacter fiberOdd
  rw [prod_filter]
  simp only [hp, ← prod_pow_eq_pow_sum, pow_ite, pow_one, pow_zero]
  rw [prod_comm]
  exact prod_congr rfl fun i _ => (Fintype.prod_ite_eq (x i) (fun a => tableSign (g a)))

/-- The cylinder law is uniform *before* imposing the advice test. -/
def fiberQ (C : Finset (I → A)) (R : Finset I) (U₀ : (I → A) → U) (u : U)
    (g : A → Bool) : ℝ :=
  𝔼 x ∈ C, if U₀ x = u then fiberCharacter (fiberOdd R x) g else 0

def fiberWeight (C : Finset (I → A)) (W : (I → A) → ℝ) (U₀ : (I → A) → U) (u : U) : ℝ :=
  𝔼 x ∈ C, if U₀ x = u then W x else 0

def fiberZ (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (U₀ : (I → A) → U) (u : U) (g : A → Bool) : ℝ :=
  fiberQ C R U₀ u g / Real.sqrt (fiberWeight C W U₀ u)

/-- The inverse-weight atom is not restricted to an advice value. -/
def fiberAtom (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ) (T : Finset A) : ℝ :=
  𝔼 x ∈ C, if fiberOdd R x = T then (W x)⁻¹ else 0

def fiberCoeff (C : Finset (I → A)) (R : Finset I) (U₀ : (I → A) → U) (u : U)
    (T : Finset A) : ℝ :=
  𝔼 x ∈ C, if fiberOdd R x = T then (if U₀ x = u then 1 else 0) else 0

theorem fiberQ_parseval (C : Finset (I → A)) (R : Finset I) (U₀ : (I → A) → U) (u : U) :
    (𝔼 g, fiberQ C R U₀ u g ^ 2) = ∑ T, fiberCoeff C R U₀ u T ^ 2 := by
  rw [← fiberCharacter_parseval]
  refine expect_congr rfl fun g _ => congrArg (· ^ 2) ?_
  simp only [fiberCoeff, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]

private theorem fiberExpect_sq_le (C : Finset X) {r f h : X → ℝ}
    (hf : ∀ x ∈ C, 0 ≤ f x) (hh : ∀ x ∈ C, 0 ≤ h x)
    (hr : ∀ x ∈ C, r x ^ 2 ≤ f x * h x) :
    (𝔼 x ∈ C, r x) ^ 2 ≤ (𝔼 x ∈ C, f x) * (𝔼 x ∈ C, h x) := by
  simp only [expect_eq_sum_div_card, div_pow, div_mul_div_comm, sq (C.card : ℝ)]
  exact div_le_div_of_nonneg_right (sum_sq_le_sum_mul_sum_of_sq_le_mul C hf hh hr) (by positivity)

omit [Fintype A] in
private theorem fiberWeight_nonneg (C : Finset (I → A)) (W : (I → A) → ℝ)
    (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U) : 0 ≤ fiberWeight C W U₀ u := by
  exact expect_nonneg fun x _ => ite_nonneg (hW x).le le_rfl

/-- Coefficientwise weighted Cauchy, followed by summing the disjoint odd supports.
For Theorem 8, take `K = Real.exp R.card / b ^ R.card`. -/
theorem weightedFiber_parseval_le (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U) {K : ℝ}
    (hAtom : ∀ T, fiberAtom C R W T ≤ K) :
    (𝔼 g, fiberQ C R U₀ u g ^ 2) ≤ K * fiberWeight C W U₀ u := by
  let w (T : Finset A) (x : I → A) := if fiberOdd R x = T then
    (if U₀ x = u then W x else 0) else 0
  have hw (T : Finset A) (x : I → A) : 0 ≤ w T x :=
    ite_nonneg (ite_nonneg (hW x).le le_rfl) le_rfl
  have hsum : fiberWeight C W U₀ u = ∑ T, 𝔼 x ∈ C, w T x := by
    rw [← expect_sum_comm]
    simp only [w, Fintype.sum_ite_eq, fiberWeight]
  rw [fiberQ_parseval, hsum, mul_sum]
  refine sum_le_sum fun T _ => le_trans ?_ (mul_le_mul_of_nonneg_right (hAtom T)
    (expect_nonneg fun x _ => hw T x))
  unfold fiberCoeff fiberAtom
  refine fiberExpect_sq_le C (fun x _ => ite_nonneg (inv_nonneg.mpr (hW x).le) le_rfl)
    (fun x _ => hw T x) ?_
  intro x _
  by_cases ht : fiberOdd R x = T <;> by_cases hu : U₀ x = u <;>
    simp [w, ht, hu, (hW x).ne']

/-- Division by a zero advice weight gives zero, without a positivity assumption on its mass. -/
theorem weightedFiber_normalized_le (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U) {K : ℝ}
    (hAtom : ∀ T, fiberAtom C R W T ≤ K) : (𝔼 g, fiberZ C R W U₀ u g ^ 2) ≤ K := by
  have hw := fiberWeight_nonneg C W hW U₀ u
  simp only [fiberZ, div_pow, Real.sq_sqrt hw, ← expect_div]
  rcases hw.eq_or_lt with h | h
  · rw [← h, div_zero]
    refine le_trans ?_ (hAtom ∅)
    exact expect_nonneg fun x _ => ite_nonneg (inv_nonneg.mpr (hW x).le) le_rfl
  exact (div_le_iff₀ h).mpr (weightedFiber_parseval_le C R W hW U₀ u hAtom)

/-- Pointwise factorization, including empty cylinders and unrealized advice values. -/
theorem fiberQ_sq_eq (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U) (g : A → Bool) :
    fiberQ C R U₀ u g ^ 2 = fiberWeight C W U₀ u * fiberZ C R W U₀ u g ^ 2 := by
  have hw := fiberWeight_nonneg C W hW U₀ u
  rw [fiberZ, div_pow, Real.sq_sqrt hw]
  rcases hw.eq_or_lt with h | h
  · have hq : fiberQ C R U₀ u g ^ 2 ≤ fiberWeight C W U₀ u * (𝔼 x ∈ C, (W x)⁻¹) := by
      unfold fiberQ fiberWeight
      refine fiberExpect_sq_le C (fun x _ => ite_nonneg (hW x).le le_rfl)
        (fun x _ => inv_nonneg.mpr (hW x).le) ?_
      intro x _
      by_cases hu : U₀ x = u
      · simp only [hu, ite_true, fiberCharacter, ← prod_pow, tableSign_sq, prod_const_one,
          mul_inv_cancel₀ (hW x).ne', le_refl]
      · simp [hu]
    rw [← h, zero_mul] at hq ⊢
    exact le_antisymm hq (sq_nonneg _)
  exact (mul_div_cancel₀ _ h.ne').symm

/-- Unconditional mass of a cylinder under the uniform address law. -/
def fiberMass [Fintype X] (C : Finset X) : ℝ := C.card / (Fintype.card X : ℝ)

private theorem fiberMass_nonneg [Fintype X] (C : Finset X) : 0 ≤ fiberMass C := by
  unfold fiberMass
  positivity

private theorem fiberMass_mul_expect [Fintype X] (C : Finset X) (f : X → ℝ) :
    fiberMass C * (𝔼 x ∈ C, f x) = 𝔼 x, if x ∈ C then f x else 0 := by
  by_cases hc : C = ∅
  · simp [hc, fiberMass]
  have h : (C.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hc)
  rw [fiberMass, expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_filter, card_univ]
  have hs : univ.filter (fun x => x ∈ C) = C := by ext; simp
  rw [hs, div_mul_div_comm, mul_comm (Fintype.card X : ℝ), mul_div_mul_left _ _ h]

/-- Uniformly sampling an address tuple also samples its selected cylinder with
the correct mass. The partition may be chosen separately at each table. -/
theorem fiberPartition_expect [Fintype X] (C : P → Finset X) (s : Finset P) (owner : X → P)
    (hmem : ∀ x, owner x ∈ s) (hpart : ∀ j ∈ s, ∀ x, x ∈ C j ↔ owner x = j)
    (f : P → X → ℝ) :
    (∑ j ∈ s, fiberMass (C j) * (𝔼 x ∈ C j, f j x)) = 𝔼 x, f (owner x) x := by
  simp only [fiberMass_mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (owner x) (hmem x)]
  · exact ite_eq_left ((hpart _ (hmem x) x).mpr rfl)
  · exact fun j hj hne => ite_eq_right (fun hx => hne ((hpart j hj x).mp hx).symm)

variable [Fintype I] [Fintype U]

/-- Sum over all advice values with their respective partitions. Only the true
advice contributes at any address tuple, even though the partitions can differ. -/
private theorem fiberAdvice_sum (C : P → Finset (I → A)) (U₀ : (I → A) → U)
    (s : U → Finset P) (owner : U → (I → A) → P) (hmem : ∀ u x, owner u x ∈ s u)
    (hpart : ∀ u j, j ∈ s u → ∀ x, x ∈ C j ↔ owner u x = j)
    (f : U → P → (I → A) → ℝ) :
    (∑ u, ∑ j ∈ s u, fiberMass (C j) * (𝔼 x ∈ C j, if U₀ x = u then f u j x else 0)) =
      𝔼 x, f (U₀ x) (owner (U₀ x) x) x := by
  calc
    _ = ∑ u, 𝔼 x, if U₀ x = u then f u (owner u x) x else 0 :=
      sum_congr rfl fun u _ => fiberPartition_expect C (s u) (owner u) (hmem u) (hpart u)
        (fun j x => if U₀ x = u then f u j x else 0)
    _ = _ := by rw [← expect_sum_comm]; simp only [Fintype.sum_ite_eq]

omit [Fintype U] in
private theorem fiberContribution_sq (C : Finset (I → A)) (R : Finset I)
    (pin : I → A) (hpin : ∀ x ∈ C, ∀ i ∉ R, x i = pin i)
    (W : (I → A) → ℝ) (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U)
    (g : A → Bool) (b : Bool) :
    (fiberMass C * (𝔼 x ∈ C, if U₀ x = u then
        tableSign b * ∏ i, tableSign (g (x i)) else 0)) ^ 2 =
      (fiberMass C * fiberWeight C W U₀ u) * (fiberMass C * fiberZ C R W U₀ u g ^ 2) := by
  let z := tableSign b * ∏ i ∈ Rᶜ, tableSign (g (pin i))
  have hz : z ^ 2 = 1 := by simp only [z, mul_pow, ← prod_pow, tableSign_sq, prod_const_one, mul_one]
  have he : (𝔼 x ∈ C, if U₀ x = u then tableSign b * ∏ i, tableSign (g (x i)) else 0) =
      z * fiberQ C R U₀ u g := by
    rw [fiberQ, mul_expect]
    refine expect_congr rfl fun x hx => ?_
    by_cases hu : U₀ x = u
    · simp only [hu, ite_true, fiberCharacter_odd, z]
      rw [← prod_mul_prod_compl R (fun i => tableSign (g (x i)))]
      have hp : (∏ i ∈ Rᶜ, tableSign (g (x i))) = ∏ i ∈ Rᶜ, tableSign (g (pin i)) :=
        prod_congr rfl fun i hi => by rw [hpin x hx i (mem_compl.mp hi)]
      rw [hp]
      ac_rfl
    · simp [hu]
  rw [he, mul_pow, mul_pow, hz, one_mul, fiberQ_sq_eq C R W hW U₀ u g, sq]
  ac_rfl

/-- Weighted Cauchy at a *fixed* table. There is no Fourier averaging after
conditioning on a selected leaf. The first weight sum is exactly the global mean. -/
theorem selectedFiber_pointwise_sq_le (C : P → Finset (I → A)) (R : P → Finset I)
    (pin : P → I → A) (hpin : ∀ j, ∀ x ∈ C j, ∀ i ∉ R j, x i = pin j i)
    (W : (I → A) → ℝ) (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U)
    (s : U → Finset P) (owner : U → (I → A) → P) (hmem : ∀ u x, owner u x ∈ s u)
    (hpart : ∀ u j, j ∈ s u → ∀ x, x ∈ C j ↔ owner u x = j)
    (predict : U → P → Bool) (g : A → Bool) :
    (𝔼 x, tableSign (predict (U₀ x) (owner (U₀ x) x)) * ∏ i, tableSign (g (x i))) ^ 2 ≤
      (𝔼 x, W x) * ∑ u, ∑ j ∈ s u, fiberMass (C j) * fiberZ (C j) (R j) W U₀ u g ^ 2 := by
  let w (u : U) (j : P) := fiberMass (C j) * fiberWeight (C j) W U₀ u
  let e (u : U) (j : P) := fiberMass (C j) * fiberZ (C j) (R j) W U₀ u g ^ 2
  have hw (u : U) (j : P) : 0 ≤ w u j :=
    mul_nonneg (fiberMass_nonneg _) (fiberWeight_nonneg _ W hW U₀ u)
  have he (u : U) (j : P) : 0 ≤ e u j := mul_nonneg (fiberMass_nonneg _) (sq_nonneg _)
  have hsum : (𝔼 x, W x) = ∑ u, ∑ j ∈ s u, w u j :=
    (fiberAdvice_sum C U₀ s owner hmem hpart (fun _ _ x => W x)).symm
  rw [hsum, ← fiberAdvice_sum C U₀ s owner hmem hpart
    (fun u j x => tableSign (predict u j) * ∏ i, tableSign (g (x i)))]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun u _ => sum_nonneg fun j _ => hw u j) (fun u _ => sum_nonneg fun j _ => he u j) ?_
  intro u _
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul (s u) (fun j _ => hw u j) (fun j _ => he u j)
    (fun j _ => (fiberContribution_sq (C j) (R j) (pin j) (hpin j) W hW U₀ u g (predict u j)).le)

/-- Weighted Cauchy–Schwarz for uniform addresses and a fair Boolean table. The selection,
owner and prediction may all depend on the entire table. Absolute value is taken
even before the outer average, a stronger bound than absolute correlation. -/
theorem selectedFiber_correlation_sq_le (C : P → Finset (I → A)) (R : P → Finset I)
    (pin : P → I → A) (hpin : ∀ j, ∀ x ∈ C j, ∀ i ∉ R j, x i = pin j i)
    (W : (I → A) → ℝ) (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U)
    (s : (A → Bool) → U → Finset P) (owner : (A → Bool) → U → (I → A) → P)
    (hmem : ∀ g u x, owner g u x ∈ s g u)
    (hpart : ∀ g u j, j ∈ s g u → ∀ x, x ∈ C j ↔ owner g u x = j)
    (predict : (A → Bool) → U → P → Bool) :
    (𝔼 g, |𝔼 x, tableSign (predict g (U₀ x) (owner g (U₀ x) x)) *
      ∏ i, tableSign (g (x i))|) ^ 2 ≤
      (𝔼 x, W x) * 𝔼 g, ∑ u, ∑ j ∈ s g u, fiberMass (C j) * fiberZ (C j) (R j) W U₀ u g ^ 2 := by
  let r (g : A → Bool) := 𝔼 x, tableSign (predict g (U₀ x) (owner g (U₀ x) x)) *
    ∏ i, tableSign (g (x i))
  have h : (𝔼 g, |r g|) ^ 2 ≤ 𝔼 g, r g ^ 2 := by
    simpa only [mul_one, one_pow, sq_abs, expect_const univ_nonempty] using
      expect_mul_sq_le_sq_mul_sq univ (fun g => |r g|) (fun _ => (1 : ℝ))
  refine h.trans ?_
  rw [mul_expect]
  exact expect_le_expect fun g _ => selectedFiber_pointwise_sq_le C R pin hpin W hW U₀
    (s g) (owner g) (hmem g) (hpart g) (predict g) g

end

end SelectiveLookup

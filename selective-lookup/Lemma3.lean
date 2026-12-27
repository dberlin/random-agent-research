module

public import Bonami
public import EvenPairing

/-!
# Lemma 3: table correlation along selected paths

A list of paths (a set of address tuples with a fixed sign rule on it) is fixed before
the table is read. With the table in hand one selects at most `2 ^ h` paths whose sets
partition the address space. If the list has size at most `exp D`, the expected
absolute correlation is at most `min 1 (2^(h/2) (2 e ρ (3 + 2 D / k))^(k/2))`.

The proof follows the paper: Fourier coefficients of a path are dominated by the masses
`m_{j,T}`, Bonami's inequality bounds the even moments of the normalised path
polynomials, a selected partition has `∑ n_j ≤ 2^(h/2) (collision probability)^(1/2)`,
and the collision probability is bounded by `parityCollision_le`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

variable {I A P : Type*} [Fintype I] [Fintype A]

/-- The Fourier coefficient at `T` of the tensor `t` against the row laws: only
tuples whose odd set is `T` contribute. With `t = 1` this is `Pr[O(X) = T]`. -/
def pathCoeff (p : I → A → ℝ) (t : (I → A) → ℝ) (T : Finset A) : ℝ :=
  ∑ x, if fiberOdd univ x = T then drawMass p x * t x else 0

/-- Indicator of the set of a path. -/
def pathIn (domain : P → Set (I → A)) (j : P) (x : I → A) : ℝ :=
  if x ∈ domain j then 1 else 0

/-- The signed prediction of a path, zero outside its set. -/
def pathSign (domain : P → Set (I → A)) (predict : P → (I → A) → Bool) (j : P)
    (x : I → A) : ℝ :=
  if x ∈ domain j then tableSign (predict j x) else 0

/-- `n_j ^ 2 = ∑ T, m_{j,T} ^ 2`. -/
def pathNormSq (p : I → A → ℝ) (domain : P → Set (I → A)) (j : P) : ℝ :=
  ∑ T, pathCoeff p (pathIn domain j) T ^ 2

/-- The path polynomial `Q_j`, as a multilinear polynomial in the table signs. -/
def pathPoly (p : I → A → ℝ) (t : (I → A) → ℝ) (g : A → Bool) : ℝ :=
  ∑ T, pathCoeff p t T * fiberCharacter T g

theorem pathPoly_eq (p : I → A → ℝ) (t : (I → A) → ℝ) (g : A → Bool) :
    pathPoly p t g = ∑ x, (drawMass p x * t x) * ∏ i, tableSign (g (x i)) := by
  unfold pathPoly pathCoeff
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Fintype.sum_ite_eq, fiberCharacter_odd]

omit [Fintype A] in
private theorem drawMass_nonneg (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (x : I → A) :
    0 ≤ drawMass p x := prod_nonneg fun i _ => hp i _

private theorem pathCoeff_abs_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (t d : (I → A) → ℝ) (h : ∀ x, |t x| ≤ d x) (T : Finset A) :
    |pathCoeff p t T| ≤ pathCoeff p d T := by
  unfold pathCoeff
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  split
  · rw [abs_mul, abs_of_nonneg (drawMass_nonneg p hp x)]
    exact mul_le_mul_of_nonneg_left (h x) (drawMass_nonneg p hp x)
  · simp

private theorem pathCoeff_nonneg (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (d : (I → A) → ℝ) (h : ∀ x, 0 ≤ d x) (T : Finset A) : 0 ≤ pathCoeff p d T :=
  sum_nonneg fun x _ => ite_nonneg (mul_nonneg (drawMass_nonneg p hp x) (h x)) le_rfl

private theorem pathCoeff_sum (p : I → A → ℝ) (s : Finset P) (f : P → (I → A) → ℝ)
    (T : Finset A) :
    ∑ j ∈ s, pathCoeff p (f j) T = pathCoeff p (fun x => ∑ j ∈ s, f j x) T := by
  unfold pathCoeff
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [mul_sum]
  · simp

private theorem fiberOdd_card_le (x : I → A) :
    (fiberOdd univ x).card ≤ Fintype.card I := by
  refine (card_le_card (t := univ.image x) ?_).trans (card_image_le.trans (by simp))
  intro a ha
  simp only [fiberOdd, mem_filter, mem_univ, true_and] at ha
  by_contra hn
  simp only [mem_image, mem_univ, true_and, not_exists] at hn
  rw [sum_eq_zero (fun i _ => ite_eq_right (hn i))] at ha
  simp at ha

/-- The path polynomials have degree at most the number of addresses. -/
private theorem pathCoeff_degree (p : I → A → ℝ) (t : (I → A) → ℝ) (T : Finset A)
    (hT : Fintype.card I < T.card) : pathCoeff p t T = 0 := by
  unfold pathCoeff
  refine sum_eq_zero fun x _ => ite_eq_right fun h => ?_
  have := fiberOdd_card_le x
  rw [h] at this
  omega

private theorem fiberOdd_eq_iff (x y : I → A) :
    fiberOdd univ x = fiberOdd univ y ↔ parityVector x = parityVector y := by
  simp only [fiberOdd, parityVector, labelCount, Finset.ext_iff, funext_iff, mem_filter,
    mem_univ, true_and, Nat.odd_iff]
  refine forall_congr' fun a => ?_
  omega

/-- The sum of squared odd-set probabilities is the collision probability. -/
theorem oddSetCollision_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hload : ∀ a, ∑ i, p i a ≤ ρ) :
    ∑ T, pathCoeff p (fun _ => 1) T ^ 2 ≤ (2 * ρ) ^ Fintype.card I := by
  refine le_trans (le_of_eq ?_) (parityCollision_le p hp hs hρ hload)
  simp only [pathCoeff, mul_one, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases h : parityVector x = parityVector y
  · simp [h, ((fiberOdd_eq_iff y x).mpr h.symm)]
  · have h' : ¬ fiberOdd univ y = fiberOdd univ x := fun e => h ((fiberOdd_eq_iff y x).mp e).symm
    simp [h, h']

section Partition

variable (domain : P → Set (I → A)) (s : Finset P) (owner : (I → A) → P)

omit [Fintype I] [Fintype A] in
/-- In a partition, exactly the owner's path contains a given tuple. -/
private theorem selected_sum (hmem : ∀ x, owner x ∈ s)
    (hpart : ∀ j ∈ s, ∀ x, x ∈ domain j ↔ owner x = j) (f : P → ℝ) (x : I → A) :
    ∑ j ∈ s, (if x ∈ domain j then f j else 0) = f (owner x) := by
  rw [sum_eq_single_of_mem (owner x) (hmem x)]
  · exact ite_eq_left ((hpart _ (hmem x) x).mpr rfl)
  · exact fun j hj hne => ite_eq_right fun hx => hne ((hpart j hj x).mp hx).symm

/-- For any selected partition, `∑ n_j ≤ |J|^(1/2) (collision probability)^(1/2)`. -/
private theorem selected_norm_sq_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hload : ∀ a, ∑ i, p i a ≤ ρ)
    (hmem : ∀ x, owner x ∈ s) (hpart : ∀ j ∈ s, ∀ x, x ∈ domain j ↔ owner x = j) :
    (∑ j ∈ s, Real.sqrt (pathNormSq p domain j)) ^ 2 ≤
      (s.card : ℝ) * (2 * ρ) ^ Fintype.card I := by
  have hin (j : P) (x : I → A) : 0 ≤ pathIn domain j x := by
    unfold pathIn
    split <;> norm_num
  have hm (j : P) (T : Finset A) : 0 ≤ pathCoeff p (pathIn domain j) T :=
    pathCoeff_nonneg p hp _ (hin j) T
  have hw (j : P) : 0 ≤ pathNormSq p domain j := sum_nonneg fun T _ => sq_nonneg _
  have htot (T : Finset A) :
      ∑ j ∈ s, pathCoeff p (pathIn domain j) T = pathCoeff p (fun _ => 1) T := by
    rw [pathCoeff_sum]
    congr 1
    funext x
    exact selected_sum domain s owner hmem hpart (fun _ => 1) x
  have hT (T : Finset A) : ∑ j ∈ s, pathCoeff p (pathIn domain j) T ^ 2 ≤
      pathCoeff p (fun _ => 1) T ^ 2 := by
    rw [sq (pathCoeff p (fun _ => 1) T)]
    nth_rewrite 1 [← htot T]
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (hm j T)
    rw [← htot T]
    exact single_le_sum (f := fun j => pathCoeff p (pathIn domain j) T)
      (fun j _ => hm j T) hj
  calc _ ≤ (s.card : ℝ) * ∑ j ∈ s, Real.sqrt (pathNormSq p domain j) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = (s.card : ℝ) * ∑ T, ∑ j ∈ s, pathCoeff p (pathIn domain j) T ^ 2 := by
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun j _ => Real.sq_sqrt (hw j)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum fun T _ => hT T).trans (oddSetCollision_le p hp hs hρ hload))
      (Nat.cast_nonneg _)

end Partition

section Paths

variable (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
  (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)

omit [Fintype I] [Fintype A] in
private theorem pathSign_abs_le (j : P) (x : I → A) :
    |pathSign domain predict j x| ≤ pathIn domain j x := by
  unfold pathSign pathIn tableSign
  split_ifs <;> norm_num

include hp in
/-- `‖Q_j‖_2 ^ 2 ≤ n_j ^ 2`. -/
private theorem pathCoeff_sq_sum_le (j : P) :
    ∑ T, pathCoeff p (pathSign domain predict j) T ^ 2 ≤ pathNormSq p domain j := by
  refine sum_le_sum fun T _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (pathCoeff_abs_le p hp _ _ (pathSign_abs_le domain predict j) T) 2

include hp in
/-- Paths with `n_j = 0` have a vanishing polynomial. -/
private theorem pathPoly_eq_zero (j : P) (h : pathNormSq p domain j = 0) (g : A → Bool) :
    pathPoly p (pathSign domain predict j) g = 0 := by
  unfold pathPoly
  refine sum_eq_zero fun T _ => ?_
  have h0 : pathCoeff p (pathIn domain j) T ^ 2 ≤ 0 := by
    rw [← h]
    exact single_le_sum (f := fun T => pathCoeff p (pathIn domain j) T ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ T)
  have h1 : pathCoeff p (pathIn domain j) T = 0 := by nlinarith [sq_nonneg (pathCoeff p (pathIn domain j) T)]
  have h2 := pathCoeff_abs_le p hp _ _ (pathSign_abs_le domain predict j) T
  rw [h1] at h2
  rw [abs_nonpos_iff.mp h2, zero_mul]

include hp in
/-- Bonami for a normalised path polynomial: the `p`-th moment of `|Q_j| / n_j`
is at most `(p - 1)^(k p / 2)`, where `p = 2 (n + 1)`. -/
private theorem pathMoment_normalized_le (j : P) (n : ℕ) :
    ∑ g : A → Bool, (|pathPoly p (pathSign domain predict j) g| /
        Real.sqrt (pathNormSq p domain j)) ^ (2 * (n + 1)) ≤
      (2 : ℝ) ^ Fintype.card A * ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1) := by
  have hw : 0 ≤ pathNormSq p domain j := sum_nonneg fun T _ => sq_nonneg _
  have hK : (0 : ℝ) ≤ (2 * n + 1 : ℝ) ^ Fintype.card I := by positivity
  have hterm (g : A → Bool) : (|pathPoly p (pathSign domain predict j) g| /
        Real.sqrt (pathNormSq p domain j)) ^ (2 * (n + 1)) =
      pathPoly p (pathSign domain predict j) g ^ (2 * (n + 1)) /
        pathNormSq p domain j ^ (n + 1) := by
    rw [div_pow, (even_two_mul (n + 1)).pow_abs, pow_mul (Real.sqrt _), Real.sq_sqrt hw]
  simp only [hterm]
  rw [← sum_div]
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0, zero_pow (Nat.succ_ne_zero n), div_zero]
    positivity
  rw [div_le_iff₀ (pow_pos hpos _)]
  have hB := bonami_even_succ (pathCoeff p (pathSign domain predict j))
    (fun T hT => pathCoeff_degree p _ T hT) n
  unfold tableMean at hB
  rw [div_le_iff₀ (by positivity)] at hB
  have hB' : ∑ g : A → Bool, pathPoly p (pathSign domain predict j) g ^ (2 * (n + 1)) ≤
      ((2 * n + 1 : ℝ) ^ Fintype.card I * pathNormSq p domain j) ^ (n + 1) *
        (2 : ℝ) ^ Fintype.card A :=
    hB.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg hK (sum_nonneg fun T _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (pathCoeff_sq_sum_le p hp domain predict j) hK) _)
      (by positivity))
  rw [mul_pow] at hB'
  linarith

end Paths

variable [Fintype P]

/-- **Lemma 3 (table correlation along selected paths), moment form.**
With `p = 2 (n + 1)` an arbitrary even exponent, the `p`-th power of the expected
absolute correlation of a table-selected partition into at most `K` listed paths is
at most `(K (2ρ)^k)^(p/2) |P| (p - 1)^(k p / 2)`. -/
theorem lemma3_moment (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hload : ∀ a, ∑ i, p i a ≤ ρ)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {K : ℕ} (hK : ∀ g, (selected g).card ≤ K) (n : ℕ) :
    (𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))|) ^ (2 * (n + 1)) ≤
      ((K : ℝ) * (2 * ρ) ^ Fintype.card I) ^ (n + 1) *
        ((Fintype.card P : ℝ) * ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1)) := by
  let Q (j : P) (g : A → Bool) : ℝ := pathPoly p (pathSign domain predict j) g
  let nn (j : P) : ℝ := Real.sqrt (pathNormSq p domain j)
  let r (j : P) (g : A → Bool) : ℝ := |Q j g| / nn j
  let a (g : A → Bool) : ℝ := |∑ x : I → A,
    (drawMass p x * tableSign (predict (owner g x) x)) * ∏ i, tableSign (g (x i))|
  let N : ℝ := (2 : ℝ) ^ Fintype.card A
  let Bsq : ℝ := (K : ℝ) * (2 * ρ) ^ Fintype.card I
  have hNpos : 0 < N := by positivity
  have hBsq : 0 ≤ Bsq := by positivity
  have hnn (j : P) : 0 ≤ nn j := Real.sqrt_nonneg _
  have hr (j : P) (g : A → Bool) : 0 ≤ r j g := div_nonneg (abs_nonneg _) (hnn j)
  -- the correlation is the sum of the selected path polynomials
  have ha (g : A → Bool) : a g = |∑ j ∈ selected g, Q j g| := by
    have hsum : ∑ j ∈ selected g, Q j g =
        pathPoly p (fun x => tableSign (predict (owner g x) x)) g := by
      simp only [Q, pathPoly]
      rw [sum_comm]
      simp only [← sum_mul, pathCoeff_sum]
      refine sum_congr rfl fun T _ => ?_
      congr 2
      funext x
      exact selected_sum domain (selected g) (owner g) (hmem g) (hpart g)
        (fun j => tableSign (predict j x)) x
    rw [hsum, pathPoly_eq]
  -- each path polynomial is its norm times its normalised value
  have hQ (j : P) (g : A → Bool) : |Q j g| = nn j * r j g := by
    by_cases h0 : nn j = 0
    · have hz : pathNormSq p domain j = 0 :=
        (Real.sqrt_eq_zero (sum_nonneg fun T _ => sq_nonneg _)).mp h0
      simp only [r, Q, pathPoly_eq_zero p hp domain predict j hz g, abs_zero, zero_div,
        mul_zero]
    · simp only [r]
      field_simp
  have hsel (g : A → Bool) : (∑ j ∈ selected g, nn j) ^ 2 ≤ Bsq :=
    (selected_norm_sq_le domain (selected g) (owner g) p hp hs hρ hload (hmem g)
      (hpart g)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK g)) (by positivity))
  -- pointwise bound through the best selected path
  have hpt (g : A → Bool) : a g ^ (2 * (n + 1)) ≤
      Bsq ^ (n + 1) * ∑ j, r j g ^ (2 * (n + 1)) := by
    have hsum : 0 ≤ ∑ j, r j g ^ (2 * (n + 1)) :=
      sum_nonneg fun j _ => pow_nonneg (hr j g) _
    rw [ha g]
    rcases (selected g).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty, abs_zero, zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg hBsq _) hsum
    obtain ⟨j0, hj0, hmax⟩ := exists_max_image (selected g) (fun j => r j g) hne
    have h1 : |∑ j ∈ selected g, Q j g| ≤ (∑ j ∈ selected g, nn j) * r j0 g := by
      calc _ ≤ ∑ j ∈ selected g, |Q j g| := abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ selected g, nn j * r j g := sum_congr rfl fun j _ => hQ j g
        _ ≤ ∑ j ∈ selected g, nn j * r j0 g :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (hnn j)
        _ = _ := (sum_mul _ _ _).symm
    calc _ ≤ ((∑ j ∈ selected g, nn j) * r j0 g) ^ (2 * (n + 1)) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
      _ = ((∑ j ∈ selected g, nn j) ^ 2) ^ (n + 1) * r j0 g ^ (2 * (n + 1)) := by
        rw [mul_pow, pow_mul]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hsel g) _)
          (single_le_sum (f := fun j => r j g ^ (2 * (n + 1)))
            (fun j _ => pow_nonneg (hr j g) _) (mem_univ j0))
          (pow_nonneg (hr j0 g) _) (pow_nonneg hBsq _)
  -- sum over the table and apply Bonami to each path
  have htot : ∑ g, a g ^ (2 * (n + 1)) ≤ Bsq ^ (n + 1) *
      ((Fintype.card P : ℝ) * (N * ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1))) := by
    calc _ ≤ ∑ g, Bsq ^ (n + 1) * ∑ j, r j g ^ (2 * (n + 1)) := sum_le_sum fun g _ => hpt g
      _ = Bsq ^ (n + 1) * ∑ j : P, ∑ g, r j g ^ (2 * (n + 1)) := by
        rw [← mul_sum, sum_comm]
      _ ≤ Bsq ^ (n + 1) * ∑ _j : P, N * ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          pathMoment_normalized_le p hp domain predict j n) (pow_nonneg hBsq _)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- Jensen for the outer average
  have hcard : (Fintype.card (A → Bool) : ℝ) = N := by
    simp only [N, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hmean : (𝔼 g, a g) = ∑ g, N⁻¹ * a g := by
    rw [expect_eq_sum_div_card, card_univ, hcard, div_eq_inv_mul, mul_sum]
  have hw1 : ∑ _g : A → Bool, N⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ hNpos.ne'
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : A → Bool => N⁻¹) a
    (fun _ _ => (inv_pos.mpr hNpos).le) hw1 (fun g _ => abs_nonneg _) (2 * (n + 1))
  change (𝔼 g, a g) ^ (2 * (n + 1)) ≤ _
  rw [hmean]
  refine hjensen.trans ?_
  rw [← mul_sum]
  calc N⁻¹ * ∑ g, a g ^ (2 * (n + 1)) ≤ N⁻¹ * (Bsq ^ (n + 1) *
        ((Fintype.card P : ℝ) * (N * ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1)))) :=
      mul_le_mul_of_nonneg_left htot (inv_pos.mpr hNpos).le
    _ = _ := by
      rw [mul_left_comm (Fintype.card P : ℝ), mul_left_comm (Bsq ^ (n + 1)),
        inv_mul_cancel_left₀ hNpos.ne']

/-- **Lemma 3 (table correlation along selected paths).** `k ≥ 1` independent
addresses with laws `p i` of maximal load `ρ`, a list `P` of at most `exp D` paths
fixed before the table is read, and for every table `g` a selection of at most `2 ^ h`
listed paths whose sets partition the address tuples (`owner g x` is the selected path
containing `x`). The expectation over the uniform table of the absolute correlation of
the selected prediction with the parity of the looked-up bits is at most
`min 1 (2^(h/2) (2 e ρ (3 + 2 D / k))^(k/2))`. Since the selection is an arbitrary
function of the table, this bounds the expected maximum over partitions. -/
theorem lemma3 [Nonempty I] (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hload : ∀ a, ∑ i, p i a ≤ ρ)
    (domain : P → Set (I → A)) (predict : P → (I → A) → Bool)
    (selected : (A → Bool) → Finset P) (owner : (A → Bool) → (I → A) → P)
    (hmem : ∀ g x, owner g x ∈ selected g)
    (hpart : ∀ g j, j ∈ selected g → ∀ x, x ∈ domain j ↔ owner g x = j)
    {h : ℕ} (hK : ∀ g, (selected g).card ≤ 2 ^ h)
    {D : ℝ} (hD : 0 ≤ D) (hP : (Fintype.card P : ℝ) ≤ Real.exp D) :
    (𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))|) ≤
      min 1 ((2 : ℝ) ^ ((h : ℝ) / 2) *
        (2 * Real.exp 1 * ρ * (3 + 2 * D / (Fintype.card I : ℝ))) ^
          ((Fintype.card I : ℝ) / 2)) := by
  have hk : (0 : ℝ) < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnonneg : 0 ≤ 𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))| := expect_nonneg fun g _ => abs_nonneg _
  refine le_min ?_ ?_
  · -- the trivial bound
    refine expect_le univ_nonempty fun g _ => ?_
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [← drawMass_sum p hs]
    refine sum_congr rfl fun x _ => ?_
    have h1 (b : Bool) : |tableSign b| = 1 := by cases b <;> norm_num [tableSign]
    rw [abs_mul, abs_mul, abs_prod, h1, prod_congr rfl (fun i _ => h1 (g (x i))),
      prod_const_one, mul_one, mul_one,
      abs_of_nonneg (drawMass_nonneg p hp x)]
  · set L := 𝔼 g, |∑ x : I → A, (drawMass p x * tableSign (predict (owner g x) x)) *
      ∏ i, tableSign (g (x i))| with hL
    let n : ℕ := ⌈D / (Fintype.card I : ℝ)⌉₊
    have hmom := lemma3_moment p hp hs hρ hload domain predict selected owner hmem hpart
      hK n
    rw [← hL] at hmom
    set b : ℝ := 2 * Real.exp 1 * ρ * (3 + 2 * D / (Fintype.card I : ℝ)) with hb
    have hb0 : 0 ≤ b := by positivity
    have hn1 : D / (Fintype.card I : ℝ) ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < D / (Fintype.card I : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hDk : D ≤ ((Fintype.card I * (n + 1) : ℕ) : ℝ) * 1 := by
      have := (div_le_iff₀ hk).mp hn1
      push_cast
      nlinarith
    have hexp : Real.exp D ≤ (Real.exp 1 ^ Fintype.card I) ^ (n + 1) := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hDk
    have hY : (L ^ 2) ^ (n + 1) ≤ ((2 : ℝ) ^ h * b ^ Fintype.card I) ^ (n + 1) := by
      rw [← pow_mul]
      refine hmom.trans ?_
      calc _ ≤ (((2 ^ h : ℕ) : ℝ) * (2 * ρ) ^ Fintype.card I) ^ (n + 1) *
            ((Real.exp 1 ^ Fintype.card I) ^ (n + 1) *
              ((2 * n + 1 : ℝ) ^ Fintype.card I) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP.trans hexp)
            (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ h * (2 * Real.exp 1 * ρ * (2 * n + 1)) ^ Fintype.card I) ^ (n + 1) := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          rw [mul_assoc, ← mul_pow, ← mul_pow, Nat.cast_pow, Nat.cast_ofNat,
            show 2 * ρ * (Real.exp 1 * (2 * n + 1)) = 2 * Real.exp 1 * ρ * (2 * n + 1) by ring]
        _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)) _
          rw [hb]
          have e : 2 * D / (Fintype.card I : ℝ) = 2 * (D / (Fintype.card I : ℝ)) := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : L ^ 2 ≤ (2 : ℝ) ^ h * b ^ Fintype.card I :=
      (pow_le_pow_iff_left₀ (sq_nonneg _) (by positivity) (Nat.succ_ne_zero n)).mp hY
    have hroot (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : Real.sqrt (x ^ m) = x ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      ring
    calc L ≤ |L| := le_abs_self _
      _ ≤ Real.sqrt ((2 : ℝ) ^ h * b ^ Fintype.card I) := Real.abs_le_sqrt hsq
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), hroot 2 (by norm_num), hroot b hb0]

end

end SelectiveLookup

#print axioms SelectiveLookup.bonami_weighted
#print axioms SelectiveLookup.bonami_even
#print axioms SelectiveLookup.lemma3_moment
#print axioms SelectiveLookup.lemma3

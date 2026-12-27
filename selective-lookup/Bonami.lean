module

public import FiberWeight

/-!
# The even-moment Bonami inequality for the uniform Boolean table

For a multilinear polynomial `Q = ∑ T, c T * fiberCharacter T` in the table signs
and an even integer `p = 2 (n + 1)`,
`E Q ^ p ≤ (∑ T, (p - 1) ^ |T| * c T ^ 2) ^ (p / 2)`.
In particular `‖Q‖_p ^ 2 ≤ (p - 1) ^ k ‖Q‖_2 ^ 2` when the degree is at most `k`.

The proof is the one sketched in the paper: the two-point inequality by comparing
binomial coefficients, then induction on the number of signs with Minkowski's
inequality in `L^{p/2}`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

/-- Split a sum over `0, …, 2m` into even and odd indices. -/
private theorem sum_range_even_odd (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), f i =
      ∑ j ∈ range (m + 1), f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)) (m + 1), sum_range_succ (fun j => f (2 * j + 1)) m,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

/-- `binom(2m, 2j) ≤ binom(m, j) (2m - 1)^j` with `m = n + 1`: the ratio of consecutive
quotients is `(2m - 2j - 1) / (2j + 1) ≤ 2m - 1`. -/
private theorem choose_even_le (n j : ℕ) :
    (2 * (n + 1)).choose (2 * j) ≤ (n + 1).choose j * (2 * n + 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge n j with hj | hj
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h1 := Nat.choose_succ_right_eq (2 * (j + d + 1)) (2 * j)
      have h2 := Nat.choose_succ_right_eq (2 * (j + d + 1)) (2 * j + 1)
      have h3 := Nat.choose_succ_right_eq (j + d + 1) j
      rw [show 2 * (j + d + 1) - 2 * j = 2 * d + 2 by omega] at h1
      rw [show 2 * (j + d + 1) - (2 * j + 1) = 2 * d + 1 by omega] at h2
      rw [show j + d + 1 - j = d + 1 by omega] at h3
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      have hK : 2 * d + 1 ≤ (2 * (j + d) + 1) * (2 * j + 1) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      refine Nat.le_of_mul_le_mul_right (c := (2 * j + 1 + 1) * (2 * j + 1)) ?_ (by positivity)
      calc (2 * (j + d + 1)).choose (2 * j + 1 + 1) * ((2 * j + 1 + 1) * (2 * j + 1))
          = ((2 * (j + d + 1)).choose (2 * j + 1 + 1) * (2 * j + 1 + 1)) * (2 * j + 1) := by ring
        _ = ((2 * (j + d + 1)).choose (2 * j + 1) * (2 * j + 1)) * (2 * d + 1) := by
          rw [h2]; ring
        _ = (2 * (j + d + 1)).choose (2 * j) * ((2 * d + 2) * (2 * d + 1)) := by
          rw [h1]; ring
        _ ≤ ((j + d + 1).choose j * (2 * (j + d) + 1) ^ j) * ((2 * d + 2) * (2 * d + 1)) :=
          Nat.mul_le_mul_right _ ih
        _ = ((j + d + 1).choose j * (d + 1)) * (2 * (2 * (j + d) + 1) ^ j * (2 * d + 1)) := by
          ring
        _ = ((j + d + 1).choose (j + 1) * (j + 1)) *
            (2 * (2 * (j + d) + 1) ^ j * (2 * d + 1)) := by rw [h3]
        _ ≤ ((j + d + 1).choose (j + 1) * (j + 1)) *
            (2 * (2 * (j + d) + 1) ^ j * ((2 * (j + d) + 1) * (2 * j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
        _ = _ := by ring

/-- The two-point inequality behind hypercontractivity, for the even exponent
`p = 2 (n + 1)`: the average of `(x + y)^p` and `(x - y)^p` is at most
`(x² + (p - 1) y²)^(p/2)`. -/
theorem twoPoint_even (n : ℕ) (x y : ℝ) :
    (x + y) ^ (2 * (n + 1)) + (x - y) ^ (2 * (n + 1)) ≤
      2 * (x ^ 2 + (2 * n + 1) * y ^ 2) ^ (n + 1) := by
  have hx (z : ℝ) : (z + x) ^ (2 * (n + 1)) = ∑ i ∈ range (2 * (n + 1) + 1),
      z ^ i * x ^ (2 * (n + 1) - i) * ((2 * (n + 1)).choose i : ℝ) := add_pow z x _
  have hE : (∑ j ∈ range (n + 1 + 1), (-y) ^ (2 * j) * x ^ (2 * (n + 1) - 2 * j) *
      ((2 * (n + 1)).choose (2 * j) : ℝ)) = ∑ j ∈ range (n + 1 + 1),
        y ^ (2 * j) * x ^ (2 * (n + 1) - 2 * j) * ((2 * (n + 1)).choose (2 * j) : ℝ) :=
    sum_congr rfl fun j _ => by rw [(even_two_mul j).neg_pow]
  have hO : (∑ j ∈ range (n + 1), (-y) ^ (2 * j + 1) * x ^ (2 * (n + 1) - (2 * j + 1)) *
      ((2 * (n + 1)).choose (2 * j + 1) : ℝ)) = -∑ j ∈ range (n + 1),
        y ^ (2 * j + 1) * x ^ (2 * (n + 1) - (2 * j + 1)) *
          ((2 * (n + 1)).choose (2 * j + 1) : ℝ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [(odd_two_mul_add_one j).neg_pow]; ring
  rw [add_comm x y, show x - y = -y + x by ring, hx, hx, sum_range_even_odd,
    sum_range_even_odd, hE, hO, add_comm (x ^ 2), add_pow]
  have hterm : ∀ j ∈ range (n + 1 + 1),
      y ^ (2 * j) * x ^ (2 * (n + 1) - 2 * j) * ((2 * (n + 1)).choose (2 * j) : ℝ) ≤
        ((2 * n + 1) * y ^ 2) ^ j * (x ^ 2) ^ (n + 1 - j) * ((n + 1).choose j : ℝ) := by
    intro j _
    have hc : ((2 * (n + 1)).choose (2 * j) : ℝ) ≤
        ((n + 1).choose j : ℝ) * (2 * n + 1) ^ j := by
      exact_mod_cast choose_even_le n j
    have e : 2 * (n + 1) - 2 * j = 2 * (n + 1 - j) := by omega
    have h1 : 0 ≤ (y ^ 2) ^ j * (x ^ 2) ^ (n + 1 - j) := by positivity
    rw [e, pow_mul y, pow_mul x, mul_pow]
    calc _ = ((y ^ 2) ^ j * (x ^ 2) ^ (n + 1 - j)) * ((2 * (n + 1)).choose (2 * j) : ℝ) := by
          ring
      _ ≤ ((y ^ 2) ^ j * (x ^ 2) ^ (n + 1 - j)) * (((n + 1).choose j : ℝ) * (2 * n + 1) ^ j) :=
        mul_le_mul_of_nonneg_left hc h1
      _ = _ := by ring
  linarith [sum_le_sum hterm]

/-- Minkowski's inequality in `L^m`, in a form without roots. -/
private theorem sum_add_pow_le {ι : Type*} (s : Finset ι) (F G : ι → ℝ)
    (hF : ∀ i ∈ s, 0 ≤ F i) (hG : ∀ i ∈ s, 0 ≤ G i) {N a b : ℝ} (hN : 0 ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {m : ℕ} (hm : m ≠ 0)
    (hFa : ∑ i ∈ s, F i ^ m ≤ N * a ^ m) (hGb : ∑ i ∈ s, G i ^ m ≤ N * b ^ m) :
    ∑ i ∈ s, (F i + G i) ^ m ≤ N * (a + b) ^ m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have key := Real.Lp_add_le_of_nonneg s hm1 hF hG
  simp only [Real.rpow_natCast, one_div] at key
  have root (X c : ℝ) (hX : 0 ≤ X) (hc : 0 ≤ c) (h : X ≤ N * c ^ m) :
      X ^ ((m : ℝ)⁻¹) ≤ N ^ ((m : ℝ)⁻¹) * c := by
    calc X ^ ((m : ℝ)⁻¹) ≤ (N * c ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow hX h (by positivity)
      _ = _ := by rw [Real.mul_rpow hN (by positivity), Real.pow_rpow_inv_natCast hc hm]
  have hS : 0 ≤ ∑ i ∈ s, (F i + G i) ^ m :=
    sum_nonneg fun i hi => pow_nonneg (add_nonneg (hF i hi) (hG i hi)) _
  calc _ = ((∑ i ∈ s, (F i + G i) ^ m) ^ ((m : ℝ)⁻¹)) ^ m :=
        (Real.rpow_inv_natCast_pow hS hm).symm
    _ ≤ (N ^ ((m : ℝ)⁻¹) * (a + b)) ^ m := by
      refine pow_le_pow_left₀ (Real.rpow_nonneg hS _) (key.trans ?_) m
      rw [mul_add]
      exact add_le_add
        (root _ a (sum_nonneg fun i hi => pow_nonneg (hF i hi) _) ha hFa)
        (root _ b (sum_nonneg fun i hi => pow_nonneg (hG i hi) _) hb hGb)
    _ = _ := by rw [mul_pow, Real.rpow_inv_natCast_pow hN hm]

variable {A : Type*}

private theorem tableSign_sq' (b : Bool) : tableSign b ^ 2 = 1 := by
  cases b <;> norm_num [tableSign]

private theorem tableSign_not (b : Bool) : tableSign (!b) = -tableSign b := by
  cases b <;> norm_num [tableSign]

/-- Flip one table bit. -/
private def flipAt (u : A) : (A → Bool) ≃ (A → Bool) :=
  let f := fun g : A → Bool => Function.update g u (!g u)
  have h : Function.Involutive f := by
    intro g
    simp [f, Function.update_idem]
  ⟨f, f, h, h⟩

private theorem flipAt_apply (u : A) (g : A → Bool) :
    flipAt u g = Function.update g u (!g u) := rfl

private theorem flipAt_self (u : A) (g : A → Bool) : flipAt u g u = !g u := by
  rw [flipAt_apply, Function.update_self]

/-- A polynomial in the signs of `S`, given by its coefficients. -/
def bonamiPoly (S : Finset A) (c : Finset A → ℝ) (g : A → Bool) : ℝ :=
  ∑ T ∈ S.powerset, c T * fiberCharacter T g

/-- The degree-weighted squared `L²` norm. -/
def bonamiWeight (K : ℝ) (S : Finset A) (c : Finset A → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, K ^ T.card * c T ^ 2

private theorem bonamiPoly_insert {u : A} {S : Finset A} (hu : u ∉ S) (c : Finset A → ℝ)
    (g : A → Bool) : bonamiPoly (insert u S) c g =
      bonamiPoly S c g + tableSign (g u) * bonamiPoly S (fun T => c (insert u T)) g := by
  unfold bonamiPoly
  rw [sum_powerset_insert hu, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hT' : u ∉ T := fun h => hu (mem_powerset.mp hT h)
  unfold fiberCharacter
  rw [prod_insert hT']
  ring

private theorem bonamiWeight_insert {u : A} {S : Finset A} (hu : u ∉ S) (K : ℝ)
    (c : Finset A → ℝ) : bonamiWeight K (insert u S) c =
      bonamiWeight K S c + K * bonamiWeight K S (fun T => c (insert u T)) := by
  unfold bonamiWeight
  rw [sum_powerset_insert hu, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hT' : u ∉ T := fun h => hu (mem_powerset.mp hT h)
  rw [card_insert_of_notMem hT']
  ring

private theorem bonamiPoly_flip {u : A} {S : Finset A} (hu : u ∉ S) (c : Finset A → ℝ)
    (g : A → Bool) : bonamiPoly S c (flipAt u g) = bonamiPoly S c g := by
  unfold bonamiPoly
  refine sum_congr rfl fun T hT => ?_
  have hT' : u ∉ T := fun h => hu (mem_powerset.mp hT h)
  unfold fiberCharacter
  congr 1
  refine prod_congr rfl fun a ha => ?_
  have : a ≠ u := fun e => hT' (e ▸ ha)
  rw [flipAt_apply, Function.update_of_ne this]

private theorem bonamiWeight_nonneg {K : ℝ} (hK : 0 ≤ K) (S : Finset A) (c : Finset A → ℝ) :
    0 ≤ bonamiWeight K S c :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hK _) (sq_nonneg _)

variable [Fintype A]

/-- Induction on the signs: `Q = A + g_u B`, average the last sign by the two-point
inequality, then use the triangle inequality in `L^{n+1}`. -/
private theorem bonami_powerset (n : ℕ) (S : Finset A) : ∀ c : Finset A → ℝ,
    ∑ g : A → Bool, bonamiPoly S c g ^ (2 * (n + 1)) ≤
      (2 : ℝ) ^ Fintype.card A * bonamiWeight (2 * n + 1) S c ^ (n + 1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro c
    refine le_of_eq ?_
    simp only [bonamiPoly, bonamiWeight, powerset_empty, sum_singleton, fiberCharacter,
      prod_empty, mul_one, card_empty, pow_zero, one_mul, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  | insert u S hu ih =>
    intro c
    have hK : (0 : ℝ) ≤ 2 * n + 1 := by positivity
    let c' : Finset A → ℝ := fun T => c (insert u T)
    have hflip : ∑ g : A → Bool, bonamiPoly (insert u S) c g ^ (2 * (n + 1)) =
        ∑ g : A → Bool, (bonamiPoly S c g - tableSign (g u) * bonamiPoly S c' g) ^
          (2 * (n + 1)) := by
      rw [← (flipAt u).sum_comp]
      refine sum_congr rfl fun g _ => ?_
      rw [bonamiPoly_insert hu, bonamiPoly_flip hu, bonamiPoly_flip hu, flipAt_self,
        tableSign_not]
      ring
    have hpt : ∑ g : A → Bool, bonamiPoly (insert u S) c g ^ (2 * (n + 1)) ≤
        ∑ g : A → Bool, (bonamiPoly S c g ^ 2 + (2 * n + 1) * bonamiPoly S c' g ^ 2) ^
          (n + 1) := by
      have h2 : 2 * ∑ g : A → Bool, bonamiPoly (insert u S) c g ^ (2 * (n + 1)) ≤
          2 * ∑ g : A → Bool, (bonamiPoly S c g ^ 2 + (2 * n + 1) * bonamiPoly S c' g ^ 2) ^
            (n + 1) := by
        nth_rewrite 1 [two_mul]
        nth_rewrite 2 [hflip]
        rw [← sum_add_distrib, mul_sum]
        refine sum_le_sum fun g _ => ?_
        rw [bonamiPoly_insert hu]
        have h := twoPoint_even n (bonamiPoly S c g) (tableSign (g u) * bonamiPoly S c' g)
        rwa [mul_pow, tableSign_sq', one_mul] at h
      linarith
    refine hpt.trans ?_
    rw [bonamiWeight_insert hu]
    refine sum_add_pow_le univ _ _ (fun g _ => sq_nonneg _)
      (fun g _ => mul_nonneg hK (sq_nonneg _)) (by positivity)
      (bonamiWeight_nonneg hK S c) (mul_nonneg hK (bonamiWeight_nonneg hK S c'))
      (Nat.succ_ne_zero n) ?_ ?_
    · simpa only [pow_mul] using ih c
    · have h := mul_le_mul_of_nonneg_left (ih c') (pow_nonneg hK (n + 1))
      simp only [pow_mul] at h
      simp only [mul_pow, ← mul_sum]
      linarith

/-- **Bonami's inequality, even moments, weighted form.** No degree restriction:
each coefficient is charged `(p - 1)^{|T|}` with `p = 2 (n + 1)`. -/
theorem bonami_weighted (c : Finset A → ℝ) (n : ℕ) :
    tableMean (fun g => (∑ T, c T * fiberCharacter T g) ^ (2 * (n + 1))) ≤
      (∑ T, (2 * n + 1 : ℝ) ^ T.card * c T ^ 2) ^ (n + 1) := by
  have h := bonami_powerset n (univ : Finset A) c
  simp only [bonamiPoly, bonamiWeight, powerset_univ] at h
  unfold tableMean
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Degree at most `k` and exponent `p = 2 (n + 1)`:
`E Q^p ≤ ((p - 1)^k ‖Q‖_2²)^{p/2}`. -/
theorem bonami_even_succ (c : Finset A → ℝ) {k : ℕ} (hc : ∀ T, k < T.card → c T = 0)
    (n : ℕ) :
    tableMean (fun g => (∑ T, c T * fiberCharacter T g) ^ (2 * (n + 1))) ≤
      ((2 * n + 1 : ℝ) ^ k * ∑ T, c T ^ 2) ^ (n + 1) := by
  refine (bonami_weighted c n).trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)) ?_ _)
  rw [mul_sum]
  refine sum_le_sum fun T _ => ?_
  rcases Nat.lt_or_ge k T.card with h | h
  · simp [hc T h]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) h) (sq_nonneg _)

/-- **Bonami's inequality for even `p ≥ 2`** on the uniform Boolean table:
a multilinear polynomial `Q = ∑ T, c T χ_T` of degree at most `k` satisfies
`E Q^p ≤ ((p - 1)^k ∑ T, c T²)^{p/2}`, that is `‖Q‖_p² ≤ (p - 1)^k ‖Q‖_2²`. -/
theorem bonami_even (c : Finset A → ℝ) {k : ℕ} (hc : ∀ T, k < T.card → c T = 0)
    {p : ℕ} (hp : Even p) (hp2 : 2 ≤ p) :
    tableMean (fun g => (∑ T, c T * fiberCharacter T g) ^ p) ≤
      (((p : ℝ) - 1) ^ k * ∑ T, c T ^ 2) ^ (p / 2) := by
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := bonami_even_succ c hc n
  rw [show n + 1 + (n + 1) = 2 * (n + 1) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  have e : ((2 * (n + 1) : ℕ) : ℝ) - 1 = 2 * n + 1 := by push_cast; ring
  rw [e]
  exact h

end

end SelectiveLookup

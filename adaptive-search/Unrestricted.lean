module

public import Serial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Theorem 3 (unrestricted trees)

Part 1 constructs the coefficient sequences needed by `serial_core`: polynomials with small
sum of squared coefficients that are close (or equal) to `1` at the points `1 - p`.  The sum of
squared coefficients is controlled by the maximum modulus on the unit circle (Parseval, proved
here by finite orthogonality at roots of unity).  Part 2 derives the three statements of
Theorem 3. -/

namespace AdaptiveSearch

open Finset Polynomial

/-! ## Parseval at roots of unity -/

section Parseval

theorem root_orth {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : m ≠ 0) {a b : ℕ}
    (ha : a < m) (hb : b < m) :
    ∑ t ∈ range m, (ζ ^ t) ^ a * (starRingEnd ℂ (ζ ^ t)) ^ b = if a = b then (m : ℂ) else 0 := by
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm
  have hc : starRingEnd ℂ ζ = ζ⁻¹ := (Complex.inv_eq_conj hn).symm
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm
  have e : ∀ t, (ζ ^ t) ^ a * (starRingEnd ℂ (ζ ^ t)) ^ b = (ζ ^ a * (ζ⁻¹) ^ b) ^ t := by
    intro t
    rw [map_pow, hc, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t a,
      mul_comm t b]
  rw [Finset.sum_congr rfl fun t _ => e t]
  split_ifs with hab
  · subst hab
    rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
    simp
  · have hu : ζ ^ a * ζ⁻¹ ^ b ≠ 1 := by
      intro h
      apply hab
      apply hζ.pow_inj ha hb
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero b hζ0)] at h
      exact h
    have hm1 : (ζ ^ a * ζ⁻¹ ^ b) ^ m = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, inv_pow,
        hζ.pow_eq_one]
      simp
    have h := mul_geom_sum (ζ ^ a * ζ⁻¹ ^ b) m
    rw [hm1, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hu)

theorem parseval_root (P : ℝ[X]) {m : ℕ} (hd : P.natDegree < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    ∑ t ∈ range m, ‖aeval (ζ ^ t) P‖ ^ 2 = m * ∑ a ∈ range m, P.coeff a ^ 2 := by
  have hm : m ≠ 0 := by omega
  have key : ∑ t ∈ range m, aeval (ζ ^ t) P * starRingEnd ℂ (aeval (ζ ^ t) P)
      = (m : ℂ) * ∑ a ∈ range m, (P.coeff a : ℂ) ^ 2 := by
    have e : ∀ t, aeval (ζ ^ t) P * starRingEnd ℂ (aeval (ζ ^ t) P) =
        ∑ a ∈ range m, ∑ b ∈ range m, ((P.coeff a : ℂ) * (P.coeff b : ℂ)) *
          ((ζ ^ t) ^ a * (starRingEnd ℂ (ζ ^ t)) ^ b) := by
      intro t
      rw [aeval_eq_sum_range' hd, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_pow]
      ring
    rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    have e2 : ∀ b ∈ range m, ∑ t ∈ range m, ((P.coeff a : ℂ) * (P.coeff b : ℂ)) *
          ((ζ ^ t) ^ a * (starRingEnd ℂ (ζ ^ t)) ^ b) =
        if a = b then (m : ℂ) * (P.coeff a : ℂ) ^ 2 else 0 := by
      intro b hb
      rw [← Finset.mul_sum, root_orth hζ hm (mem_range.mp ha) (mem_range.mp hb)]
      split_ifs with hab
      · subst hab
        ring
      · exact mul_zero _
    rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq (range m) a, ite_eq_left ha]
  have key2 : ((∑ t ∈ range m, ‖aeval (ζ ^ t) P‖ ^ 2 : ℝ) : ℂ) =
      ((m * ∑ a ∈ range m, P.coeff a ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← key]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  exact_mod_cast key2

/-- Maximum modulus on the unit circle bounds the sum of squared coefficients. -/
theorem sqsum_le_of_circle (P : ℝ[X]) {κ : ℝ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖aeval z P‖ ≤ κ) (d : ℕ) :
    ∑ a ∈ range d, P.coeff a ^ 2 ≤ κ ^ 2 := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m, d ≤ m ∧ P.natDegree < m :=
    ⟨d + P.natDegree + 1, by omega, by omega⟩
  have hm : m ≠ 0 := by omega
  have hζ := Complex.isPrimitiveRoot_exp m hm
  have hp := parseval_root P hm2 hζ
  have h1 : ∑ t ∈ range m, ‖aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ t) P‖ ^ 2 ≤
      ∑ _t ∈ range m, κ ^ 2 :=
    Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _)
      (h _ (by rw [norm_pow, hζ.norm'_eq_one hm, one_pow])) 2
  rw [hp, Finset.sum_const, card_range, nsmul_eq_mul] at h1
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h2 : ∑ a ∈ range m, P.coeff a ^ 2 ≤ κ ^ 2 := le_of_mul_le_mul_left h1 hmpos
  exact (Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hm1)
    fun _ _ _ => sq_nonneg _).trans h2

theorem sqsum_one_sub (G : ℝ[X]) (d : ℕ) :
    ∑ a ∈ range (d + 1), (1 - G).coeff a ^ 2 =
      1 - 2 * G.coeff 0 + ∑ a ∈ range (d + 1), G.coeff a ^ 2 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun a => G.coeff a ^ 2)]
  have e : ∀ a, (1 - G).coeff (a + 1) ^ 2 = G.coeff (a + 1) ^ 2 := by
    intro a
    rw [coeff_sub, coeff_one]
    simp
  have e0 : (1 - G).coeff 0 = 1 - G.coeff 0 := by simp
  rw [Finset.sum_congr rfl fun a _ => e a, e0]
  ring

theorem circle_geom (u w : ℂ) (h : ‖u‖ ≤ ‖1 - w‖) (N : ℕ) :
    ‖u * ∑ i ∈ range N, w ^ i‖ ≤ 1 + ‖w‖ ^ N := by
  have e := geom_sum_mul_neg w N
  calc ‖u * ∑ i ∈ range N, w ^ i‖ = ‖u‖ * ‖∑ i ∈ range N, w ^ i‖ := norm_mul _ _
    _ ≤ ‖1 - w‖ * ‖∑ i ∈ range N, w ^ i‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖1 - w ^ N‖ := by rw [← norm_mul, mul_comm, e]
    _ ≤ ‖(1 : ℂ)‖ + ‖w ^ N‖ := norm_sub_le _ _
    _ = _ := by rw [norm_one, norm_pow]

theorem circle_blaschke (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(r : ℂ) - z‖ ≤ ‖1 - (r : ℂ) * z‖ := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  apply le_of_eq
  linear_combination (1 - r ^ 2) * h1

theorem circle_h (b : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((1 - b / 2 : ℝ) : ℂ) * (1 - z)‖ ≤ ‖1 - ((1 - b : ℝ) : ℂ) * z‖ := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have hx : 0 ≤ 1 + z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (1 + z.re)]
  have h2 : ((1 - b) ^ 2 - (1 - b / 2) ^ 2) * (z.re * z.re + z.im * z.im) =
      ((1 - b) ^ 2 - (1 - b / 2) ^ 2) * 1 := by rw [h1]
  have h3 := mul_nonneg (sq_nonneg b) hx
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  nlinarith [h2, h3]

end Parseval

/-! ## The polynomials -/

section Polys

/-- `∑_{i ≤ N} (β z)^i`. -/
noncomputable def geomPoly (β : ℝ) (N : ℕ) : ℝ[X] := ∑ i ∈ range (N + 1), (C β * X) ^ i

theorem aeval_geomPoly (β : ℝ) (N : ℕ) (z : ℂ) :
    aeval z (geomPoly β N) = ∑ i ∈ range (N + 1), ((β : ℂ) * z) ^ i := by
  simp [geomPoly, map_sum]

theorem eval_geomPoly (β : ℝ) (N : ℕ) (x : ℝ) :
    eval x (geomPoly β N) = ∑ i ∈ range (N + 1), (β * x) ^ i := by
  simp [geomPoly, eval_finsetSum]

theorem eval_zero_geomPoly (β : ℝ) (N : ℕ) : eval 0 (geomPoly β N) = 1 := by
  rw [eval_geomPoly, Finset.sum_range_succ']
  simp

/-- `H_N(z) = (1 - b/2)(1 - z) ∑_{i ≤ N} ((1-b) z)^i`. -/
noncomputable def hPoly (b : ℝ) (N : ℕ) : ℝ[X] := C (1 - b / 2) * (1 - X) * geomPoly (1 - b) N

theorem eval_hPoly (b : ℝ) (N : ℕ) (x : ℝ) :
    eval x (hPoly b N) = (1 - b / 2) * (1 - x) * ∑ i ∈ range (N + 1), ((1 - b) * x) ^ i := by
  simp [hPoly, eval_geomPoly]

theorem hPoly_circle {b : ℝ} (hb1 : b ≤ 1) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (hPoly b N)‖ ≤ 1 + (1 - b) ^ (N + 1) := by
  have e : aeval z (hPoly b N) = (((1 - b / 2 : ℝ) : ℂ) * (1 - z)) *
      ∑ i ∈ range (N + 1), (((1 - b : ℝ) : ℂ) * z) ^ i := by
    simp only [hPoly, map_mul, map_sub, map_one, aeval_C, aeval_X, aeval_geomPoly,
      Complex.coe_algebraMap]
    push_cast
    ring
  rw [e]
  refine (circle_geom _ _ (circle_h b hz) (N + 1)).trans_eq ?_
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem hPoly_val {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) {p : ℝ} (hp : 0 < p) (hpb : p ≤ b) :
    0 ≤ eval (1 - p) (hPoly b N) ∧ eval (1 - p) (hPoly b N) ≤ 1 / 2 := by
  rw [eval_hPoly]
  set w := (1 - b) * (1 - p) with hw
  have hw0 : 0 ≤ w := mul_nonneg (by linarith) (by linarith)
  have hw1 : 0 < 1 - w := by rw [hw]; nlinarith
  have hS0 : 0 ≤ ∑ i ∈ range (N + 1), w ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hw0 i
  have hS1 : (∑ i ∈ range (N + 1), w ^ i) * (1 - w) ≤ 1 := by
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hw0 (N + 1)]
  have hc : 0 ≤ (1 - b / 2) * (1 - (1 - p)) := mul_nonneg (by linarith) (by linarith)
  refine ⟨mul_nonneg hc hS0, le_of_mul_le_mul_right ?_ hw1⟩
  have h1 := mul_le_mul_of_nonneg_left hS1 hc
  have h2 : (1 - b / 2) * (1 - (1 - p)) ≤ 1 / 2 * (1 - w) := by rw [hw]; nlinarith
  calc (1 - b / 2) * (1 - (1 - p)) * (∑ i ∈ range (N + 1), w ^ i) * (1 - w)
      = (1 - b / 2) * (1 - (1 - p)) * ((∑ i ∈ range (N + 1), w ^ i) * (1 - w)) := by ring
    _ ≤ (1 - b / 2) * (1 - (1 - p)) * 1 := h1
    _ ≤ _ := by rw [mul_one]; exact h2

/-- (S1), in the form "for all large `n`". -/
theorem poly_S1 (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ n, N ≤ n →
      ∑ a ∈ range n, c a ^ 2 ≤ k * b + ε ∧
      ∀ p : ℝ, 0 < p → p ≤ b → |1 - ∑ a ∈ range n, c a * (1 - p) ^ a| ≤ (1 / 2) ^ k := by
  have hβ0 : 0 ≤ 1 - b := by linarith
  have ht0 : Filter.Tendsto (fun N : ℕ => (1 - b) ^ (N + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 (by linarith)).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hc : Continuous fun x : ℝ => ((1 + x) ^ k) ^ 2 - 1 := by fun_prop
  have ht := (hc.tendsto 0).comp ht0
  have hlt : ((1 + (0 : ℝ)) ^ k) ^ 2 - 1 < ε := by simpa using hε
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const hlt).exists
  simp only [Function.comp_apply] at hN
  refine ⟨(1 - hPoly b N ^ k).natDegree + 1, (1 - hPoly b N ^ k).coeff, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [sqsum_one_sub]
    have h1 := sqsum_le_of_circle (hPoly b N ^ k) (κ := (1 + (1 - b) ^ (N + 1)) ^ k)
      (fun z hz => by
        rw [map_pow, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPoly_circle hb1 N hz) k) (d + 1)
    have h0 : (hPoly b N ^ k).coeff 0 = (1 - b / 2) ^ k := by
      rw [coeff_zero_eq_eval_zero, eval_pow, hPoly, eval_mul, eval_zero_geomPoly]
      simp
    have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(b / 2) by linarith) k
    rw [← sub_eq_add_neg] at hB
    rw [h0]
    linarith
  · intro p hp hpb
    rw [← eval_eq_sum_range' (by omega : (1 - hPoly b N ^ k).natDegree < d + 1)]
    obtain ⟨h1, h2⟩ := hPoly_val hb0 hb1 N hp hpb
    rw [eval_sub, eval_one, eval_pow, sub_sub_cancel, abs_of_nonneg (pow_nonneg h1 k)]
    exact pow_le_pow_left₀ h1 h2 k

/-- `(z_a - z) ∑_{i ≤ N} (z_a z)^i` with `z_a = 1 - p`. -/
noncomputable def facPoly (p : ℝ) (N : ℕ) : ℝ[X] := (C (1 - p) - X) * geomPoly (1 - p) N

theorem eval_facPoly (p : ℝ) (N : ℕ) (x : ℝ) :
    eval x (facPoly p N) = ((1 - p) - x) * ∑ i ∈ range (N + 1), ((1 - p) * x) ^ i := by
  simp [facPoly, eval_geomPoly]

theorem facPoly_circle {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (facPoly p N)‖ ≤ 1 + (1 - p) ^ (N + 1) := by
  have e : aeval z (facPoly p N) = (((1 - p : ℝ) : ℂ) - z) *
      ∑ i ∈ range (N + 1), (((1 - p : ℝ) : ℂ) * z) ^ i := by
    simp only [facPoly, map_mul, map_sub, aeval_C, aeval_X, aeval_geomPoly,
      Complex.coe_algebraMap]
    push_cast
    ring
  rw [e]
  refine (circle_geom _ _ (circle_blaschke _ hz) (N + 1)).trans_eq ?_
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem one_sub_prod_le (s : Finset ℝ) (u : ℝ → ℝ) (h : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1) :
    1 - ∏ p ∈ s, u p ≤ ∑ p ∈ s, (1 - u p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hs : ∀ p ∈ s, 0 ≤ u p ∧ u p ≤ 1 := fun p hp => h p (mem_insert_of_mem hp)
    have h1 := ih hs
    have h2 : ∏ p ∈ s, u p ≤ 1 := Finset.prod_le_one₀ (fun p hp => (hs p hp).1) fun p hp => (hs p hp).2
    obtain ⟨h3, h4⟩ := h a (mem_insert_self a s)
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h2)]

/-- (S2), in the form "for all large `n`". -/
theorem poly_S2 (Z : Finset ℝ) (hZ : ∀ p ∈ Z, 0 < p ∧ p ≤ 1) (b : ℝ) (hb : ∀ p ∈ Z, p ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ n, N ≤ n →
      ∑ a ∈ range n, c a ^ 2 ≤ 2 * Z.card * b + ε ∧
      ∀ p ∈ Z, ∑ a ∈ range n, c a * (1 - p) ^ a = 1 := by
  have ht0 : ∀ p ∈ Z, Filter.Tendsto (fun N : ℕ => (1 - p) ^ (N + 1)) Filter.atTop (nhds 0) :=
    fun p hp => (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [(hZ p hp).2])
      (by linarith [(hZ p hp).1])).comp (Filter.tendsto_add_atTop_nat 1)
  have ht : Filter.Tendsto (fun N : ℕ => (∏ p ∈ Z, (1 + (1 - p) ^ (N + 1))) ^ 2 - 1)
      Filter.atTop (nhds ((∏ p ∈ Z, (1 + (0 : ℝ))) ^ 2 - 1)) :=
    ((tendsto_finsetProd Z fun p hp => (ht0 p hp).const_add 1).pow 2).sub_const 1
  have hlt : (∏ p ∈ Z, (1 + (0 : ℝ))) ^ 2 - 1 < ε := by simpa using hε
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const hlt).exists
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = ∏ p ∈ Z, (1 - p) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ∏ p ∈ Z, (1 + (1 - p) ^ (N + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ[X], G = C B0 * ∏ p ∈ Z, facPoly p N := ⟨_, rfl⟩
  rw [← hκ] at hN
  have hB00 : 0 ≤ B0 := hB0 ▸ Finset.prod_nonneg fun p hp => by linarith [(hZ p hp).2]
  have hB01 : B0 ≤ 1 := hB0 ▸ Finset.prod_le_one₀ (fun p hp => by linarith [(hZ p hp).2])
    fun p hp => by linarith [(hZ p hp).1]
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have : ∏ _p ∈ Z, (1 : ℝ) ≤ ∏ p ∈ Z, (1 + (1 - p) ^ (N + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
        linarith [pow_nonneg (show (0 : ℝ) ≤ 1 - p by linarith [(hZ p hp).2]) (N + 1)]
    simpa using this
  refine ⟨(1 - G).natDegree + 1, (1 - G).coeff, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [sqsum_one_sub]
    have h1 := sqsum_le_of_circle G (κ := B0 * κ)
      (fun z hz => by
        rw [hG, map_mul, aeval_C, map_prod, norm_mul, norm_prod, Complex.coe_algebraMap,
          Complex.norm_real, Real.norm_of_nonneg hB00, hκ]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          fun p hp => facPoly_circle (hZ p hp).2 N hz) hB00) (d + 1)
    have h0 : G.coeff 0 = B0 * B0 := by
      rw [coeff_zero_eq_eval_zero, hG, eval_mul, eval_C, eval_prod]
      congr 1
      rw [hB0]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [facPoly, eval_mul, eval_zero_geomPoly]
      simp
    have h2 : 1 - B0 * B0 ≤ 2 * Z.card * b := by
      rw [hB0, ← Finset.prod_mul_distrib]
      refine (one_sub_prod_le Z (fun p => (1 - p) * (1 - p)) fun p hp => ?_).trans ?_
      · obtain ⟨h3, h4⟩ := hZ p hp
        exact ⟨mul_self_nonneg _, by nlinarith⟩
      · refine (Finset.sum_le_card_nsmul Z _ (2 * b) fun p hp => ?_).trans_eq ?_
        · nlinarith [(hZ p hp).1, hb p hp]
        · rw [nsmul_eq_mul]
          ring
    have h3 : B0 ^ 2 * (κ ^ 2 - 1) ≤ 1 * (κ ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by nlinarith)
    rw [h0]
    nlinarith
  · intro p hp
    rw [← eval_eq_sum_range' (by omega : (1 - G).natDegree < d + 1), eval_sub, eval_one, hG,
      eval_mul, eval_prod, Finset.prod_eq_zero hp (by rw [eval_facPoly, sub_self, zero_mul]),
      mul_zero, sub_zero]

/-- (S1) as a plain existence statement. -/
theorem poly_S1_exists : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (c : ℕ → ℝ),
      ∑ a ∈ Finset.range n, c a ^ 2 ≤ k * b + ε ∧
      ∀ p : ℝ, 0 < p → p ≤ b → |1 - ∑ a ∈ Finset.range n, c a * (1 - p) ^ a| ≤ (1 / 2) ^ k := by
  intro b hb0 hb1 k _ ε hε
  obtain ⟨N, c, h⟩ := poly_S1 b hb0 hb1 k ε hε
  exact ⟨N, c, h N le_rfl⟩

/-- (S2) as a plain existence statement. -/
theorem poly_S2_exists : ∀ (Z : Finset ℝ), (∀ p ∈ Z, 0 < p ∧ p ≤ 1) → ∀ b : ℝ,
    (∀ p ∈ Z, p ≤ b) → ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : ℕ → ℝ),
      ∑ a ∈ Finset.range n, c a ^ 2 ≤ 2 * Z.card * b + ε ∧
      ∀ p ∈ Z, ∑ a ∈ Finset.range n, c a * (1 - p) ^ a = 1 := by
  intro Z hZ b hb ε hε
  obtain ⟨N, c, h⟩ := poly_S2 Z hZ b hb ε hε
  exact ⟨N, c, h N le_rfl⟩

end Polys

/-! ## Theorem 3 -/

section Theorem3

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

theorem le_of_forall_pos_cont {x : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ ε, 0 < ε → x ≤ f ε) : x ≤ f 0 :=
  ge_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi 0)) h)

theorem le_sq_sqrt (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [Real.sq_sqrt h]
  · exact h.trans (sq_nonneg _)

/-- The square-root bound for `0 < b ≤ 1`. -/
theorem unrestricted_sqrt_aux (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) (k : ℕ) :
    Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (k * b * klDiv μ (prodLaw P)) + (1 / 2) ^ k * Real.sqrt (b * Dstar μ P) := by
  have key : ∀ ε, 0 < ε → Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt ((k * b + ε) * klDiv μ (prodLaw P)) +
        (1 / 2) ^ k * Real.sqrt (b * Dstar μ P) := by
    intro ε hε
    obtain ⟨N, c, h⟩ := poly_S1 b hb0 hb1 k ε hε
    obtain ⟨h1, h2⟩ := h N le_rfl
    exact serial_core 𝒜 hP hμ hac N (fun _ => c) (fun _ => h1) (by positivity) hb0.le
      (fun x hx j hj hl => h2 _ hl (hb x hx j hj)) hb
  have h0 := le_of_forall_pos_cont (f := fun ε => Real.sqrt ((k * b + ε) * klDiv μ (prodLaw P)) +
        (1 / 2) ^ k * Real.sqrt (b * Dstar μ P)) (by fun_prop) key
  simp only [add_zero] at h0
  exact h0

/-- Theorem 3: `√𝓛 ≤ √(k b D) + 2^{-k} √(b D_*)` for every integer `k ≥ 1`. -/
theorem unrestricted_sqrt (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (k * b * klDiv μ (prodLaw P)) + (1 / 2) ^ k * Real.sqrt (b * Dstar μ P) := by
  have hD0 := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  have hDs := Dstar_nonneg hP hμ hac
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases hb0.eq_or_lt with h0 | h0
  · have h := serial_core 𝒜 hP hμ hac 0 (fun _ _ => 0) (A₀ := 0) (η := 0) (b := b)
      (fun _ => by simp) le_rfl hb0
      (fun x hx j hj hl => absurd (hb x hx j hj) (not_le.mpr (h0 ▸ hl))) hb
    rw [zero_mul, zero_mul, Real.sqrt_zero, add_zero] at h
    exact h.trans (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  · have h := unrestricted_sqrt_aux 𝒜 hP hμ hac (lt_min h0 one_pos) (min_le_right b 1)
      (fun x hx j hj => le_min (hb x hx j hj) (load_le_one' 𝒜 j x)) k
    refine h.trans (add_le_add (Real.sqrt_le_sqrt ?_)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left b 1) hkpos.le) hD0
    · exact mul_le_mul_of_nonneg_right (min_le_left b 1) hDs

/-- Theorem 3: `𝓛 = O(b ln(W+1)) D`, with the explicit constant 8. -/
theorem unrestricted_log (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤
      8 * b * Real.log ((Fintype.card ι : ℝ) + 1) * klDiv μ (prodLaw P) := by
  have hD0 := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  have hDs := Dstar_nonneg hP hμ hac
  have hDsle := Dstar_le hP hμ hac
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hW | hW
  · have hD : klDiv μ (prodLaw P) = 0 := by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hW
      unfold klDiv
      refine Finset.sum_eq_zero fun x _ => ?_
      have h1 : μ x = 1 := by
        have h := hμ.2
        rwa [Fintype.sum_subsingleton _ x] at h
      have h2 : prodLaw P x = 1 := by simp [prodLaw]
      rw [h1, h2]
      simp
    have hDs0 : Dstar μ P = 0 := by
      rw [hD, mul_zero] at hDsle
      exact le_antisymm hDsle hDs
    have h := unrestricted_sqrt 𝒜 hP hμ hac hb0 hb 1 le_rfl
    rw [hD, hDs0, mul_zero, mul_zero, Real.sqrt_zero, mul_zero, add_zero] at h
    have hs : Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) = 0 := le_antisymm h (Real.sqrt_nonneg _)
    have h3 := le_sq_sqrt (𝒜.transcriptDiv μ (prodLaw P))
    rw [hs] at h3
    rw [hD, mul_zero]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = Nat.clog 4 (Fintype.card ι + 1) := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := hk ▸ Nat.clog_pos (by norm_num) (by omega)
    have hk4 : Fintype.card ι + 1 ≤ 4 ^ k := hk ▸ Nat.le_pow_clog (by norm_num) _
    have hk4' : 4 ^ (k - 1) < Fintype.card ι + 1 :=
      hk ▸ Nat.pow_pred_clog_lt_self 4 (by omega)
    have h := unrestricted_sqrt 𝒜 hP hμ hac hb0 hb k hk1
    have hWr : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hW
    -- the second term
    have hq : ((1 / 2 : ℝ) ^ k) ^ 2 * 4 ^ k = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
      norm_num
    have hq0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
    have hW4 : (Fintype.card ι : ℝ) ≤ 4 ^ k := by
      have : ((Fintype.card ι + 1 : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hk4
      push_cast at this
      linarith
    have hv : ((1 / 2 : ℝ) ^ k * Real.sqrt (b * Dstar μ P)) ^ 2 ≤ b * klDiv μ (prodLaw P) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hb0 hDs)]
      have h1 : ((1 / 2 : ℝ) ^ k) ^ 2 * (b * Dstar μ P) ≤
          ((1 / 2 : ℝ) ^ k) ^ 2 * (b * ((Fintype.card ι : ℝ) * klDiv μ (prodLaw P))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDsle hb0) hq0
      have h2 : ((1 / 2 : ℝ) ^ k) ^ 2 * (Fintype.card ι : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hW4 hq0).trans_eq hq
      have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hb0 hD0)
      linarith
    have hu : Real.sqrt (k * b * klDiv μ (prodLaw P)) ^ 2 = k * b * klDiv μ (prodLaw P) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hb0) hD0)
    have hL : 𝒜.transcriptDiv μ (prodLaw P) ≤ (2 * k + 2) * (b * klDiv μ (prodLaw P)) := by
      have h1 := le_sq_sqrt (𝒜.transcriptDiv μ (prodLaw P))
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      nlinarith [sq_nonneg (Real.sqrt (k * b * klDiv μ (prodLaw P)) -
        (1 / 2 : ℝ) ^ k * Real.sqrt (b * Dstar μ P))]
    -- the logarithm
    have hl2 := Real.log_two_gt_d9
    have hlog1 : Real.log 2 ≤ Real.log ((Fintype.card ι : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : ((k : ℝ) - 1) * (2 * Real.log 2) ≤ Real.log ((Fintype.card ι : ℝ) + 1) := by
      have h1 : ((4 : ℝ) ^ (k - 1)) ≤ (Fintype.card ι : ℝ) + 1 := by
        have : ((4 ^ (k - 1) : ℕ) : ℝ) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk4'.le
        push_cast at this
        exact this
      have h2 := Real.log_le_log (by positivity) h1
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [Real.log_pow, Nat.cast_sub hk1, h4] at h2
      exact_mod_cast h2
    have hfin : (2 * (k : ℝ) + 2) ≤ 8 * Real.log ((Fintype.card ι : ℝ) + 1) := by
      have hlpos : (0 : ℝ) < Real.log 2 := by linarith
      have hL0 : 0 ≤ Real.log ((Fintype.card ι : ℝ) + 1) := by linarith
      refine le_of_mul_le_mul_right ?_ hlpos
      have h5 := mul_le_mul_of_nonneg_left (show (5 / 8 : ℝ) ≤ Real.log 2 by linarith) hL0
      nlinarith
    calc 𝒜.transcriptDiv μ (prodLaw P) ≤ (2 * k + 2) * (b * klDiv μ (prodLaw P)) := hL
      _ ≤ 8 * Real.log ((Fintype.card ι : ℝ) + 1) * (b * klDiv μ (prodLaw P)) :=
          mul_le_mul_of_nonneg_right hfin (mul_nonneg hb0 hD0)
      _ = _ := by ring

/-- Theorem 3: if each `p_j` takes at most `M` distinct positive values on `supp μ`, then
`𝓛 ≤ 2 M b D`. -/
theorem unrestricted_values (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) (M : ℕ)
    (hM : ∀ j, Stochastic P j →
      (((Finset.univ.filter fun x => 0 < μ x).image (𝒜.load j)).filter fun v => 0 < v).card ≤ M) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ 2 * M * b * klDiv μ (prodLaw P) := by
  have hD0 := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  obtain ⟨b', hb'⟩ : ∃ b', b' = min b 1 := ⟨_, rfl⟩
  have hb'0 : 0 ≤ b' := hb' ▸ le_min hb0 zero_le_one
  have hb'b : b' ≤ b := hb' ▸ min_le_left b 1
  have hbl : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b' :=
    fun x hx j hj => hb' ▸ le_min (hb x hx j hj) (load_le_one' 𝒜 j x)
  have key : ∀ ε, 0 < ε → Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt ((2 * M * b' + ε) * klDiv μ (prodLaw P)) + 0 * Real.sqrt (b' * Dstar μ P) := by
    intro ε hε
    have hA0 : 0 ≤ 2 * M * b' + ε := by positivity
    have hex : ∀ j, ∃ (N : ℕ) (c : ℕ → ℝ), ∀ n, N ≤ n →
        ∑ a ∈ range n, c a ^ 2 ≤ 2 * M * b' + ε ∧
        (Stochastic P j → ∀ x, 0 < μ x → 0 < 𝒜.load j x →
          ∑ a ∈ range n, c a * (1 - 𝒜.load j x) ^ a = 1) := by
      intro j
      by_cases hj : Stochastic P j
      · have hZmem : ∀ p ∈ ((Finset.univ.filter fun x => 0 < μ x).image (𝒜.load j)).filter
            fun v => 0 < v, 0 < p ∧ p ≤ 1 ∧ p ≤ b' := by
          intro p hp
          rw [mem_filter, mem_image] at hp
          obtain ⟨⟨x, hx, rfl⟩, hp0⟩ := hp
          rw [mem_filter] at hx
          exact ⟨hp0, load_le_one' 𝒜 j x, hbl x hx.2 j hj⟩
        obtain ⟨N, c, h⟩ := poly_S2 _ (fun p hp => ⟨(hZmem p hp).1, (hZmem p hp).2.1⟩) b'
          (fun p hp => (hZmem p hp).2.2) ε hε
        refine ⟨N, c, fun n hn => ⟨(h n hn).1.trans ?_, fun _ x hx hl => (h n hn).2 _ ?_⟩⟩
        · have hc : ((((Finset.univ.filter fun x => 0 < μ x).image (𝒜.load j)).filter
              fun v => 0 < v).card : ℝ) ≤ M := Nat.cast_le.mpr (hM j hj)
          have := mul_le_mul_of_nonneg_right hc hb'0
          linarith
        · rw [mem_filter, mem_image]
          exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩, hl⟩
      · exact ⟨0, fun _ => 0, fun n _ => ⟨by simpa using hA0, fun h => absurd h hj⟩⟩
    choose N c hc using hex
    refine serial_core 𝒜 hP hμ hac (univ.sup N) c
      (fun j => (hc j _ (Finset.le_sup (mem_univ j))).1) le_rfl hb'0 (fun x hx j hj hl => ?_) hbl
    rw [(hc j _ (Finset.le_sup (mem_univ j))).2 hj x hx hl]
    simp
  have h0 := le_of_forall_pos_cont
    (f := fun ε => Real.sqrt ((2 * M * b' + ε) * klDiv μ (prodLaw P)) +
      0 * Real.sqrt (b' * Dstar μ P)) (by fun_prop) key
  simp only [add_zero, zero_mul] at h0
  calc 𝒜.transcriptDiv μ (prodLaw P) ≤ Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ^ 2 :=
        le_sq_sqrt _
    _ ≤ Real.sqrt (2 * M * b' * klDiv μ (prodLaw P)) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2
    _ = 2 * M * b' * klDiv μ (prodLaw P) := Real.sq_sqrt (by positivity)
    _ ≤ 2 * M * b * klDiv μ (prodLaw P) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb'b (by positivity)) hD0

end Theorem3

end AdaptiveSearch

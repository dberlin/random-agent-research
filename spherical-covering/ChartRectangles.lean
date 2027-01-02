module

public import ChartBoxes
public import ChartExitBounds
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace SphericalCovering.ChartGaussian.Direct.Rect

open Finset Module Real Graph Envelope TestData
open scoped Classical
noncomputable section

variable {n : ℕ} {A : Fin n → Fin n → ℝ}

private theorem cs (f g : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f i j * g i j)^2 ≤ (∑ i, ∑ j, f i j ^ 2) * ∑ i, ∑ j, g i j ^ 2 := by
  simpa only [Fintype.sum_prod_type] using sum_mul_sq_le_sq_mul_sq
    (univ : Finset (Fin n × Fin n)) (fun p => f p.1 p.2) (fun p => g p.1 p.2)

private theorem total_cs (x : Fin n → ℝ) : (∑ i, x i)^2 ≤ n * ∑ i, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) x

/-- Squared norm of the off-diagonal row projection. This one estimate also
controls fourth moments of a zero-sum vector, without an extremizer argument. -/
theorem projection (hn : (2 : ℝ) < n) (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 0) :
    2 * (∑ i, r A i ^ 2) - (∑ i, r A i)^2 / (n - 1 : ℝ) ≤
      (n - 2 : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
  let a := (∑ i, r A i) / (n - 1 : ℝ)
  let v := fun i => r A i - a/2
  have h₁ : 0 < (n - 1 : ℝ) := by linarith
  have h₂ := sub_pos.mpr hn
  have hv : 2 * (∑ i, v i) = (n - 2 : ℝ) * a := by
    simp only [v, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, a]
    field_simp; ring
  have h (i j) : 0 ≤ (n - 2 : ℝ)^2 * A i j ^ 2 - 2*(n - 2 : ℝ)*(A i j * v i) -
      2*(n - 2 : ℝ)*(A i j * v j) + v i ^ 2 + v j ^ 2 + 2*(v i*v j) -
      (if i = j then 4*v i ^ 2 else 0) := by
    by_cases hij : i = j
    · rw [hij, hd, ite_eq_left rfl]; exact le_of_eq (by ring)
    · rw [ite_eq_right hij]; linarith only [sq_nonneg ((n-2 : ℝ)*A i j - v i - v j)]
  have hc : (∑ i, ∑ j, A i j * v j) = ∑ i, ∑ j, A i j * v i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have e := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ => h i j
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hc, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true] at e
  simp only [← sum_mul] at e
  have hvv : (∑ i, v i ^ 2) = (∑ i, r A i ^ 2) - (∑ i, r A i) * a + n*(a/2)^2 := by
    simp only [v, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrv : (∑ i, (∑ j, A i j) * v i) = (∑ i, r A i ^ 2) - (∑ i, r A i) * (a/2) := by
    simp only [v, r, mul_sub, ← sq, sum_sub_distrib, ← sum_mul]
  rw [hvv, hrv, show (∑ i, v i) = (n - 2 : ℝ) * a / 2 by linarith only [hv]] at e
  have ha : (n - 1 : ℝ)*a = ∑ i, r A i := by unfold a; field_simp
  rw [show (∑ i, r A i)^2 / (n - 1 : ℝ) = (∑ i, r A i)*a by unfold a; ring]
  apply le_of_mul_le_mul_left _ h₂
  linarith only [e, congrArg (fun z => z * (n-2 : ℝ) * a) ha]

def c (n : ℕ) := (n - 2 : ℝ) / √(n * (n - 1 : ℝ))

theorem fourth (hn : (2 : ℝ) < n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (∑ i, x i ^ 4) - (∑ i, x i^2)^2 / n ≤ c n ^ 2 * (∑ i, x i^2)^2 := by
  let F := fun i j => x i*x j - (if i = j then x i^2 else 0)
  have hs (i j) : F i j = F j i := by
    unfold F; by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij, mul_comm]
  have hd (i) : F i i = 0 := by simp [F, sq]
  have hr (i) : r F i = -(x i ^ 2) := by simp [r, F, sum_sub_distrib, ← mul_sum, hx]
  have he (i j) : F i j ^ 2 = x i ^ 2 * x j ^ 2 - (if i = j then x i ^ 4 else 0) := by
    by_cases hij : i = j
    · rw [hij, hd, ite_eq_left rfl]; ring
    · simp [F, hij, mul_pow]
  have e := projection hn hs hd
  simp only [hr, he, neg_sq, sum_neg_distrib, ← pow_mul, Nat.reduceMul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_mul] at e
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [c, div_pow, sq_sqrt (by positivity)]
  field_simp at e ⊢
  linarith only [e]

theorem H4_le (hn : (4 : ℝ) ≤ n) (h : Normalized A) :
    |H4 A| ≤ min (D A - P4 A) (min (1 - P4 A/2) ((n - 2 : ℝ)/(n - 1 : ℝ))) := by
  refine le_min h.abs_H4_le (le_min h.H4_refined ?_)
  have h1 : 0 < (n - 1 : ℝ) := by linarith
  have e := projection (n := n) (A := fun i j => A i j^2) (by linarith)
    (fun i j => by rw [h.symm i j]) (by simp [h.diag])
  change 2 * D A - (∑ i, d A i)^2 / (n - 1 : ℝ) ≤ _ at e
  simp only [h.sum_d, ← pow_mul, Nat.reduceMul] at e
  change 2 * D A - 2^2 / (n - 1 : ℝ) ≤ (n - 2 : ℝ) * P4 A at e
  rcases le_total (P4 A) (2 / (n - 1 : ℝ)) with hp | hp
  · have ht := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hn)
    field_simp at e ht ⊢
    linarith only [e, ht, mul_le_mul_of_nonneg_right h.abs_H4_le h1.le]
  · field_simp at hp ⊢
    linarith only [hp, mul_le_mul_of_nonneg_right h.H4_refined h1.le]

private theorem cs_abs {x y : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∑ i, x i ^ 2 ≤ a ^ 2) (hy : ∑ i, y i ^ 2 ≤ b ^ 2) : |∑ i, x i*y i| ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [sq_abs, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private theorem center_sum (hn : (0 : ℝ) < n) (x : Fin n → ℝ) : ∑ i, center x i = 0 := by
  simp only [center, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

private theorem variance (hn : (0 : ℝ) < n) (h : Normalized A) :
    (∑ i, center (d A) i ^ 2) = D A - 4 / (n : ℝ) := by
  rw [center_norm hn, h.sum_d, D]; norm_num

theorem c1_le (h : Normalized A) : |∑ i, ∑ j, A i j ^ 3| ≤ √(2 * P4 A) := by
  have e := cs A (fun i j => A i j ^ 2)
  simp only [h.norm, ← pow_mul, Nat.reduceMul, ← pow_succ'] at e
  exact (Real.le_sqrt (abs_nonneg _) (mul_nonneg (by norm_num) (P4_nonneg A))).mpr
    (by rw [sq_abs]; exact e)

theorem c2_le (hn : (0 : ℝ) < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    |∑ i, d A i * r A i| ≤ √(D A - 4 / (n : ℝ)) * rho A := by
  rw [← variance hn h]
  have e := cs_abs (x := center (d A)) (y := r A) (sqrt_nonneg (∑ i, center (d A) i ^ 2))
    (rho_nonneg A) (sq_sqrt (by positivity)).ge (rho_sq A).ge
  simpa only [center, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero] using e

theorem c3_le (hn : (2 : ℝ) < n) (hz : ∑ i, r A i = 0) :
    |∑ i, r A i ^ 3| ≤ c n * rho A ^ 3 := by
  have ht := sub_pos.mpr hn
  have hc : 0 ≤ c n := div_nonneg ht.le (sqrt_nonneg _)
  have hρ := rho_nonneg A
  let x := fun i => r A i ^ 2
  have hx : (∑ i, center x i ^ 2) ≤ (c n * rho A ^ 2) ^ 2 := by
    rw [center_norm (by linarith : (0 : ℝ) < n), mul_pow, rho_sq]
    simpa only [x, ← pow_mul, Nat.reduceMul] using fourth hn (r A) hz
  have e := cs_abs (by positivity) hρ hx (rho_sq A).ge
  simp only [center, x, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero,
    ← pow_succ, mul_assoc] at e
  exact e

theorem c4_le (h : Normalized A) : |∑ i, cubeDiag A i| ≤ √(2 * (4 - 3*D A + P4 A)) := by
  let f := fun i j => square A i j - (if i = j then d A i else 0)
  have sd (i) : square A i i = d A i := by simp only [square, d, sq]
  have he (i j) : f i j ^ 2 = square A i j ^ 2 - if i = j then d A i ^ 2 else 0 := by
    by_cases hij : i = j
    · simp [f, hij, sd]
    · simp [f, hij]
  have hf (i j) : A i j * f i j = A i j * square A i j := by
    by_cases hij : i = j
    · simp [hij, h.diag]
    · simp [f, hij]
  have e := cs A f
  simp only [he, hf, h.norm, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true] at e
  change (∑ i, cubeDiag A i) ^ 2 ≤ 2 * (H8 A - D A) at e
  have hh : (∑ i, cubeDiag A i)^2 ≤ 2 * (4 - 3*D A + P4 A) := by linarith only [e, h.H8_refined]
  rw [Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans hh), sq_abs]
  exact hh

private theorem pair_le (hn : (2 : ℝ) < n) {x : Fin n → ℝ} (hx : (∑ i, x i) = 0)
    {a b : Fin n} (hab : a ≠ b) :
    2 * x a * x b ≤ (n - 2 : ℝ) / n * ∑ i, x i ^ 2 := by
  let s := (univ.erase a).erase b
  have hc : (s.card : ℝ) = n - 2 := by
    have h2 : 2 < n := by exact_mod_cast hn
    simp only [s, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have he (f : Fin n → ℝ) : (∑ i ∈ s, f i) = (∑ i, f i) - f a - f b := by
    rw [eq_sub_iff_add_eq, show s = _ from rfl,
      sum_erase_add _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), eq_sub_iff_add_eq,
      sum_erase_add _ _ (mem_univ a)]
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc] at h
  rw [he, he, hx] at h
  have hn0 : 0 < (n : ℝ) := by linarith
  field_simp
  linarith only [h, mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1) (sq_nonneg (x a - x b))]

theorem H6_le (hn : (2 : ℝ) < n) (h : Normalized A) (hz : (∑ i, r A i) = 0) :
    H6 A ≤ (n - 2 : ℝ) / n * rho A ^ 2 := by
  have e : 2 * H6 A ≤ (∑ i, ∑ j, A i j ^ 2) * ((n - 2 : ℝ) / n * rho A ^ 2) := by
    unfold H6; rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij, h.diag]
    rw [rho_sq]
    linarith only [mul_le_mul_of_nonneg_left (pair_le hn hz hij) (sq_nonneg (A i j))]
  rw [h.norm] at e
  linarith only [e]

theorem H7_range (hn : 1 < n) (h : Normalized A) :
    rho A ^ 4 / (n * (n - 1 : ℝ)) ≤ H7 A ∧ H7 A ≤ min 1 (√(D A)) * rho A ^ 2 := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h2 := sub_pos.mpr h1
  constructor
  · have hh : (∑ i, (r A i ^ 2)^2) ≤ (n - 1 : ℝ) * H7 A := by
      unfold H7; rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have cs := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1 : ℝ)) (A i)
      have he : r A i ^ 2 ≤ (n - 1 : ℝ) * d A i := by
        simpa [r, d, h.diag, card_erase_of_mem (mem_univ i), Nat.cast_sub (by omega : 1 ≤ n)] using cs
      rw [sq (r A i ^ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
    rw [div_le_iff₀ (by positivity), show rho A ^ 4 = (rho A ^ 2)^2 by ring, rho_sq]
    linarith only [total_cs (fun i => r A i ^ 2), mul_le_mul_of_nonneg_left hh h0.le]
  · rw [rho_sq, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_min (h.d_le_one i) ?_) (sq_nonneg _)
    exact (Real.le_sqrt (d_nonneg _ _) (show 0 ≤ D A by unfold D; positivity)).mpr
      (single_le_sum (f := fun i => d A i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem H9_le (hn : 1 < n) (h : Normalized A) :
    |H9 A| ≤ √(2 * (n - 2 : ℝ) * (D A - D A ^ 2 / 2) / (n - 1 : ℝ)) * rho A := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h0 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have h2 := sub_pos.mpr h1
  have h3 := sub_nonneg.mpr h0
  have hd : D A^2 / 2 ≤ ∑ i, d A i ^ 3 := by
    have hq := sum_nonneg (s := univ) fun i _ =>
      mul_nonneg (d_nonneg A i) (sq_nonneg (d A i - D A / 2))
    have he (i) : d A i * (d A i - D A / 2)^2 =
        d A i ^ 3 - d A i ^ 2 * D A + d A i * (D A/2)^2 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, h.sum_d] at hq
    unfold D at *
    linarith only [hq]
  have e : (∑ i, cubeDiag A i ^ 2) ≤ 2 * (n - 2 : ℝ) * (D A - D A ^ 2 / 2) / (n - 1 : ℝ) := by
    have hi (i) : cubeDiag A i ^ 2 ≤ 2 * (n - 2 : ℝ) * (d A i ^ 2 - d A i ^ 3) / (n - 1 : ℝ) := by
      have hi := sub_nonneg.mpr (h.d_le_one i)
      have hh := pow_le_pow_left₀ (abs_nonneg _) (h.cubeDiag_refined hn i) 2
      rw [sq_abs, mul_pow, sq_sqrt (by positivity)] at hh
      refine hh.trans (le_of_eq ?_); ring
    have e := sum_le_sum (s := univ) fun i _ => hi i
    rw [← sum_div, ← mul_sum, sum_sub_distrib] at e
    exact e.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hd _) (by positivity)) h2.le)
  apply cs_abs (sqrt_nonneg _) (rho_nonneg A) _ (rho_sq A).ge
  rwa [sq_sqrt ((sum_nonneg fun _ _ => sq_nonneg _).trans e)]

def k₀ (n : ℕ) (D P ρ : ℝ) :=
  min (kappa n ρ) (min (√(√(4 - 2*D + P))) (√(2 - P/2)))

private def quad (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, A i j * (x i * x j)

private theorem quad_sq (h : Normalized A) (x : Fin n → ℝ) :
    quad A x ^ 2 ≤ √(4 - 2*D A + P4 A) * (∑ i, x i ^ 2)^2 := by
  let y := fun i => ∑ j, A j i * x j
  have he : quad A x = ∑ i, y i * x i := by
    unfold quad y
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
  have he' : (∑ i, y i ^ 2) = ∑ i, ∑ j, square A i j * (x i*x j) := by
    unfold y square
    simp only [sq, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e := cs (square A) (fun i j => x i*x j)
  simp only [mul_pow, ← mul_sum, ← sum_mul, ← he'] at e
  have hq : 0 ≤ 4 - 2*D A + P4 A := (show 0 ≤ H8 A by unfold H8; positivity).trans h.H8_refined
  have ey : (∑ i, y i^2) ≤ √(4 - 2*D A + P4 A) * (∑ i, x i ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hq, sq (∑ i, x i ^ 2)]
    exact e.trans (mul_le_mul_of_nonneg_right h.H8_refined (by positivity))
  rw [he, sq (∑ i, x i^2), ← mul_assoc]
  exact (sum_mul_sq_le_sq_mul_sq univ y x).trans (mul_le_mul_of_nonneg_right ey (by positivity))

private theorem quad_entry (h : Normalized A) (x : Fin n → ℝ) :
    quad A x ^ 2 ≤ (2 - P4 A/2) * (∑ i, x i ^ 2)^2 := by
  let q := ∑ i, x i^2
  let z := quad A x
  let B := fun i j => A i j * q^2 - z * (x i * x j)
  have en : (∑ i, ∑ j, B i j ^ 2) = 2*q^4 - z^2*q^2 := by
    have he (i j) : B i j ^ 2 = A i j ^ 2 * q^4 - 2*q^2*z*(A i j * (x i*x j)) +
        z^2*(x i^2 * x j^2) := by unfold B; ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h.norm]
    unfold z quad q; ring
  have hq : 0 ≤ q := by unfold q; positivity
  rcases hq.eq_or_lt with hq0 | hq0
  · have hx := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hq0.symm
    have h0 (i) := sq_eq_zero_iff.mp (hx i (mem_univ i))
    simp [quad, h0]
  have hp : P4 A ≤ 2 * ((2*q^4 - z^2*q^2) / q^4) := by
    apply h.P4_le
    intro i j
    rw [le_div_iff₀ (by positivity), ← en]
    by_cases hij : i = j
    · rw [hij, h.diag]; simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]; positivity
    have hs (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : f i + f j ≤ ∑ i, f i := by
      rw [← sum_erase_add _ f (mem_univ j)]
      exact add_le_add_left (single_le_sum (fun k _ => hf k)
        (mem_erase.mpr ⟨hij, mem_univ i⟩)) _
    have hr (k) := hs (fun l => B k l^2) (fun _ => sq_nonneg _)
    have ht := hs (fun k => ∑ l, B k l^2) (fun _ => by positivity)
    refine le_trans ?_ ((add_le_add (hr i) (hr j)).trans ht)
    unfold B
    rw [h.diag, h.diag, h.symm j i]
    linarith only [sq_nonneg (A i j*q^2 - 2*z*x i*x j), sq_nonneg (z*(x i^2 - x j^2))]
  field_simp at hp
  change z ^ 2 ≤ (2 - P4 A/2)*q^2
  linarith only [hp]

private theorem k₀_nonneg (n : ℕ) (D P ρ : ℝ) : 0 ≤ k₀ n D P ρ :=
  le_min (sqrt_nonneg _) (le_min (sqrt_nonneg _) (sqrt_nonneg _))

theorem spectral_min (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    |∑ i, ∑ j, A i j * (x i*x j)| ≤ k₀ n (D A) (P4 A) (rho A) * (∑ i, x i ^ 2) := by
  have hm : 0 ≤ ∑ i, x i^2 := by positivity
  have hp : 0 ≤ 2 - P4 A/2 := by linarith only [P4_le_D A,h.D_le_two]
  unfold k₀
  rw [min_mul_of_nonneg _ _ hm, min_mul_of_nonneg _ _ hm]
  refine le_min (spectral hn h hz x hx) (le_min ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, sq_sqrt (sqrt_nonneg _)]
    exact quad_sq h x
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, sq_sqrt hp]
    exact quad_entry h x

theorem c5_le (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    |∑ i, r A i * Zr A i| ≤ k₀ n (D A) (P4 A) (rho A) * rho A ^ 2 := by
  simpa only [Zr, mul_sum, mul_left_comm, mul_assoc, mul_comm, rho_sq] using
    spectral_min hn h hz (r A) hz

private theorem zr_sum (h : Normalized A) : ∑ i, Zr A i = rho A^2 := by
  rw [rho_sq]; unfold Zr; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [h.symm _ i, ← sum_mul, r, sq]

private theorem centered_Zr (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    (∑ i, center (Zr A) i ^ 2) ≤ (k₀ n (D A) (P4 A) (rho A) * rho A)^2 := by
  let y := center (Zr A)
  let z := r A
  let k := k₀ n (D A) (P4 A) (rho A)
  let a := √(∑ i, y i ^ 2)
  let b := rho A
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy : ∑ i, y i = 0 := center_sum hn0 _
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 ≤ b := rho_nonneg A
  have hk : 0 ≤ k := k₀_nonneg _ _ _ _
  have ha2 : (∑ i, y i ^ 2) = a ^ 2 := (sq_sqrt (by positivity)).symm
  have hb2 : (∑ i, z i ^ 2) = b ^ 2 := (rho_sq A).symm
  change (∑ i, y i ^ 2) ≤ (k*b)^2
  rw [ha2]
  rcases hb.eq_or_lt with hb0 | hb0
  · have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp
      (hb2.trans (by rw [← hb0]; norm_num))
    have hr (i) : r A i = 0 := sq_eq_zero_iff.mp (h0 i (mem_univ i))
    rw [← ha2]
    simp [y, center, Zr, hr]
    positivity
  rcases ha.eq_or_lt with ha0 | ha0
  · rw [← ha0]; norm_num; positivity
  let p := fun i => b*y i + a*z i
  let m := fun i => b*y i - a*z i
  have hp : ∑ i, p i = 0 := by simp [p,z,sum_add_distrib,← mul_sum,hy,hz]
  have hm : ∑ i, m i = 0 := by simp [m,z,sum_sub_distrib,← mul_sum,hy,hz]
  have e := sub_le_sub (abs_le.mp (spectral_min hn h hz p hp)).2
    (abs_le.mp (spectral_min hn h hz m hm)).1
  have e1 (i j) : A i j * (p i * p j) - A i j * (m i * m j) =
      2*a*b*(y i * (A i j*z j)) + 2*a*b*(y j * (A i j*z i)) := by unfold p m; ring
  have e2 (i) : p i ^ 2 + m i ^ 2 = 2*b^2*y i^2 + 2*a^2*z i^2 := by unfold p m; ring
  have e3 : (∑ i, ∑ j, y j * (A i j*z i)) = ∑ i, ∑ j, y i * (A i j*z j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
  have e4 : (∑ i, ∑ j, y i * (A i j*z j)) = a^2 := by
    simp only [← mul_sum]
    change (∑ i, y i * Zr A i) = a^2
    have he (i) : y i * Zr A i = y i ^ 2 + y i * ((∑ j, Zr A j)/n) := by
      unfold y center; ring
    simp only [he, sum_add_distrib, ← sum_mul, hy, zero_mul, add_zero, ha2]
  rw [sub_neg_eq_add, ← mul_add, ← sum_add_distrib, ← sum_sub_distrib] at e
  simp only [← sum_sub_distrib, e1, e2] at e
  simp only [sum_add_distrib, ← mul_sum _ _ (2*a*b), e3, e4] at e
  simp only [← mul_sum, ha2, hb2] at e
  apply pow_le_pow_left₀ ha
  apply le_of_mul_le_mul_left _ (show 0 < a^2*b by positivity)
  unfold k
  linarith only [e]

private theorem centered_dot (hn : (0 : ℝ) < n) (x y : Fin n → ℝ) :
    (∑ i, center x i * center y i) = (∑ i, x i * y i) - (∑ i, x i)*(∑ i, y i)/n := by
  simp only [center, sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem H5_le (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    |H5 A - 2*rho A^2 / n| ≤ √(D A - 4/n) * (k₀ n (D A) (P4 A) (rho A) * rho A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e := cs_abs (x := center (d A)) (sqrt_nonneg (∑ i, center (d A) i ^ 2))
    (mul_nonneg (k₀_nonneg _ _ _ _) (rho_nonneg A)) (sq_sqrt (by positivity)).ge (centered_Zr hn h hz)
  rw [centered_dot hn0, h.sum_d, zr_sum h, variance hn0 h] at e
  exact e

theorem H10_range (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    rho A^4 / n ≤ H10 A ∧ H10 A ≤ (k₀ n (D A) (P4 A) (rho A) * rho A)^2 + rho A^4/n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e := centered_Zr hn h hz
  have el : 0 ≤ ∑ i, center (Zr A) i ^ 2 := by positivity
  simp only [center_norm hn0, zr_sum h, ← pow_mul, Nat.reduceMul] at e el
  exact ⟨sub_nonneg.mp el, sub_le_iff_le_add.mp e⟩

theorem H11_range (hn : (2 : ℝ) < n) (hz : ∑ i, r A i = 0) :
    rho A ^ 4 / n ≤ H11 A ∧ H11 A ≤ (c n ^ 2 + 1/n) * rho A ^ 4 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have e := fourth hn (r A) hz
  have el := total_cs (fun i => r A i ^ 2)
  simp only [← rho_sq, ← pow_mul, Nat.reduceMul] at e el
  unfold H11
  rw [div_le_iff₀ hn0]
  constructor
  · linarith only [el]
  · have he := sub_le_iff_le_add.mp e
    exact he.trans (le_of_eq (by ring))

theorem H12_le (hn : 2 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    |H12 A - rho A^4 / n| ≤ (c n * rho A ^ 2) * (k₀ n (D A) (P4 A) (rho A) * rho A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ c n := div_nonneg (sub_nonneg.mpr hn2.le) (sqrt_nonneg _)
  let x := fun i => r A i ^ 2
  have hx : (∑ i, center x i ^ 2) ≤ (c n * rho A ^ 2) ^ 2 := by
    rw [center_norm hn0, mul_pow, rho_sq]
    simpa only [x, ← pow_mul, Nat.reduceMul] using fourth hn2 (r A) hz
  have e := cs_abs (by positivity) (mul_nonneg (k₀_nonneg _ _ _ _) (rho_nonneg A)) hx
    (centered_Zr (by omega) h hz)
  rw [centered_dot hn0, zr_sum h, show (∑ i, x i) = rho A ^ 2 from (rho_sq A).symm,
    ← sq, ← pow_mul] at e
  exact e

theorem c4_both (hn : 1 < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    |∑ i, cubeDiag A i| ≤ min (√(2 * (4 - 3*D A + P4 A)))
      ((2 + rho A ^ 2 / n) * k₀ n (D A) (P4 A) (rho A)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let k := k₀ n (D A) (P4 A) (rho A)
  have row (i) : quad A (center (A i)) = cubeDiag A i - 2/n * (r A i * Zr A i) := by
    let a := r A i / n
    have eq (j l) : A j l * (center (A i) j * center (A i) l) =
        A i j * (A i l * A j l) - a*(A j l * A i j) - a*(A j l * A i l) + a^2*A j l := by
      unfold center a r; ring
    have e₂ : (∑ j, ∑ l, A j l * A i l) = ∑ j, ∑ l, A j l * A i j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [h.symm l j]
    have e₁ : (∑ j, ∑ l, A j l * A i j) = Zr A i := by
      simp only [mul_sum, Zr, r, mul_comm]
    have hs : (∑ j, ∑ l, A j l) = 0 := hz
    simp only [quad, eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, e₂, e₁, hs, mul_zero,
      add_zero, cubeDiag, square]
    unfold a; ring
  have e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun i _ =>
    spectral_min hn h hz (center (A i)) (center_sum hn0 _))
  change |∑ i, quad A (center (A i))| ≤ _ at e
  simp only [row, center_norm hn0, sum_sub_distrib, ← mul_sum, ← sum_div, h.norm] at e
  have ec : |∑ i, r A i * Zr A i| ≤ k * rho A ^ 2 := c5_le hn h hz
  change |(∑ i, cubeDiag A i) - 2/n * (∑ i, r A i * Zr A i)| ≤ k *
    (2 - (∑ i, r A i ^ 2)/n) at e
  rw [← rho_sq] at e
  have ht := mul_le_mul_of_nonneg_left ec (by positivity : 0 ≤ 2 / (n : ℝ))
  refine le_min (c4_le h) ?_
  have ht' := abs_sub_abs_le_abs_sub (∑ i, cubeDiag A i) (2/n * (∑ i, r A i * Zr A i))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (n : ℝ))] at ht'
  change _ ≤ (2 + rho A ^ 2 / n) * k
  simp only [div_eq_mul_inv] at ht e ht' ⊢
  linarith only [e, ht, ht']

private theorem H8_transpose (B : Fin n → Fin n → ℝ) :
    H8 B = H8 (fun i j => B j i) := by
  simp only [H8, square, sq, sum_mul_sum]
  rw [sum_comm (f := fun i j => ∑ a, ∑ b, B i a * B j a * (B i b * B j b))]
  conv_lhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

private theorem H8_center (hn : (0 : ℝ) < n) (B : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hr : ∀ i, r B i = v i) : H8 B = H8 (fun i => center (B i)) +
      2/n * (∑ j, (∑ i, B i j * v i)^2) - (∑ i, v i ^ 2)^2 / (n : ℝ)^2 := by
  have he (i j) : square (fun i => center (B i)) i j ^ 2 = square B i j ^ 2 -
      2/n * (square B i j * (v i*v j)) + (v i^2 * v j^2)/(n : ℝ)^2 := by
    unfold square; rw [centered_dot hn]
    unfold r at hr
    rw [hr, hr]; ring
  have e : (∑ i, ∑ j, square B i j * (v i*v j)) = ∑ j, (∑ i, B i j * v i)^2 := by
    simp only [square, sq, sum_mul_sum]
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  unfold H8
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul, e]
  ring

theorem H8_split (hn : (0 : ℝ) < n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    H8 A = H8 (centered A) + 4/n * H10 A - 2 * rho A ^ 4 / (n : ℝ)^2 := by
  let B := fun i j => center (A j) i
  have hr (i) : r B i = r A i := by
    have he (j) : B i j = A i j - r A j/n := by unfold B center; rw [h.symm j i]; rfl
    change (∑ j, B i j) = _
    simp only [he, sum_sub_distrib, ← sum_div, hz, zero_div, sub_zero]
    rfl
  have hc : (fun i => center (B i)) = centered A := by
    funext i j
    change B i j - r B i / n = _
    rw [hr]
    unfold B center centered r
    rw [h.symm j i]; ring
  have he (j) : (∑ i, A i j * r A i) = Zr A j :=
    sum_congr rfl fun i _ => by rw [h.symm i j]
  have he' (j) : (∑ i, B i j * r A i) = Zr A j := by
    simp only [B, center, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, Zr]
  have et : H8 (fun i => center (A i)) = H8 B := H8_transpose _
  rw [H8_center hn A (r A) (fun _ => rfl), et, H8_center hn B _ hr, hc]
  simp only [he, he', ← rho_sq, H10]
  ring

def momentRatio (m : ℕ) := c m ^ 2 + 1/(m : ℝ)

private theorem moment_eigen {m : ℕ} (hm : 2 < m) (x : Fin (m+1) → ℝ)
    (hz : (∑ i, x i) = 0) (i : Fin (m+1)) (hi : x i = 0) :
    (∑ i, x i^2)^2 / m ≤ ∑ i, x i ^ 4 ∧
    (∑ i, x i ^ 4) ≤ momentRatio m * (∑ i, x i^2)^2 := by
  let y := fun j => x (i.succAbove j)
  have ey : (∑ j, y j) = 0 := by
    rw [Fin.sum_univ_succAbove x i, hi, zero_add] at hz
    exact hz
  have h₂ : (∑ j, x j ^ 2) = ∑ j, y j^2 := by
    rw [Fin.sum_univ_succAbove _ i, hi]; simp [y]
  have h₄ : (∑ j, x j ^ 4) = ∑ j, y j^4 := by
    rw [Fin.sum_univ_succAbove _ i, hi]; simp [y]
  rw [h₂,h₄]
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  constructor
  · rw [div_le_iff₀ (by linarith : (0 : ℝ) < m)]
    have h := total_cs (fun j => y j ^ 2)
    simp only [← pow_mul, Nat.reduceMul] at h
    linarith only [h]
  · exact (sub_le_iff_le_add.mp (fourth hm' y ey)).trans (le_of_eq (by unfold momentRatio; ring))

private theorem moment_matrix {m : ℕ} (hm : 2 < m) (B : Fin (m+1) → Fin (m+1) → ℝ)
    (hs : ∀ i j, B i j = B j i) (hr : ∀ i, r B i = 0) (ht : ∑ i, B i i = 0) :
    (∑ i, ∑ j, B i j^2)^2 / m ≤ H8 B ∧
    H8 B ≤ momentRatio m * (∑ i, ∑ j, B i j^2)^2 := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of B
  have h : M.IsHermitian := by
    ext i j; simp [M, hs i j]
  let Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := h.eigenvectorUnitary
  let ev := h.eigenvalues
  let op := fun f => Q * Matrix.diagonal f * star Q
  have hQ : star Q * Q = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hQ' : Q * star Q = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have ho : op ev = M := by
    simpa only [op, Q, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using h.spectral_theorem.symm
  have tr (f) : (op f).trace = ∑ i, f i := by
    unfold op; rw [Matrix.trace_mul_cycle, hQ, Matrix.one_mul, Matrix.trace_diagonal]
  have sqop (f) : op (fun i => f i ^ 2) = op f * op f := by
    unfold op
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Q * Matrix.diagonal f),
      hQ, Matrix.mul_one, Matrix.mul_assoc Q (Matrix.diagonal f), Matrix.diagonal_mul_diagonal]
    simp only [sq]
  have hz : (∑ i, ev i) = 0 := by rw [← tr, ho]; exact ht
  have z : ∃ i, ev i = 0 := by
    by_contra! he
    have eq (i) : (∑ j, Q j i) = 0 := by
      apply (mul_eq_zero.mp (show ev i * (∑ j, Q j i) = 0 from ?_)).resolve_left (he i)
      have e (j) : ev i * Q j i = ∑ k, B j k * Q k i := by
        simpa only [ev, Q, M, Matrix.of_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
          Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
          (congrFun (h.mulVec_eigenvectorBasis i) j).symm
      rw [mul_sum]; simp only [e]; rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp only [hs _ j, ← sum_mul]
      exact mul_eq_zero_of_left (hr j) _
    have hq (i) : (∑ j, Q j i * Q 0 i) = 0 := by rw [← sum_mul, eq, zero_mul]
    have hh (j) : (∑ i, Q j i * Q 0 i) = if j = 0 then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using
        congrArg (fun X : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => X j 0) hQ'
    have e := sum_congr (s₁ := univ) rfl (fun i _ => hq i)
    rw [sum_comm] at e
    simp [hh] at e
  obtain ⟨i,hi⟩ := z
  have ms (i j) : (M*M) i j = square B i j := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => congrArg (B i k * ·) (hs k j)
  have norm : (∑ i, ev i ^ 2) = ∑ i, ∑ j, B i j ^ 2 := by
    rw [← tr, sqop, ho, Matrix.trace]
    simp only [Matrix.diag_apply, ms, square, sq]
  have norm' : (∑ i, ev i ^ 4) = H8 B := by
    have e (i) : ev i ^ 4 = (ev i ^ 2)^2 := by ring
    simp_rw [e]
    rw [← tr, sqop, sqop, ho, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [ms, ms, show square B j i = square B i j by simp only [square, mul_comm], sq]
  simpa only [norm, norm'] using moment_eigen hm ev hz i hi

def lo8 (n : ℕ) (ρ : ℝ) := (2 * (1 - ρ^2 / n))^2 / (n - 1 : ℝ) + 2*ρ^4/(n : ℝ)^2

def hi8 (n : ℕ) (D P ρ : ℝ) := min (4 - 2*D + P)
  (momentRatio (n-1) * (2 * (1 - ρ^2/n))^2 + 4/n * (k₀ n D P ρ * ρ)^2 + 2*ρ^4/(n : ℝ)^2)

theorem H8_range (hn : 4 ≤ n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    lo8 n (rho A) ≤ H8 A ∧ H8 A ≤ hi8 n (D A) (P4 A) (rho A) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs (i j) : centered A i j = centered A j i := by
    unfold centered; rw [h.symm i j, add_comm]
  have hr (i) : r (centered A) i = 0 := by
    unfold r centered
    simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, hz, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_zero]
    change r A i - _ = 0
    field_simp; ring
  have ht : (∑ i, centered A i i) = 0 := by
    simp only [centered, h.diag, sum_sub_distrib, ← sum_div, sum_add_distrib, hz,
      sum_const_zero, add_zero, zero_div, sub_zero]
  have em : (2 * (1 - rho A^2/n))^2 / (n - 1 : ℝ) ≤ H8 (centered A) ∧
      H8 (centered A) ≤ momentRatio (n-1) * (2 * (1 - rho A^2/n))^2 := by
    rw [← centered_norm hn0 h hz]
    cases n with
    | zero => omega
    | succ m =>
      simpa only [Nat.cast_succ, add_sub_cancel_right, Nat.add_sub_cancel] using
        moment_matrix (by omega : 2 < m) (centered A) hs hr ht
  have e := H10_range (by omega) h hz
  have el := mul_le_mul_of_nonneg_left e.1 (by positivity : 0 ≤ 4/(n : ℝ))
  have eu := mul_le_mul_of_nonneg_left e.2 (by positivity : 0 ≤ 4/(n : ℝ))
  have eq := H8_split hn0 h hz
  refine ⟨?_, le_min h.H8_refined ?_⟩
  · unfold lo8
    simp only [div_eq_mul_inv, ← inv_pow] at el eq em ⊢
    linarith only [el, eq, em.1]
  · simp only [div_eq_mul_inv, ← inv_pow] at eu eq em ⊢
    linarith only [eu, eq, em.2]

def pm (a : ℝ) : Enclosure := ⟨-a,a⟩
def around (a b : ℝ) : Enclosure := ⟨a-b,a+b⟩
def point (a : ℝ) : Enclosure := ⟨a,a⟩

private theorem pm_mem {a x : ℝ} (h : |x| ≤ a) : (pm a).Contains x := abs_le.mp h
private theorem around_mem {a b x : ℝ} (h : |x-a| ≤ b) : (around a b).Contains x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact ⟨by dsimp [around]; linarith, by dsimp [around]; linarith⟩
private theorem point_mem (a : ℝ) : (point a).Contains a := ⟨le_rfl,le_rfl⟩

/-- Signed cubic and quartic row intervals at a point in a scalar rectangle. -/
def cubic (n : ℕ) (D P ρ : ℝ) : Row 3 → Enclosure
  | .c1 => pm (√(2*P))
  | .c2 => pm (√(D - 4/n) * ρ)
  | .c3 => pm (c n * ρ^3)
  | .c4 => pm (min (√(2 * (4 - 3*D + P))) ((2 + ρ^2/n) * k₀ n D P ρ))
  | .c5 => pm (k₀ n D P ρ * ρ^2)

def quartic (n : ℕ) (D P ρ : ℝ) : Row 4 → Enclosure
  | .h1 => point P
  | .h2 => pm (√(P * (min 1 (√D) * ρ^2)))
  | .h3 => point D
  | .h4 => pm (min (D-P) (min (1-P/2) ((n-2 : ℝ)/(n-1 : ℝ))))
  | .h5 => around (2*ρ^2/n) (√(D-4/n) * (k₀ n D P ρ * ρ))
  | .h6 => ⟨-(ρ^2), (n-2 : ℝ)/n * ρ^2⟩
  | .h7 => ⟨ρ^4 / (n * (n-1 : ℝ)), min 1 (√D) * ρ^2⟩
  | .h8 => ⟨lo8 n ρ, hi8 n D P ρ⟩
  | .h9 => pm (√(2 * (n-2 : ℝ) * (D - D^2/2) / (n-1 : ℝ)) * ρ)
  | .h10 => ⟨ρ^4/n, (k₀ n D P ρ * ρ)^2 + ρ^4/n⟩
  | .h11 => ⟨ρ^4/n, (c n ^ 2 + 1/n) * ρ^4⟩
  | .h12 => around (ρ^4/n) ((c n * ρ^2) * (k₀ n D P ρ * ρ))
  | .h13 => point 4
  | .h14 => point (2*ρ^2)
  | .h15 => point (ρ^4)

private theorem splitSum {t : ℕ} (f : (Fin (t+1) → Fin n) → ℝ) :
    (∑ x, f x) = ∑ a, ∑ x : Fin t → Fin n, f (Fin.cons a x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin n)), Fintype.sum_prod_type]
  rfl

private theorem emptySum (f : (Fin 0 → Fin n) → ℝ) : (∑ x, f x) = f ![] :=
  Fintype.sum_unique _

private theorem pair_sum (f g : Fin n → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  simp only [← sum_mul, ← mul_sum]

theorem cubic_mem (hn : 4 ≤ n) (h : Normalized A) (hz : ∑ i, r A i = 0) (i : Row 3) :
    (cubic n (D A) (P4 A) (rho A) i).Contains (i.value A) := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn1 : 1 < n := by omega
  cases i
  all_goals simp only [Row.value, cubic, Row.vertices, splitSum, emptySum, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  · convert pm_mem (c1_le h) using 1
    change (∑ i, ∑ j, A i j * (A i j * A i j)) = _
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · convert pm_mem (c2_le (by linarith : (0 : ℝ) < n) h hz) using 1
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * A i k)) = _
    simp only [d, r, ← mul_sum, ← sum_mul, ← mul_assoc, sq]
  · convert pm_mem (c3_le hn2 hz) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * A i l)) = _
    simp only [← mul_sum, ← sum_mul, r, pow_succ, pow_zero, one_mul, mul_assoc]
  · convert pm_mem (c4_both hn1 h hz) using 1
    change (∑ i, ∑ j, ∑ k, A i j * (A i k * A j k)) = _
    simp only [cubeDiag, square, ← mul_sum]
  · convert pm_mem (c5_le hn1 h hz) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * A k l)) = _
    simp only [Zr, r, ← mul_sum, ← sum_mul]

set_option maxHeartbeats 800000 in
theorem quartic_mem (hn : 4 ≤ n) (h : Normalized A) (hz : ∑ i, r A i = 0) (i : Row 4) :
    (quartic n (D A) (P4 A) (rho A) i).Contains (i.value A) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) < n := by linarith
  have hn1 : 1 < n := by omega
  cases i
  all_goals simp only [Row.value, quartic, Row.vertices, splitSum, emptySum, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  · convert point_mem (P4 A) using 1
    change (∑ i, ∑ j, A i j * (A i j * (A i j * A i j))) = _
    simp only [P4, pow_succ, pow_zero, one_mul, mul_assoc]
  · have he := h.H2_sq_le.trans (mul_le_mul_of_nonneg_left (H7_range hn1 h).2 (P4_nonneg A))
    have e := (Real.le_sqrt (abs_nonneg (H2 A)) ((sq_nonneg _).trans he)).mpr
      (by rw [sq_abs]; exact he)
    convert pm_mem e using 1
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i j * A j k))) = _
    simp only [H2, r, ← mul_sum, pow_succ, pow_zero, one_mul, mul_assoc]
  · convert point_mem (D A) using 1
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i k * A i k))) = _
    simp only [D, d, sq, pair_sum, mul_assoc]
  · convert pm_mem (H4_le hn4 h) using 1
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i k * A j k))) = _
    simp only [H4, square, sq, ← mul_sum, mul_assoc]
  · convert around_mem (H5_le hn1 h hz) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A k l))) = _
    simp only [← mul_sum]
    simp only [H5, d, Zr, r, sq, ← mul_assoc, ← sum_mul]
  · have e : (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A j l))) = H6 A := by
      simp only [H6, r, sq, ← mul_sum, ← sum_mul, mul_assoc]
    exact e.symm ▸ (show (Enclosure.mk (-(rho A ^ 2)) ((n-2 : ℝ)/n * rho A^2)).Contains
      (H6 A) from ⟨(abs_le.mp (h.abs_H6_le.trans h.H7_le)).1, H6_le hn2 h hz⟩)
  · have e : (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A i l))) = H7 A := by
      simp only [← mul_sum, ← sum_mul]
      simp only [H7, d, r, sq, ← mul_assoc, ← sum_mul]
    exact e.symm ▸ H7_range hn1 h
  · have e : (∑ i, ∑ j, ∑ k, ∑ l, A i k * (A j k * (A i l * A j l))) = H8 A := by
      simp only [H8, square, sq, pair_sum, mul_assoc]
    exact e.symm ▸ H8_range hn h hz
  · convert pm_mem (H9_le hn1 h) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * (A j k * A i l))) = _
    simp only [← mul_sum]
    simp only [H9, cubeDiag, square, r, ← mul_assoc, ← sum_mul]
  · have e : (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A j k * (A i l * A l s))) = H10 A := by
      simp only [H10, Zr, r, sq, mul_sum]
      simp only [sum_mul, mul_assoc]
      repeat' first | apply sum_congr rfl; intro _ _ | ring1
    exact e.symm ▸ H10_range hn1 h hz
  · have e : (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i k * (A i l * A i s))) = H11 A := by
      simp only [← mul_sum, ← sum_mul, H11, r, pow_succ, pow_zero, one_mul, mul_assoc]
    exact e.symm ▸ H11_range hn2 hz
  · convert around_mem (H12_le (by omega) h hz) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i k * (A i l * A l s))) = _
    simp only [H12, Zr, r, sq, ← mul_sum, ← sum_mul, mul_assoc]
  · convert point_mem 4 using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A k l * A k l))) = _
    have he := h.norm
    simp only [sq] at he
    simp only [← mul_sum, he]
    simp only [← mul_assoc, ← sum_mul, he]
    norm_num
  · convert point_mem (2*rho A^2) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i j * (A k l * A k s))) = _
    have hr := rho_sq A
    simp only [sq, r] at hr
    simp only [← mul_sum, ← sum_mul, ← hr]
    simp only [← mul_assoc, ← sum_mul, h.norm, ← sq]
  · convert point_mem (rho A^4) using 1
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, ∑ t, A i j * (A i k * (A l s * A l t))) = _
    have hr := rho_sq A
    simp only [sq, r] at hr
    simp only [← mul_sum, ← sum_mul, ← hr]
    simp only [← mul_assoc, ← sum_mul, ← hr]
    ring

def Feasible (n : ℕ) (D P ρ : ℝ) : Prop :=
  P ≤ D ∧ D ≤ 1 + P/2 ∧ 4/n ≤ D ∧ 4/(n*(n-1 : ℝ)) ≤ P ∧
  2*D - 4/(n-1 : ℝ) ≤ (n-2 : ℝ)*P ∧ 0 ≤ ρ ∧ ρ^2 ≤ (n-2 : ℝ)

theorem feasible (hn : 4 ≤ n) (h : Normalized A) (hz : ∑ i, r A i = 0) :
    Feasible n (D A) (P4 A) (rho A) := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 0 < (n-1 : ℝ) := by linarith
  have hd : 4/n ≤ D A := by
    rw [div_le_iff₀ hn0]
    have e := total_cs (d A)
    rw [h.sum_d] at e
    unfold D; linarith only [e]
  have e := projection hn2 (A := fun i j => A i j^2)
    (fun i j => by rw [h.symm i j]) (by simp [h.diag])
  change 2 * D A - (∑ i, d A i)^2 / (n - 1 : ℝ) ≤ _ at e
  simp only [h.sum_d, ← pow_mul, Nat.reduceMul, show (2:ℝ)^2 = 4 by norm_num] at e
  change 2 * D A - 4/(n-1 : ℝ) ≤ (n-2 : ℝ)*P4 A at e
  refine ⟨P4_le_D A, h.D_le, hd, ?_, e, rho_nonneg A, rho_sq_le h hz (by omega)⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn2)
  refine le_trans ?_ e
  rw [show (n - 2 : ℝ) * (4 / (n * (n-1 : ℝ))) = 2*(4/(n : ℝ)) - 4/(n-1 : ℝ) by
    field_simp; ring]
  linarith only [hd]

def Encloses (I J : Enclosure) := I.lo ≤ J.lo ∧ J.hi ≤ I.hi

theorem Encloses.mem {I J : Enclosure} {x : ℝ} (h : Encloses I J) (hx : J.Contains x) :
    I.Contains x := ⟨h.1.trans hx.1, hx.2.trans h.2⟩

def Fits (B : Box n) (D P ρ : ℝ) :=
  (∀ i, Encloses (B.c i) (cubic n D P ρ i)) ∧
  (∀ i, Encloses (B.q i) (quartic n D P ρ i))

theorem row_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin n) ℝ E) (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (he : 0 < epsilon b (parameter b)) (B : Box n)
    (hf : let A := Z b (parameter b); Feasible n (D A) (P4 A) (rho A) → Fits B (D A) (P4 A) (rho A)) :
    (∀ i, (B.c i).Contains (i.value (Z b (parameter b)))) ∧
    (∀ i, (B.q i).Contains (i.value (Z b (parameter b)))) := by
  have h := Z_normalized b hb he
  have hz : (∑ i, r (Z b (parameter b)) i) = 0 := by
    simp only [r, Z, ← sum_div, Y_sum b (by omega) rfl, zero_div]
  obtain ⟨hc,hq⟩ := hf (feasible hn h hz)
  exact ⟨fun i => (hc i).mem (cubic_mem hn h hz i),
    fun i => (hq i).mem (quartic_mem hn h hz i)⟩

/-- If the lower radius cut is positive we can divide the Gram entry
inequalities by it. Otherwise the projector bound alone is used. -/
def cut (n : ℕ) (χ a U : ℝ) :=
  if 0 < a then min (Exit.ge n χ) (U/a) else Exit.ge n χ

def signedCubic (n : ℕ) (D P ρ gNeg gPos : ℝ) : Row 3 → Enclosure
  | .c1 => ⟨max (-√(2*P)) (-2*gNeg), min (√(2*P)) (2*gPos)⟩
  | i => cubic n D P ρ i

def SignedFits (B : Box n) (D P ρ gNeg gPos : ℝ) :=
  (∀ i, Encloses (B.c i) (signedCubic n D P ρ gNeg gPos i)) ∧
  (∀ i, Encloses (B.q i) (quartic n D P ρ i))

private theorem cut_le {χ a U ε x : ℝ} (he : a ≤ ε) (hu : 0 ≤ U)
    (hm : ε*x ≤ U) (hx : x ≤ Exit.ge n χ) : x ≤ cut n χ a U := by
  unfold cut; split
  · next ha =>
    refine le_min hx ((le_div_iff₀ ha).mpr ?_)
    rcases le_total 0 x with h | h
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right he h).trans hm
    exact (mul_nonpos_of_nonpos_of_nonneg h ha.le).trans hu
  exact hx

theorem signed_mem (hn : 4 ≤ n) (h : Normalized A) (hz : ∑ i, r A i = 0)
    {gNeg gPos : ℝ} (he : ∀ i j, -gNeg ≤ A i j ∧ A i j ≤ gPos) :
    P4 A ≤ 2 * max gNeg gPos ^ 2 ∧
    ∀ i, (signedCubic n (D A) (P4 A) (rho A) gNeg gPos i).Contains (i.value A) := by
  constructor
  · apply h.P4_le
    intro i j
    have he' : |A i j| ≤ max gNeg gPos :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (he i j).1, (he i j).2.trans (le_max_right _ _)⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he' 2
  intro i
  cases i
  all_goals try apply cubic_mem hn h hz
  have e : Row.c1.value A = ∑ i, ∑ j, A i j ^ 3 := by
    simp only [Row.value, Row.vertices, splitSum, emptySum, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change (∑ i, ∑ j, A i j * (A i j * A i j)) = _
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e]
  obtain ⟨hl,hu⟩ := abs_le.mp (c1_le h)
  refine ⟨max_le hl ?_, le_min hu ?_⟩
  · rw [neg_mul, ← h.norm, sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (he i j).1 (sq_nonneg (A i j))]
  · rw [← h.norm, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (he i j).2 (sq_nonneg (A i j))]

open scoped RealInnerProductSpace

theorem mu_interval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin n) ℝ E) (hn : 2 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    {s : ℝ} {t : Fin n → ℝ} (hs : s ≤ 1) (ax : ChartConcentration.Axis b t (1-s)) :
    1 - (parameter b - 1) / (n-1 : ℝ) ∈ Set.Icc (0 : ℝ) (2*s) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n - 1 : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hu : parameter b ≤ n := by
    apply (div_le_iff₀ hn0).mpr
    simpa using ChartConcentration.gram_initial hb (fun _ => (1 : ℝ))
  have hh : (n : ℝ) ≤ ChartConcentration.height t (fun _ => 1) := by
    simpa [ChartConcentration.height] using
      sum_le_sum (s := univ) (fun i _ => ax.lower i)
  have hl : (1-s)*n ≤ parameter b := by
    apply (le_div_iff₀ hn0).mpr
    rw [mul_assoc, ← sq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn0.le hh 2)
      (sub_nonneg.mpr hs)).trans (sub_nonneg.mp (ax.nonneg _))
  have hs0 : 0 ≤ s := by
    apply le_of_mul_le_mul_right _ hn0
    linarith only [hu, hl]
  constructor
  · rw [sub_nonneg, div_le_iff₀ hn1]
    linarith only [hu]
  · rw [sub_le_comm, le_div_iff₀ hn1]
    linarith only [hl, mul_nonneg hs0 (sub_nonneg.mpr hn2)]

theorem signed_entry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin n) ℝ E) (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    {s μ : ℝ} {t : Fin n → ℝ}
    (hs : s ≤ 1) (ax : ChartConcentration.Axis b t (1-s))
    (hμ : μ = 1 - (parameter b - 1) / (n-1 : ℝ)) (i j : Fin n) :
    -μ ≤ Y b (parameter b) i j ∧ Y b (parameter b) i j ≤ 2*s-μ := by
    have hm : μ ∈ Set.Icc (0 : ℝ) (2*s) := hμ.symm ▸ mu_interval b (by omega) hb hs ax
    have hlo : 2*(1-s)-1 ≤ ⟪b i, b j⟫ := by
      have hj : ‖b.equivFun.symm (b.equivFun (b j))‖ = 1 := by
        rw [LinearEquiv.symm_apply_apply, hb]
      simpa only [LinearEquiv.symm_apply_apply] using
        ax.exit_cosine (sub_nonneg.mpr hs) hb i (b.equivFun (b j))
          (fun k => by rw [Basis.equivFun_self]; split <;> norm_num) hj
    have hhi : ⟪b i, b j⟫ ≤ 1 := (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, hb] using norm_inner_le_norm (𝕜 := ℝ) (b i) (b j))
    by_cases hij : i = j
    · rw [Y, ite_eq_left hij, hij, real_inner_self_eq_norm_sq, hb, one_pow, sub_self]
      exact ⟨neg_nonpos.mpr hm.1,sub_nonneg.mpr hm.2⟩
    rw [Y, ite_eq_right hij]
    constructor <;> linarith only [hμ,hlo,hhi]

theorem signed_row_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin n) ℝ E) (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (he : 0 < epsilon b (parameter b)) {s a μ : ℝ} {t : Fin n → ℝ}
    (ha : a ≤ epsilon b (parameter b)) (hs : s ≤ 1)
    (ax : ChartConcentration.Axis b t (1-s))
    (hμ : μ = 1 - (parameter b - 1) / (n-1 : ℝ)) :
    let A := Z b (parameter b)
    let χ := chi b (parameter b)
    let gNeg := cut n χ a μ
    let gPos := cut n χ a (2*s-μ)
    Feasible n (D A) (P4 A) (rho A) ∧ P4 A ≤ 2 * max gNeg gPos ^ 2 ∧
      ∀ B : Box n, SignedFits B (D A) (P4 A) (rho A) gNeg gPos →
        (∀ i, (B.c i).Contains (i.value A)) ∧ (∀ i, (B.q i).Contains (i.value A)) := by
  let χ := chi b (parameter b)
  have hm : μ ∈ Set.Icc (0 : ℝ) (2*s) := hμ.symm ▸ mu_interval b (by omega) hb hs ax
  have h := Z_normalized b hb he
  have hz : (∑ i, r (Z b (parameter b)) i) = 0 := by
    simp only [r, Z, ← sum_div, Y_sum b (by omega) rfl, zero_div]
  have hc (i j) : -cut n χ a μ ≤ Z b (parameter b) i j ∧
      Z b (parameter b) i j ≤ cut n χ a (2*s-μ) := by
    have hg := Exit.ge_bound b (by omega) hb he i j
    have hy := signed_entry b hn hb hs ax hμ i j
    have e : epsilon b (parameter b) * Z b (parameter b) i j = Y b (parameter b) i j :=
      mul_div_cancel₀ _ he.ne'
    have he' : epsilon b (parameter b) * (-Z b (parameter b) i j) ≤ μ := by
      rw [mul_neg,e]; exact neg_le.mp hy.1
    exact ⟨neg_le.mp (cut_le ha hm.1 he' ((neg_le_abs _).trans hg)),
      cut_le ha (sub_nonneg.mpr hm.2) (e.le.trans hy.2) ((le_abs_self _).trans hg)⟩
  obtain ⟨hp,hm'⟩ := signed_mem hn h hz hc
  refine ⟨feasible hn h hz, hp, ?_⟩
  rintro B ⟨h₃,h₄⟩
  exact ⟨fun i => (h₃ i).mem (hm' i), fun i => (h₄ i).mem (quartic_mem hn h hz i)⟩

/-- The 80 rectangles in the conditioning test. Adjacent cells may both
own a shared endpoint, so there is no rounding convention at a cut. -/
abbrev Cell := Fin 10 × Fin 8

def dGrid : Fin 11 → ℝ := ![0, 2/5, 7/10, 9/10, 1, 11/10, 5/4, 7/5, 8/5, 9/5, 2]

def pGrid : Fin 9 → ℝ := ![0, 3/20, 7/20, 3/5, 9/10, 6/5, 3/2, 7/4, 2]

def InCell (j : Cell) (δ p : ℝ) :=
  δ ∈ Set.Icc (dGrid j.1.castSucc) (dGrid j.1.succ) ∧
  p ∈ Set.Icc (pGrid j.2.castSucc) (pGrid j.2.succ)

private theorem segment_exists {m : ℕ} (f : Fin (m+1) → ℝ) (hm : 0 < m) {x : ℝ}
    (hl : f 0 ≤ x) (hr : x ≤ f (Fin.last m)) :
    ∃ i : Fin m, x ∈ Set.Icc (f i.castSucc) (f i.succ) := by
  by_contra! he
  have h (i : Fin (m+1)) : 0 < i.val → f i < x := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      intro _
      have hi : f i.castSucc ≤ x := by
        by_cases h0 : i.val = 0
        · rw [show i.castSucc = 0 from Fin.ext h0]
          exact hl
        exact (ih (Nat.pos_of_ne_zero h0)).le
      exact lt_of_not_ge fun h => he i ⟨hi,h⟩
  exact (h (Fin.last m) hm).not_ge hr

theorem cell_exists (h : Normalized A) : ∃ j : Cell, InCell j (D A) (P4 A) := by
  have hd := (P4_nonneg A).trans (P4_le_D A)
  have hp := (P4_le_D A).trans h.D_le_two
  obtain ⟨i,hi⟩ := segment_exists dGrid (by decide) hd h.D_le_two
  obtain ⟨j,hj⟩ := segment_exists pGrid (by decide) (P4_nonneg A) hp
  exact ⟨(i,j),hi,hj⟩

/-- To choose both enclosures for a box it suffices to check the scalar
bounds only on surviving rectangles, with a common outward bound on each cut. -/
theorem cell_rows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (Fin n) ℝ E) (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (he : 0 < epsilon b (parameter b)) (W : Box n → Prop) {s a μ : ℝ} {t : Fin n → ℝ}
    (ha : a ≤ epsilon b (parameter b)) (hs : s ≤ 1)
    (ax : ChartConcentration.Axis b t (1-s))
    (hμ : μ = 1 - (parameter b - 1) / (n-1 : ℝ))
    (hf : let χ := chi b (parameter b)
          let gNeg := cut n χ a μ
          let gPos := cut n χ a (2*s-μ)
          let ρ := rho (Z b (parameter b))
          ∀ (j : Cell) δ p, InCell j δ p → Feasible n δ p ρ →
            p ≤ 2 * max gNeg gPos ^ 2 → ∃ B : Box n, W B ∧ SignedFits B δ p ρ gNeg gPos) :
    ∃ B : Box n, W B ∧
      (∀ i, (B.c i).Contains (i.value (Z b (parameter b)))) ∧
      (∀ i, (B.q i).Contains (i.value (Z b (parameter b)))) := by
  obtain ⟨j,hj⟩ := cell_exists (Z_normalized b hb he)
  obtain ⟨hF,hP,hrows⟩ := signed_row_bounds b hn hb he ha hs ax hμ
  obtain ⟨B,hW,hB⟩ := hf j _ _ hj hF hP
  exact ⟨B,hW,hrows B hB⟩

end
end SphericalCovering.ChartGaussian.Direct.Rect

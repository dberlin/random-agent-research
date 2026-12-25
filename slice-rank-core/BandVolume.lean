module

public import ProbeVolume
public import StepArea
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band
open Finset

/-- Positive low indices on one arm. -/
def cell (L i j : ℕ) : ℕ := if i+1 + (j+1) ≤ L then 1 else 0

private theorem row_count (q L i : ℕ) (cap : L ≤ q+1) :
    ∑ j ∈ range q, cell L i j = L - (i+1) := by
  have eq : (range q).filter (fun j => i+1 + (j+1) ≤ L) = range (L - (i+1)) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  simp only [cell,← sum_filter,eq,sum_const,card_range,smul_eq_mul,mul_one]

private theorem triangle (q L : ℕ) (cap : L ≤ q+1) :
    2 * (∑ i ∈ range q, ∑ j ∈ range q, cell L i j) + L = L^2 := by
  simp_rw [row_count q L _ cap]
  induction L with
  | zero => simp
  | succ L ih =>
    have eq : ∀ i, L+1-(i+1) = (L-(i+1)) + (if i < L then 1 else 0) := by
      intro i; split <;> omega
    have sub : (range q).filter (fun i => i < L) = range L := by
      ext i; simp only [mem_filter,mem_range]; omega
    simp_rw [eq]
    rw [sum_add_distrib,← sum_filter,sub,sum_const,card_range,smul_eq_mul,mul_one]
    nlinarith only [ih (by omega)]

/-- Count by columns instead of integrating the staircase. Bands have width
`q`; the band starting at zero is paid separately. No nesting is needed. -/
theorem positive_bands (c q N : ℕ) (L : ℕ → ℕ) (cap : ∀ n < N, L n ≤ q)
    (edge : ∀ n < N, 2 ≤ L n → 27 * ((n+1)*q)^2 ≤ c * (q+1-L n)^3) :
    (∑ n ∈ range N, (3/2 : ℝ) * q * (L n : ℝ)^2) ≤
      12/35 * √((c : ℝ)/27) * (q : ℝ)^3 * √q + 3/2 * N * (q : ℝ)^2 := by
  let H (i j : ℕ) := ∑ n ∈ range N, cell (L n) i j * q
  have bound (i j : ℕ) : 27 * H i j ^ 2 ≤ c * (q+1-(i+1)-(j+1))^3 := by
    let S := (range N).filter (fun n => i+1 + (j+1) ≤ L n)
    have count : H i j = S.card * q := by
      simp only [H,← sum_mul,cell,← sum_filter,sum_const,smul_eq_mul,mul_one,S]
    rw [count]
    by_cases h : S.Nonempty
    · let n := S.max' h
      obtain ⟨hn,hl⟩ := mem_filter.mp (S.max'_mem h)
      have size : S.card ≤ n+1 := by
        rw [← card_range (n+1)]
        exact card_le_card fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_max' S x hx))
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right q size) 2)).trans ?_
      exact (edge n (mem_range.mp hn) (by change i+1 + (j+1) ≤ L n at hl; omega)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change i+1 + (j+1) ≤ L n at hl; omega) _))
    · simp [not_nonempty_iff_eq_empty.mp h]
  have vol := cubic_arm_volume c q H bound
  have layers : ∑ i ∈ range q, ∑ j ∈ range q, H i j =
      ∑ n ∈ range N, (∑ i ∈ range q, ∑ j ∈ range q, cell (L n) i j) * q := by
    unfold H
    simp_rw [sum_mul]
    simp_rw [show ∀ i, ∑ j ∈ range q, ∑ n ∈ range N, cell (L n) i j * q =
        ∑ n ∈ range N, ∑ j ∈ range q, cell (L n) i j * q from fun _ => sum_comm]
    exact sum_comm
  rw [layers] at vol
  push_cast at vol
  calc
    _ ≤ ∑ n ∈ range N, (3 * (∑ i ∈ range q, ∑ j ∈ range q, (cell (L n) i j : ℝ)) * q +
        3/2 * (q : ℝ)^2) := by
      refine sum_le_sum fun n hn => ?_
      have le := cap n (mem_range.mp hn)
      have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (triangle q (L n) (by omega))
      push_cast at h
      have l : (L n : ℝ) ≤ q := by exact_mod_cast le
      nlinarith only [congrArg (fun x : ℝ => x * q) h, mul_le_mul_of_nonneg_right l (Nat.cast_nonneg q)]
    _ ≤ _ := by
      simp_rw [sum_add_distrib, mul_assoc, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      linarith only [vol]

/-- A common cutoff for all the bands. Empty shells may be retained. -/
theorem dyadic_stop (q L : ℕ) (le : L ≤ q+1) :
    dyadicWidth (2 * Nat.sqrt q) * L ≤ 1 := by
  have h : stepK ≤ 1 := by
    have sq : 1 ≤ Real.sqrt 12 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    unfold stepK stepM stepE
    rw [← mul_div_assoc, mul_one, div_div, div_le_iff₀ (by positivity)]
    linarith
  have cap : L ≤ 2 ^ (2 * Nat.sqrt q) := by
    rw [mul_comm 2, pow_mul]
    exact le.trans ((Nat.lt_succ_sqrt' q).trans_le
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self) 2))
  rw [dyadicWidth,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg L) h).trans (by exact_mod_cast cap)

/-- The positive band number cannot exceed `√q` for either height constant. -/
theorem last_band {c q n L : ℕ} (hc : c ≤ 27) (hq : 0 < q) (hl : 2 ≤ L)
    (edge : 27 * (n*q)^2 ≤ c * (q+1-L)^3) : n ≤ Nat.sqrt q := by
  have h := edge.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_left (show q+1-L ≤ q by omega) 3))
  rw [mul_pow,← mul_assoc,show 27 * q^3 = 27 * q * q^2 by ring] at h
  rw [Nat.le_sqrt,← pow_two]
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right h (by positivity)) (by decide)

/-- Any fixed per-portion lattice and generator charge of `A q²` contributes
at most `4 A q³` across all positive bands, even with the padded cutoff. -/
theorem band_budget (c q : ℕ) (hq : 0 < q) (L : ℕ → ℕ)
    (cap : ∀ n < Nat.sqrt q, L n ≤ q)
    (edge : ∀ n < Nat.sqrt q, 2 ≤ L n → 27 * ((n+1)*q)^2 ≤ c * (q+1-L n)^3)
    (A : ℝ) (ha : 0 ≤ A) (price : ℕ → ℝ)
    (cost : ∀ n < Nat.sqrt q, price n ≤
      35965/42336 * (3/2 * q * (L n : ℝ)^2) +
      (2 + 2 * (Nat.sqrt q : ℝ)) * A * (q : ℝ)^2) :
    (∑ n ∈ range (Nat.sqrt q), price n) ≤
      7193/24696 * √((c : ℝ)/27) * (q : ℝ)^3 * √q + (2 + 4*A) * (q : ℝ)^3 := by
  have v := positive_bands c q (Nat.sqrt q) L cap edge
  have sq : (Nat.sqrt q : ℝ) * Nat.sqrt q ≤ q := by exact_mod_cast Nat.sqrt_le q
  have one : (1 : ℝ) ≤ Nat.sqrt q := by exact_mod_cast Nat.sqrt_pos.mpr hq
  have small : (Nat.sqrt q : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) one).trans sq
  have charges : (Nat.sqrt q : ℝ) * (2 + 2 * Nat.sqrt q) ≤ 4 * q := by
    linarith only [sq,small]
  refine (sum_le_sum (s := range (Nat.sqrt q)) (fun n hn => cost n (mem_range.mp hn))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith only [v, mul_le_mul_of_nonneg_right charges (show 0 ≤ A * (q : ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right small (sq_nonneg (q : ℝ)),show 0 ≤ (q : ℝ)^3 by positivity]

#check dyadic_stop
#print axioms dyadic_stop
#check last_band
#print axioms last_band
#check band_budget
#print axioms band_budget
#check positive_bands
#print axioms positive_bands
end SliceCore.Block.Band

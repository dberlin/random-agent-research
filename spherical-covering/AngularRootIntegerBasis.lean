module

public import AngularRootTransform

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell

/-- All rows use one denominator. Rows index controls, columns index monomials. -/
structure Basis where
  den : ℕ
  rows : List (List ℤ)

namespace Basis

structure Valid (B : Basis) (d : ℕ) (lo hi : ℝ) : Prop where
  pos : 0 < B.den
  length : B.rows.length = d+1
  width : ∀ i, i ≤ d → (B.rows[i]?.getD []).length = d+1
  entry : ∀ i j, i ≤ d → j ≤ d → (((B.rows[i]?.getD [])[j]?.getD 0 : ℤ) : ℝ) =
    B.den * Transform.control d lo hi i j

open Finset Polynomial Transform

/-- Replace one factor `1 + lo*X` by `1 + hi*X`. The two accumulators
are the preceding coefficients of the old and new polynomials. -/
def advance (lo hi : ℤ) : ℤ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | a, b, x :: xs =>
    let y := x + hi*a - lo*b
    y :: advance lo hi x y xs

def generate (lo hi : ℤ) : ℕ → List ℤ → List (List ℤ)
  | 0, row => [row]
  | k+1, row => row :: generate lo hi k (advance lo hi 0 0 row)

def seed (d : ℕ) (lo : ℤ) :=
  (List.range (d+1)).map fun j => lo^j * (d.fast_choose j : ℤ)

def common (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (common d k).lcm (d.fast_choose (k+1))

def factors (d q : ℕ) : List ℤ :=
  (List.range (d+1)).map fun j => (↑(q^(d-j) * (common d d / d.fast_choose j)) : ℤ)

/-- All columns use the same denominator. Clear powers of `q` only
after the row recurrence, so its integer updates need no division. -/
def matrix (d : ℕ) (lo hi : ℤ) (q : ℕ) : Basis :=
  ⟨q^d * common d d,
    (generate lo hi d (seed d lo)).map (List.zipWith (· * ·) (factors d q))⟩

variable {d i j k q : ℕ} {lo hi : ℤ} {row : List ℤ}

private lemma common_pos (hk : k ≤ d) : 0 < common d k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [common, ← Nat.choose_eq_fast_choose]
    exact Nat.lcm_pos (ih (by omega)) (Nat.choose_pos hk)

private lemma common_dvd (d : ℕ) (hj : j ≤ k) : d.choose j ∣ common d k := by
  induction k with
  | zero => simp [show j = 0 by omega, common]
  | succ k ih =>
    rw [common, ← Nat.choose_eq_fast_choose]
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst j; exact Nat.dvd_lcm_right _ _
    exact (ih (by omega)).trans (Nat.dvd_lcm_left _ _)

private lemma advance_length (lo hi a b : ℤ) (xs : List ℤ) :
    (advance lo hi a b xs).length = xs.length := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => simp only [advance, List.length_cons, ih]

private lemma advance_succ (lo hi a b : ℤ) (hj : j+1 < row.length) :
    (advance lo hi a b row)[j+1]?.getD 0 =
      row[j+1]?.getD 0 + hi * row[j]?.getD 0 - lo * (advance lo hi a b row)[j]?.getD 0 := by
  induction j generalizing row a b with
  | zero =>
    cases row with
    | nil => simp at hj
    | cons x xs => cases xs with
      | nil => simp at hj
      | cons => rfl
  | succ j ih =>
    cases row with
    | nil => simp at hj
    | cons x xs =>
      rw [advance, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih _ _ (by simpa using hj)

private lemma generated_length (lo hi : ℤ) (k : ℕ) (xs : List ℤ) :
    (generate lo hi k xs).length = k+1 := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp only [generate, List.length_cons, ih]

private lemma generated_zero (lo hi : ℤ) (k : ℕ) (xs : List ℤ) :
    (generate lo hi k xs)[0]?.getD [] = xs := by cases k <;> rfl

private lemma generated_succ (lo hi : ℤ) (hi' : i < k) (xs : List ℤ) :
    (generate lo hi k xs)[i+1]?.getD [] =
      advance lo hi 0 0 ((generate lo hi k xs)[i]?.getD []) := by
  induction i generalizing k xs with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [generate, List.getElem?_cons_succ, generated_zero]; rfl
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [generate, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih (by omega) _

private noncomputable def poly (d : ℕ) (lo hi : ℤ) (i : ℕ) :=
  (factor lo)^(d-i) * (factor hi)^i

private lemma poly_seed (lo hi : ℤ) (hj : j ≤ d) :
    (poly d lo hi 0).coeff j = (lo:ℝ)^j * d.choose j := by
  have h (k : ℕ) : (C (lo:ℝ) * X)^k * 1^(d-k) * (d.choose k : ℝ[X]) =
      C ((lo:ℝ)^k * d.choose k) * X^k := by
    rw [mul_pow, one_pow, mul_one, map_mul, map_pow, map_natCast, mul_right_comm]
  rw [poly, pow_zero, mul_one, Nat.sub_zero, factor, add_pow, finsetSum_coeff]
  simp only [h, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_of_le hj, ite_true]

private lemma poly_step (lo hi : ℤ) (h : i < d) :
    factor lo * poly d lo hi (i+1) = factor hi * poly d lo hi i := by
  unfold poly
  conv_rhs => rw [show d-i = d-(i+1)+1 by omega, pow_succ]
  rw [pow_succ (factor hi)]
  ring

private lemma generated (lo hi : ℤ) (h : i ≤ d) :
    let xs := (generate lo hi d (seed d lo))[i]?.getD []
    xs.length = d+1 ∧ ∀ j ≤ d, ((xs[j]?.getD 0 : ℤ) : ℝ) = (poly d lo hi i).coeff j := by
  induction i with
  | zero =>
    simp only [generated_zero, seed, List.length_map, List.length_range, true_and]
    intro j hj
    rw [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hj), poly_seed lo hi hj]
    simp only [Option.map_some, Option.getD_some, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ← Nat.choose_eq_fast_choose]
  | succ i ih =>
    obtain ⟨hlen, he⟩ := ih (by omega)
    let xs := (generate lo hi d (seed d lo))[i]?.getD []
    change xs.length = d+1 at hlen
    simp only [generated_succ lo hi (Nat.lt_of_succ_le h)]
    change (advance lo hi 0 0 xs).length = d+1 ∧ _
    refine ⟨(advance_length ..).trans hlen, ?_⟩
    intro j hj
    have rel (k : ℕ) := congrArg (fun p : ℝ[X] => p.coeff k) (poly_step lo hi (Nat.lt_of_succ_le h))
    simp only [factor, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul] at rel
    induction j with
    | zero =>
      have hp := rel 0
      simp only [coeff_X_mul_zero, mul_zero, zero_add] at hp
      have h₀ : (advance lo hi 0 0 xs)[0]?.getD 0 = xs[0]?.getD 0 := by
        cases xs <;> simp [advance]
      exact (congrArg (Int.cast : ℤ → ℝ) h₀).trans ((he 0 (by omega)).trans hp.symm)
    | succ j ihj =>
      have hp := rel (j+1)
      rw [coeff_X_mul, coeff_X_mul] at hp
      have hprev := ihj (by omega)
      rw [advance_succ lo hi 0 0 (show j+1 < xs.length by omega)]
      push_cast
      rw [he (j+1) hj, he j (by omega), hprev]
      linarith only [hp]

private lemma rescale (d i j : ℕ) (l h : ℝ) (q : ℝ) :
    control d (l/q) (h/q) i j = control d l h i j / q^j := by
  unfold Transform.control
  rw [div_right_comm _ (d.choose j : ℝ)]
  congr 1
  simp only [div_eq_mul_inv]
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_pow, mul_pow, ← inv_pow, show q⁻¹^j = q⁻¹^k * q⁻¹^(j-k) by
    rw [← pow_add, Nat.add_sub_of_le hk']]
  ring

private lemma scaled_entry (lo hi : ℤ) (hq : 0 < q) (hj : j ≤ d) :
    ((q^(d-j) * (common d d / d.choose j) : ℕ) : ℝ) * (poly d lo hi i).coeff j =
      ((q^d * common d d : ℕ) : ℝ) * control d (lo/q) (hi/q) i j := by
  have hb : (d.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : ((common d d / d.choose j : ℕ) : ℝ) * d.choose j = common d d := by
    exact_mod_cast Nat.div_mul_cancel (common_dvd d hj)
  rw [rescale, control_eq_coeff, ← poly]
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [← hc, show (q:ℝ)^d = (q:ℝ)^(d-j) * q^j by rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

theorem matrix_valid (d : ℕ) (lo hi : ℤ) (hq : 0 < q) :
    (matrix d lo hi q).Valid d ((lo:ℝ)/q) ((hi:ℝ)/q) := by
  let raw := generate lo hi d (seed d lo)
  have hlen : raw.length = d+1 := generated_length ..
  have get (i : ℕ) (hi' : i ≤ d) :
      ((matrix d lo hi q).rows[i]?.getD []) =
        List.zipWith (· * ·) (factors d q) (raw[i]?.getD []) := by
    have h : i < raw.length := by omega
    change ((raw.map _)[i]?.getD []) = _
    rw [List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  refine ⟨Nat.mul_pos (pow_pos hq _) (common_pos le_rfl), ?_, ?_, ?_⟩
  · simp only [matrix, List.length_map, generated_length]
  · intro i hi'
    have hw : (raw[i]?.getD []).length = d+1 := (generated lo hi hi').1
    rw [get i hi', List.length_zipWith, hw, factors, List.length_map, List.length_range, min_self]
  intro i j hi' hj
  have hw : (raw[i]?.getD []).length = d+1 := (generated lo hi hi').1
  have h : j < (raw[i]?.getD []).length := by omega
  have e : (((raw[i]?.getD [])[j]?.getD 0 : ℤ) : ℝ) = (poly d lo hi i).coeff j :=
    (generated lo hi hi').2 j hj
  rw [get i hi', List.getElem?_zipWith, factors, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hj), List.getElem?_eq_getElem h]
  rw [List.getElem?_eq_getElem h] at e
  simp only [Option.map_some, Option.getD_some, Int.cast_mul, Int.cast_natCast,
    ← Nat.choose_eq_fast_choose] at e ⊢
  rw [e]
  exact scaled_entry lo hi hq hj

end Basis
end SphericalCovering.AngularLoss.AngularRoot.Cell

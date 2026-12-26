import SpectralTail
import Interp

/-!
# Spectral norm of a restricted XOR table (Theorem 12)

`V` uses normalized coefficients, while `walsh` is unnormalized. Left and right
Walsh matrices have columns indexed only by the given rectangle's rows and columns.
This keeps the rank bound on the actual restricted matrix and avoids a separate
rank calculation for its extension by zero.
-/
namespace AffineCoverRank.RectangleSpectrum
open Finset Matrix Real
noncomputable section
variable {d : ℕ}

/-- Sum of absolute normalized Walsh coefficients. -/
def V (f : Cube d → ℝ) : ℝ := (∑ u, |walsh f u|) / 2 ^ d

/-- Representation density at each sum, without a floor hypothesis. -/
def density (X Y : Finset (Cube d)) (z : Cube d) : ℝ :=
  ((X.filter fun x => x + z ∈ Y).card : ℝ) / 2 ^ d

theorem density_le (X Y : Finset (Cube d)) (z : Cube d) : density X Y z ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < 2 ^ d)).mpr
  rw [← card_cube]
  exact Nat.cast_le.mpr (card_le_univ _)

theorem density_ge (X Y : Finset (Cube d)) {δ : ℝ}
    (floor : ∀ z, δ * 2 ^ d ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (z : Cube d) : δ ≤ density X Y z :=
  (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ d)).mpr (floor z)

private lemma product_transform (f g : Cube d → ℝ) (w : Cube d) :
    (2 : ℝ) ^ d * walsh (f * g) w = ∑ u, walsh f u * walsh g (u + w) := by
  calc
    _ = ∑ x, (∑ u, walsh f u * chi u x) * g x * chi w x := by
      simp_rw [walsh_inversion]
      simp [walsh, mul_sum, mul_assoc]
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      unfold walsh
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [chi_add_left]; ring

/-- The normalized spectral norm is submultiplicative for pointwise products. -/
theorem V_mul_le (f g : Cube d → ℝ) : V (f * g) ≤ V f * V g := by
  have h : (2 : ℝ) ^ d * ∑ u, |walsh (f * g) u| ≤
      (∑ u, |walsh f u|) * ∑ v, |walsh g v| := by
    rw [mul_sum]
    calc
      _ ≤ ∑ w, ∑ u, |walsh f u| * |walsh g (u + w)| := by
        refine sum_le_sum fun w _ => ?_
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d), ← abs_mul, product_transform]
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun u => walsh f u * walsh g (u + w)) univ
      _ = _ := by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_sum, sum_translate (fun w => |walsh g w|) u]
  unfold V
  field_simp
  linarith

section Diagonal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a Gram eigenbasis, only `rank A` rows can contribute to the trace. -/
private lemma trace_sq (A : Matrix ι ι ℝ) :
    A.trace ^ 2 ≤ (A.rank : ℝ) * (A * Aᴴ).trace := by
  classical
  let G := A * Aᴴ
  have hG : G.IsHermitian := isHermitian_mul_conjTranspose_self A
  let U : Matrix ι ι ℝ := hG.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.property
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property
  let B := Uᴴ * A * U
  have ht : B.trace = A.trace := by
    unfold B
    rw [trace_mul_cycle, hU, Matrix.one_mul]
  have hb : B * Bᴴ = diagonal hG.eigenvalues := by
    have he : G = U * diagonal hG.eigenvalues * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, Function.comp_def]
        using hG.spectral_theorem
    calc
      _ = Uᴴ * G * U := by
        unfold B G
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          ← Matrix.mul_assoc, Matrix.mul_assoc _ U, hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [congrArg (fun M => Uᴴ * M * U) he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
          Matrix.mul_assoc, hU', Matrix.mul_one]
  have bound (i : ι) : B i i ^ 2 ≤ hG.eigenvalues i := by
    have he := congrArg (fun M : Matrix ι ι ℝ => M i i) hb
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, diagonal_apply_eq] at he
    rw [← he, sq]
    exact single_le_sum (fun j _ => mul_self_nonneg (B i j)) (mem_univ i)
  let S := univ.filter fun i => hG.eigenvalues i ≠ 0
  have hr : A.rank = S.card := by
    rw [← rank_self_mul_conjTranspose A, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have htr : A.trace = ∑ i ∈ S, (1 : ℝ) * B i i := by
    rw [← ht]
    simp only [one_mul, Matrix.trace, Matrix.diag]
    refine (sum_subset (subset_univ S) ?_).symm
    intro i _ hi
    have he : hG.eigenvalues i = 0 := by simpa [S] using hi
    nlinarith [bound i]
  have hle : ∑ i ∈ S, B i i ^ 2 ≤ (A * Aᴴ).trace := by
    have he : G.trace = ∑ i, hG.eigenvalues i := by
      rw [hG.trace_eq_sum_eigenvalues]; simp
    rw [he]
    exact (sum_le_sum (fun i _ => bound i)).trans
      (sum_le_univ_sum_of_nonneg fun i => (sq_nonneg _).trans (bound i))
  rw [htr, hr]
  refine (sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => B i i)).trans ?_
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Absolute diagonal mass is bounded by square-root rank times Frobenius norm. -/
theorem diagonal_sq (A : Matrix ι ι ℝ) :
    (∑ i, |A i i|) ^ 2 ≤ (A.rank : ℝ) * (A * Aᴴ).trace := by
  let s (i : ι) : ℝ := if A i i < 0 then -1 else 1
  let B := A * diagonal s
  have ht : B.trace = ∑ i, |A i i| := by
    refine sum_congr rfl fun i _ => ?_
    change (A * diagonal s) i i = _
    rw [mul_diagonal]
    by_cases hi : A i i < 0
    · simp [s, hi, abs_of_neg hi]
    · simp [s, hi, abs_of_nonneg (not_lt.mp hi)]
  have hb : B * Bᴴ = A * Aᴴ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, star_trivial, B, mul_diagonal]
    exact sum_congr rfl fun k _ => by unfold s; split <;> ring
  have hr : B.rank = A.rank := by
    rw [← rank_self_mul_conjTranspose B, hb, rank_self_mul_conjTranspose]
  simpa only [ht, hb, hr] using trace_sq B

end Diagonal

/-- Walsh columns indexed by exactly the points in `X`. -/
private def W (X : Finset (Cube d)) : Matrix (Cube d) X ℝ :=
  Matrix.of fun u x => chi u x.val

private lemma columns (X : Finset (Cube d)) : (W X)ᴴ * W X = (2 : ℝ) ^ d • 1 := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, W, of_apply,
    ← chi_add_right, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have he : (∑ u, chi u (x.val + y.val)) = ∑ u, chi (x.val + y.val) u :=
    sum_congr rfl fun _ _ => chi_comm _ _
  rw [he, sum_chi]
  simp [add_eq_zero_iff_eq']

private lemma energy (X Y : Finset (Cube d)) (M : Matrix X Y ℝ) :
    let A := W X * M * (W Y)ᴴ
    (A * Aᴴ).trace = (2 : ℝ) ^ d * (2 ^ d * (M * Mᴴ).trace) := by
  dsimp only
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (W Y)ᴴ, columns, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, columns,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma diagonal_entry (f : Cube d → ℝ) (X Y : Finset (Cube d)) (u : Cube d) :
    (W X * tbl f X Y * (W Y)ᴴ) u u = 2 ^ d * walsh (f * density X Y) u := by
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Y, f (x + y) * chi u (x + y) := by
      simp only [Matrix.mul_apply, W, tbl, of_apply, conjTranspose_apply, star_trivial, sum_mul]
      rw [sum_comm, ← sum_coe_sort X]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_coe_sort Y]
      exact sum_congr rfl fun y _ => by rw [chi_add_right]; ring
    _ = _ := by
      rw [sum_table_eq (fun z => f z * chi u z), walsh, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [Pi.mul_apply, density]
      field_simp

/-- Density-sensitive version: the squared norm costs at most the rank times the
rectangle's fraction of all entries. The label is required to be bounded only there. -/
theorem V_weighted_sq_le (f : Cube d → ℝ) (X Y : Finset (Cube d))
    (hf : ∀ x ∈ X, ∀ y ∈ Y, |f (x + y)| ≤ 1) :
    V (f * density X Y) ^ 2 ≤ ((tbl f X Y).rank : ℝ) * (X.card / (2 : ℝ) ^ d) *
      (Y.card / (2 : ℝ) ^ d) := by
  let M := tbl f X Y
  let A := W X * M * (W Y)ᴴ
  have hr : (A.rank : ℝ) ≤ M.rank :=
    Nat.cast_le.mpr ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have hm : (M * Mᴴ).trace ≤ (X.card : ℝ) * Y.card := by
    calc
      _ ≤ ∑ _ : X, ∑ _ : Y, (1 : ℝ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial]
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        have hxy : |M x y| ≤ 1 := hf _ x.property _ y.property
        rw [← sq, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) hxy
      _ = _ := by simp
  have ha : (A * Aᴴ).trace ≤ 2 ^ d * (2 ^ d * ((X.card : ℝ) * Y.card)) := by
    rw [energy X Y M]
    gcongr
  have h := (diagonal_sq A).trans (mul_le_mul hr ha
    (by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial]
        exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _) (by positivity))
  have he : (∑ u, |A u u|) = 2 ^ d * ∑ u, |walsh (f * density X Y) u| := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold A M
    rw [diagonal_entry, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ d)]
  rw [he, mul_pow] at h
  have hl : (∑ u, |walsh (f * density X Y) u|) ^ 2 ≤ (M.rank : ℝ) * (X.card * (Y.card : ℝ)) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (2 ^ d) ^ 2)
    exact h.trans_eq (by ring)
  unfold V
  rw [div_pow, mul_assoc, div_mul_div_comm, ← sq, mul_div_assoc']
  exact div_le_div_of_nonneg_right hl (by positivity)

/-- The spectral norm bound uses the actual restricted real rank, with no floor
or nonemptiness assumption. This includes every sign label. -/
theorem V_weighted_le (f : Cube d → ℝ) (X Y : Finset (Cube d))
    (hf : ∀ x, |f x| ≤ 1) :
    V (f * density X Y) ≤ √((tbl f X Y).rank : ℝ) := by
  have h (Z : Finset (Cube d)) : (Z.card : ℝ) / 2 ^ d ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < 2 ^ d), ← card_cube]
    exact Nat.cast_le.mpr (card_le_univ _)
  apply le_sqrt_of_sq_le
  refine (V_weighted_sq_le f X Y (fun _ _ _ _ => hf _)).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (h Y)).trans
    (mul_le_of_le_one_right (by positivity) (h X))

/-- The unweighted representation density is the rank-at-most-one case. -/
theorem V_density_le (X Y : Finset (Cube d)) : V (density X Y) ≤ 1 := by
  have hr : (tbl 1 X Y).rank ≤ 1 := by
    have he : tbl 1 X Y = vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) := by
      ext; simp [tbl, vecMulVec]
    rw [he]
    exact rank_vecMulVec_le _ _
  have hs : √((tbl 1 X Y).rank : ℝ) ≤ 1 := by
    simpa using sqrt_le_sqrt (show ((tbl 1 X Y).rank : ℝ) ≤ 1 by exact_mod_cast hr)
  simpa only [one_mul] using (V_weighted_le 1 X Y (by simp)).trans hs

/-- Multiplying by a polynomial in the representation density costs at most
the coefficient ℓ¹ sum. The power zero term uses the original weighted table. -/
theorem V_weighted_polynomial_le (f : Cube d → ℝ) (X Y : Finset (Cube d))
    (hf : ∀ x, |f x| ≤ 1) (Q : Polynomial ℝ) :
    V (fun z => f z * density X Y z * Q.eval (density X Y z)) ≤
      √((tbl f X Y).rank : ℝ) * ∑ k ∈ Q.support, |Q.coeff k| := by
  let g (k : ℕ) := f * density X Y * density X Y ^ k
  have hv (k : ℕ) : V (g k) ≤ √((tbl f X Y).rank : ℝ) := by
    induction k with
    | zero => simpa [g] using V_weighted_le f X Y hf
    | succ k ih =>
      have he : g (k + 1) = g k * density X Y := by simp [g, pow_succ, mul_assoc]
      rw [he]
      exact (V_mul_le _ _).trans ((mul_le_of_le_one_right
        (by unfold V; positivity) (V_density_le X Y)).trans ih)
  have he (u : Cube d) :
      walsh (fun z => f z * density X Y z * Q.eval (density X Y z)) u =
        ∑ k ∈ Q.support, Q.coeff k * walsh (g k) u := by
    simp only [walsh, Polynomial.eval_eq_sum, Polynomial.sum_def, g, Pi.mul_apply, Pi.pow_apply]
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun z _ => ?_
    ring
  calc
    _ ≤ (∑ u, ∑ k ∈ Q.support, |Q.coeff k| * |walsh (g k) u|) / 2 ^ d := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (by positivity)
      rw [he]
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => Q.coeff k * walsh (g k) u) Q.support
    _ = ∑ k ∈ Q.support, |Q.coeff k| * V (g k) := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [← mul_sum, mul_div_assoc]
      rfl
    _ ≤ _ := by
      rw [mul_comm, sum_mul]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)

#check diagonal_sq
#print axioms diagonal_sq
#check V_mul_le
#print axioms V_mul_le
#check V_weighted_sq_le
#print axioms V_weighted_sq_le
#check V_weighted_le
#print axioms V_weighted_le
#check V_density_le
#print axioms V_density_le
#check V_weighted_polynomial_le
#print axioms V_weighted_polynomial_le
end
end AffineCoverRank.RectangleSpectrum

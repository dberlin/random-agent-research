module

public import BernsteinCone
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Transform
open BernsteinCone Finset Polynomial
open Set (Icc)

/-- Control `i` of the monomial of order `j` on `[lo,hi]`, in degree `d`. -/
def control (d : ℕ) (lo hi : ℝ) (i j : ℕ) : ℝ :=
  (∑ l ∈ range (j+1), (i.choose l : ℝ) * (d-i).choose (j-l) * hi^l * lo^(j-l)) / d.choose j

def factor (z : ℝ) : ℝ[X] := C z * X + 1

private lemma coeff_factor (z : ℝ) (n j : ℕ) :
    ((factor z)^n).coeff j = z^j * n.choose j := by
  have h (k : ℕ) : (C z * X)^k * 1^(n-k) * (n.choose k : ℝ[X]) =
      C (z^k * n.choose k) * X^k := by
    rw [mul_pow, one_pow, mul_one, map_mul, map_pow, map_natCast, mul_right_comm]
  rw [factor, add_pow, finsetSum_coeff]
  simp only [h, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · next hj => rw [Nat.choose_eq_zero_of_lt (by omega : n < j), Nat.cast_zero, mul_zero]

/-- The coefficient extraction used by the direct power-to-Bernstein matrix. -/
theorem control_eq_coeff (d : ℕ) (lo hi : ℝ) (i j : ℕ) :
    control d lo hi i j = ((factor lo)^(d-i) * (factor hi)^i).coeff j / d.choose j := by
  rw [control, mul_comm ((factor lo)^(d-i)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l k =>
      ((factor hi)^i).coeff l * ((factor lo)^(d-i)).coeff k)]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [coeff_factor, coeff_factor]
  ring

private lemma generate (d : ℕ) (lo hi s : ℝ) :
    (∑ i ∈ range (d+1), C (s^i * (1-s)^(d-i) * d.choose i) *
      ((factor lo)^(d-i) * (factor hi)^i)) = (factor ((1-s)*lo+s*hi))^d := by
  have h : factor ((1-s)*lo+s*hi) = C s * factor hi + C (1-s) * factor lo := by
    simp only [factor, map_add, map_mul, map_sub, map_one]
    ring
  rw [h, add_pow]
  refine sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

variable {d j : ℕ} {u s t lo hi T y : ℝ}

theorem mean_control (lo hi : ℝ) (hj : j ≤ d) (hs : s ∈ Icc (0:ℝ) 1) :
    (bernstein d s hs.1 hs.2).mean (fun i => control d lo hi i j) = ((1-s)*lo+s*hi)^j := by
  have h := congrArg (fun p : ℝ[X] => p.coeff j) (generate d lo hi s)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_factor] at h
  have hn : (d.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  simp only [Weights.mean, bernstein]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => s^i * (1-s)^(d-i) * d.choose i * control d lo hi i j)]
  simp only [control_eq_coeff, div_eq_mul_inv, ← mul_assoc]
  rw [← sum_mul, h, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hn]

/-- The coefficient matrix is indexed by the powers of `T` and `y = x/L`. -/
def eval (dT dx : ℕ) (c : ℕ → ℕ → ℝ) (T y : ℝ) : ℝ :=
  ∑ a ∈ range (dT+1), ∑ j ∈ range (dx+1), c a j * T^a * y^j

/-- Left and transposed right matrix multiplication, with one index for
both coordinates of a tensor control. -/
def controls (dT dx : ℕ) (t lo hi : ℝ) (c : ℕ → ℕ → ℝ)
    (p : Fin (dT+1) × Fin (dx+1)) : ℝ :=
  ∑ a ∈ range (dT+1), ∑ j ∈ range (dx+1),
    c a j * control dT 0 t p.1 a * control dx lo hi p.2 j

private lemma mean_sum {ι : Type*} [Fintype ι] (w : Weights ι) (n : ℕ) (f : ℕ → ι → ℝ) :
    w.mean (fun i => ∑ k ∈ range n, f k i) = ∑ k ∈ range n, w.mean (f k) := by
  simp only [Weights.mean, mul_sum]
  rw [sum_comm]

private lemma mean_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : Weights ι) (v : Weights κ) (f : ι → ℝ) (g : κ → ℝ) :
    (w.tensor v).mean (fun p => f p.1 * g p.2) = w.mean f * v.mean g := by
  rw [Weights.tensor_mean]
  simp only [Weights.mean_mul]
  simp only [Weights.mean, sum_mul, mul_assoc]

theorem mean_controls (dT dx : ℕ) (t lo hi : ℝ) (c : ℕ → ℕ → ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ((bernstein dT u hu.1 hu.2).tensor (bernstein dx s hs.1 hs.2)).mean
      (controls dT dx t lo hi c) = eval dT dx c (u*t) ((1-s)*lo+s*hi) := by
  unfold controls eval
  rw [mean_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mean_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mean_product _ _ (fun i : Fin (dT+1) => c a j * control dT 0 t i a)
      (fun i : Fin (dx+1) => control dx lo hi i j),
    Weights.mean_mul, mean_control 0 t (Nat.le_of_lt_succ (mem_range.mp ha)) hu,
    mean_control lo hi (Nat.le_of_lt_succ (mem_range.mp hj)) hs, mul_zero, zero_add]

lemma unit_div {x z : ℝ} (hz : 0 < z) (hx : x ∈ Icc (0:ℝ) z) :
    x/z ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hx.1 hz.le, (div_le_one hz).mpr hx.2⟩

def weights (dT dx : ℕ) (ht : 0 < t) (hlh : lo < hi) (hT : T ∈ Icc (0:ℝ) t)
    (hy : y ∈ Icc lo hi) : Weights (Fin (dT+1) × Fin (dx+1)) :=
  let hu := unit_div ht hT
  let hs := unit_div (sub_pos.mpr hlh) (x := y-lo) ⟨sub_nonneg.mpr hy.1, sub_le_sub hy.2 le_rfl⟩
  (bernstein dT (T/t) hu.1 hu.2).tensor (bernstein dx ((y-lo)/(hi-lo)) hs.1 hs.2)

theorem on_box (dT dx : ℕ) (c : ℕ → ℕ → ℝ) (ht : 0 < t) (hlh : lo < hi)
    (hT : T ∈ Icc (0:ℝ) t) (hy : y ∈ Icc lo hi) :
    (weights dT dx ht hlh hT hy).mean (controls dT dx t lo hi c) = eval dT dx c T y := by
  have hs := unit_div (sub_pos.mpr hlh) (x := y-lo)
    ⟨sub_nonneg.mpr hy.1, sub_le_sub hy.2 le_rfl⟩
  have he : (1-(y-lo)/(hi-lo))*lo+(y-lo)/(hi-lo)*hi = y := by
    have : hi-lo ≠ 0 := (sub_pos.mpr hlh).ne'
    field_simp
    ring
  exact (mean_controls dT dx t lo hi c (unit_div ht hT) hs).trans
    (by rw [div_mul_cancel₀ _ ht.ne', he])

end SphericalCovering.AngularLoss.AngularRoot.Cell.Transform
end

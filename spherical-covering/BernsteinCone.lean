module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Finite positive-basis certificates for the two angular inequalities. -/

@[expose] public section

noncomputable section
namespace SphericalCovering.BernsteinCone

open Finset

/-- A common partition of unity at one argument. Zero weights are allowed. -/
structure Weights (ι : Type*) [Fintype ι] where
  val : ι → ℝ
  nonneg : ∀ i, 0 ≤ val i
  total : ∑ i, val i = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Weights.mean (w : Weights ι) (f : ι → ℝ) : ℝ := ∑ i, w.val i * f i

namespace Weights

variable (w : Weights ι)

theorem mean_const (c : ℝ) : w.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, w.total, one_mul]

theorem mean_sub (f g : ι → ℝ) : w.mean (fun i => f i - g i) = w.mean f - w.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mean_add (f g : ι → ℝ) : w.mean (fun i => f i + g i) = w.mean f + w.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

theorem mean_mul (c : ℝ) (f : ι → ℝ) : w.mean (fun i => c * f i) = c * w.mean f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : w.mean f ≤ w.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i)

theorem mean_lt {f g : ι → ℝ} (h : ∀ i, f i < g i) : w.mean f < w.mean g := by
  have hp : 0 < ∑ i, w.val i := by rw [w.total]; exact zero_lt_one
  obtain ⟨j, hj, hj'⟩ := (sum_pos_iff_of_nonneg (fun i _ => w.nonneg i)).mp hp
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (w.nonneg i))
    ⟨j, hj, mul_lt_mul_of_pos_left (h j) hj'⟩

theorem mean_pos {f : ι → ℝ} (h : ∀ i, 0 < f i) : 0 < w.mean f :=
  (w.mean_const 0) ▸ w.mean_lt (f := fun _ => 0) h

theorem abs_mean_le (f : ι → ℝ) : |w.mean f| ≤ w.mean (fun i => |f i|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (w.nonneg i)]

/-- A uniform entry error in a change-of-basis column is also a uniform function error. -/
theorem mean_error {f g : ι → ℝ} {ε : ℝ} (h : ∀ i, |f i - g i| ≤ ε) :
    |w.mean f - w.mean g| ≤ ε := by
  rw [← w.mean_sub]
  exact (w.abs_mean_le _).trans ((w.mean_mono h).trans_eq (w.mean_const ε))

def tensor (v : Weights κ) : Weights (ι × κ) where
  val i := w.val i.1 * v.val i.2
  nonneg i := mul_nonneg (w.nonneg _) (v.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, v.total, mul_one, w.total]

theorem tensor_mean (v : Weights κ) (f : ι × κ → ℝ) :
    (w.tensor v).mean f = w.mean (fun i => v.mean fun j => f (i, j)) := by
  simp only [mean, tensor, Fintype.sum_prod_type, mul_sum, mul_assoc]

end Weights

/-- Includes degree zero and both endpoints of the closed parameter interval. -/
def bernstein (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Weights (Fin (n + 1)) where
  val i := x ^ (i : ℕ) * (1 - x) ^ (n - (i : ℕ)) * n.choose i
  nonneg i := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx'
    positivity
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i * (1 - x) ^ (n - i) * n.choose i),
      ← add_pow, add_sub_cancel, one_pow]

/-- Degree elevation of a monomial, including its zero entries below the diagonal. -/
theorem bernstein_monomial {n j : ℕ} (hj : j ≤ n) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (bernstein n x hx hx').mean (fun i => ((i : ℕ).choose j : ℝ) / n.choose j) = x ^ j := by
  let f := fun i : ℕ => x ^ i * (1 - x) ^ (n - i) * n.choose i * ((i.choose j : ℝ) / n.choose j)
  have hn : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  change ∑ i : Fin (n + 1), f i = _
  rw [Fin.sum_univ_eq_sum_range f, show n + 1 = j + (n - j + 1) by omega, sum_range_add]
  have hz : ∑ i ∈ range j, f i = 0 := sum_eq_zero fun i hi => by
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hz, zero_add]
  calc
    _ = x ^ j * ∑ i ∈ range (n - j + 1),
          x ^ i * (1 - x) ^ (n - j - i) * (n - j).choose i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc : (n.choose (j + i) : ℝ) * (j + i).choose j =
          (n.choose j : ℝ) * (n - j).choose i := by
        exact_mod_cast (show n.choose (j + i) * (j + i).choose j =
          n.choose j * (n - j).choose i by rw [Nat.choose_mul (Nat.le_add_right j i), Nat.add_sub_cancel_left])
      dsimp [f]
      rw [pow_add, ← Nat.sub_sub, ← mul_div_assoc, mul_assoc _ (n.choose (j + i) : ℝ), hc]
      field_simp
    _ = _ := by rw [← add_pow, add_sub_cancel, one_pow, mul_one]

/-- A strict rotated quadratic inequality can be tested against all linear forms
`a (2 y x - y² d) < b W`. Take the same test parameter at every index. -/
theorem rotated_mean (w : Weights ι) {a b : ℝ} (ha : 0 ≤ a) {d W x : ι → ℝ}
    (hd : ∀ i, 0 < d i) (h : ∀ i, a * x i ^ 2 < b * d i * W i) :
    a * w.mean x ^ 2 < b * w.mean d * w.mean W := by
  have hlin (y : ℝ) (i : ι) : a * (2 * y * x i - y ^ 2 * d i) < b * W i := by
    apply (mul_lt_mul_iff_right₀ (hd i)).mp
    linarith only [h i, mul_nonneg ha (sq_nonneg (x i - y * d i))]
  have hD := w.mean_pos hd
  have hy := w.mean_lt (hlin (w.mean x / w.mean d))
  rw [Weights.mean_mul, Weights.mean_sub, Weights.mean_mul, Weights.mean_mul,
    Weights.mean_mul] at hy
  field_simp at hy
  linarith only [hy]

/-- The two strict coefficient tests. `C` is the price constant and `A` is
one hundred times the auxiliary constant. -/
structure Cone (K C A d W N e : ℝ) : Prop where
  price_pos : 0 < d
  weight_pos : 0 < W
  price : K * N ^ 2 < C * d * W
  auxiliary : 100 * e ^ 2 < A * d * W

variable {K Kmax C A d W N e : ℝ}

theorem mixture (w : Weights ι) (hK : 0 ≤ K) {D V Z E : ι → ℝ}
    (h : ∀ i, Cone K C A (D i) (V i) (Z i) (E i)) :
    Cone K C A (w.mean D) (w.mean V) (w.mean Z) (w.mean E) :=
  ⟨w.mean_pos (fun i => (h i).price_pos), w.mean_pos (fun i => (h i).weight_pos),
    rotated_mean w hK (fun i => (h i).price_pos) (fun i => (h i).price),
    rotated_mean w (by norm_num) (fun i => (h i).price_pos) (fun i => (h i).auxiliary)⟩

/-- Lower bounds on the two positive fields and upper bounds on the absolute
values of the other two fields suffice, even with `K` replaced by its upper endpoint. -/
theorem Cone.widen {d₀ W₀ N₀ e₀ : ℝ} (h : Cone Kmax C A d₀ W₀ N₀ e₀)
    (hk : 0 ≤ K) (hk' : K ≤ Kmax) (hd : d₀ ≤ d) (hW : W₀ ≤ W) (hN : |N| ≤ N₀) (he : |e| ≤ e₀) :
    Cone K C A d W N e := by
  have hd' := h.price_pos.trans_le hd
  have hw' := h.weight_pos.trans_le hW
  have hprod := mul_le_mul hd hW h.weight_pos.le hd'.le
  have hc : 0 < C := by
    have hp := (mul_nonneg (hk.trans hk') (sq_nonneg N₀)).trans_lt h.price
    rw [mul_assoc] at hp
    exact pos_of_mul_pos_left hp (mul_pos h.price_pos h.weight_pos).le
  have ha : 0 < A := by
    have hp := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (sq_nonneg e₀)).trans_lt h.auxiliary
    rw [mul_assoc] at hp
    exact pos_of_mul_pos_left hp (mul_pos h.price_pos h.weight_pos).le
  refine ⟨hd', hw', ?_, ?_⟩
  · refine lt_of_le_of_lt (mul_le_mul hk' (sq_le_sq.mpr (hN.trans (le_abs_self _)))
      (sq_nonneg N) (hk.trans hk')) (h.price.trans_le ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hc.le
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (he.trans (le_abs_self _)))
      (by norm_num : (0 : ℝ) ≤ 100)) (h.auxiliary.trans_le ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod ha.le

private theorem abs_perturb (w : Weights ι) {x : ℝ} {f δ : ι → ℝ}
    (h : |x - w.mean f| ≤ w.mean δ) : |x| ≤ w.mean (fun i => |f i| + δ i) := by
  rw [Weights.mean_add]
  calc
    |x| = |w.mean f + (x - w.mean f)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (w.abs_mean_le _) h)

/-- The four allowances may vary independently with the common tensor index.
Only one-sided errors are needed for `D,V`, allowing a minorant rounded down. -/
theorem componentwise (w : Weights ι) (hk : 0 ≤ K) (hk' : K ≤ Kmax)
    {D V Z E δd δW δN δe : ι → ℝ}
    (test : ∀ i, Cone Kmax C A (D i - δd i) (V i - δW i) (|Z i| + δN i) (|E i| + δe i))
    (hd : w.mean D - w.mean δd ≤ d) (hW : w.mean V - w.mean δW ≤ W)
    (hN : |N - w.mean Z| ≤ w.mean δN) (he : |e - w.mean E| ≤ w.mean δe) :
    Cone K C A d W N e := by
  apply (mixture w (hk.trans hk') test).widen hk hk'
  · rwa [Weights.mean_sub]
  · rwa [Weights.mean_sub]
  · exact abs_perturb w hN
  · exact abs_perturb w he

/-- Errors in the *functions*, not in their individual Bernstein coefficients.
In particular one may take all four constants equal to a single uniform error. -/
theorem uniform (w : Weights ι) (hk : 0 ≤ K) (hk' : K ≤ Kmax)
    {D V Z E : ι → ℝ} {δd δW δN δe : ℝ}
    (test : ∀ i, Cone Kmax C A (D i - δd) (V i - δW) (|Z i| + δN) (|E i| + δe))
    (hd : w.mean D - δd ≤ d) (hW : w.mean V - δW ≤ W)
    (hN : |N - w.mean Z| ≤ δN) (he : |e - w.mean E| ≤ δe) : Cone K C A d W N e := by
  apply componentwise w hk hk' (δd := fun _ => δd) (δW := fun _ => δW)
    (δN := fun _ => δN) (δe := fun _ => δe) test <;> rwa [Weights.mean_const]

/-- Integer tests are homogeneous. All four entries have the same scale, which
can incorporate binomial denominators as well as fixed-point denominators. -/
theorem of_integer {k c a D V Z E : ℤ} {s : ℝ} (hs : 0 < s)
    (hD : 0 < D) (hV : 0 < V) (hZ : k * Z ^ 2 < c * D * V)
    (hE : 100 * E ^ 2 < a * D * V) :
    Cone k c a (D / s) (V / s) (Z / s) (E / s) := by
  refine ⟨div_pos (by exact_mod_cast hD) hs, div_pos (by exact_mod_cast hV) hs, ?_, ?_⟩
  · have h : (k : ℝ) * Z ^ 2 < (c : ℝ) * D * V := by exact_mod_cast hZ
    field_simp
    exact h
  · have h : (100 : ℝ) * E ^ 2 < (a : ℝ) * D * V := by exact_mod_cast hE
    field_simp
    exact h

/-- The rounded-down weight uses a linear combination of two fitted fields.
Only their errors at the argument, not coefficient errors, enter the budget. -/
theorem weight_error (w : Weights ι) {Qm Mm V : ι → ℝ} {α Q M εQ εM : ℝ}
    (hα : 0 ≤ α) (hv : ∀ i, V i ≤ α * Qm i - Mm i)
    (hQ : |Q - w.mean Qm| ≤ εQ) (hM : |M - w.mean Mm| ≤ εM) :
    w.mean V - (α * εQ + εM) ≤ α * Q - M := by
  have h := w.mean_mono hv
  rw [Weights.mean_sub, Weights.mean_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hQ).2 hα,
    (abs_sub_le_iff.mp hM).1]

/-- Positive `α Q₀ - M` certifies its own use as a minorant, even on cells
where `x` is positive. Here `xN` denotes the product of the two fields. -/
theorem weight_minorant {α M Klo t xN β f f₀ p : ℝ} (hM : 0 < M) (hlo : 0 < Klo)
    (hK : Klo ≤ K) (ht : t < 1) (ha : 0 ≤ α) (ha' : α ≤ 2 * β * √K)
    (hf : 0 ≤ f) (hf₀ : f₀ ≤ 1)
    (hp : M * p = M * (f - f₀) + β * √K * ((K - 1) / (1 - t) - K * xN))
    (hw : 0 < α * ((Klo - 1) / (1 - t) - Klo * xN) - M) :
    α * ((Klo - 1) / (1 - t) - Klo * xN) - M ≤ M * (1 + 2 * p) := by
  have hq := pos_of_mul_pos_right (hM.trans (sub_pos.mp hw)) ha
  have hh := one_div_pos.mpr (sub_pos.mpr ht)
  have hx : 0 < 1 / (1 - t) - xN := by
    apply pos_of_mul_pos_right _ hlo.le
    rw [sub_div] at hq
    simp only [mul_sub, ← mul_div_assoc, mul_one]
    linarith only [hq, hh]
  have hm : (Klo - 1) / (1 - t) - Klo * xN ≤ (K - 1) / (1 - t) - K * xN := by
    have h := mul_le_mul_of_nonneg_right hK hx.le
    simp only [mul_sub, ← mul_div_assoc, mul_one] at h
    rw [sub_div, sub_div]
    linarith only [h]
  have hβ := mul_le_mul ha' hm hq.le (ha.trans ha')
  linarith only [hp, hβ, mul_le_mul_of_nonneg_left (show -1 ≤ f - f₀ by linarith) hM.le]

/-- Error budgets for the three types of test: at most 4.50 on the uniform
boxes, 3.80 on the first bridge, and 5.30 on the second. -/
theorem field_budgets :
    (4.50 + 1 : ℝ) * (1.4 / 10^7 + 1 / 2^43 + 1 / 10^20) < 1 / 10^6 ∧
    (3.80 + 1 : ℝ) * (3.6 / 10^7 + 1 / 10^13) < 2 / 10^6 ∧
    (5.30 + 1 : ℝ) * (3.6 / 10^7 + 1 / 10^13) < 4 / 10^6 := by
  norm_num

/-- Apply the common coefficient tests to the five fitted fields `D,E,Z,Mm,Qm`
with a single error bound `ε` before forming the weight. The test itself uses
the larger allowance `δ`. In the second weight branch positivity of the
minorant is a consequence, not an extra analytic assumption. -/
theorem uniform_fitted (w : Weights ι) {D V Z E Mm Qm : ι → ℝ}
    {M p f f₀ β t x Klo α ε δ : ℝ}
    (hlo : 0 < Klo) (hk : Klo ≤ K) (hk' : K ≤ Kmax) (ht : t < 1)
    (hM : 0 < M) (hf : 0 ≤ f) (hf₀ : f₀ ≤ 1) (ha : 0 ≤ α) (ha' : α ≤ 2 * β * √K)
    (hp : p = f - f₀ + β * (K * (√K / ((1 - t) * M) - √K * x * (N / M)) -
      √K / ((1 - t) * M)))
    (hδ : (α + 1) * ε ≤ δ)
    (test : ∀ i, Cone Kmax C 15 (D i - δ) (V i - δ) (|Z i| + δ) (|E i| + δ))
    (hv : (0 ≤ p ∧ ∀ i, V i ≤ Mm i) ∨ (∀ i, V i ≤ α * Qm i - Mm i))
    (hd : |d - w.mean D| ≤ ε) (he : |e - w.mean E| ≤ ε)
    (hN : |N - w.mean Z| ≤ ε) (hm : |M - w.mean Mm| ≤ ε)
    (hq : |(Klo - 1) / (1 - t) - Klo * (x * N) - w.mean Qm| ≤ ε) :
    Cone K C 15 d (M * (1 + 2 * p)) N e := by
  have hK := hlo.le.trans hk
  have hεδ : ε ≤ δ := by
    linarith only [hδ, mul_nonneg ha ((abs_nonneg _).trans hd)]
  refine uniform w hK hk' test ?_ ?_ (hN.trans hεδ) (he.trans hεδ)
  · linarith only [hεδ, (abs_sub_le_iff.mp hd).2]
  rcases hv with ⟨hp₀, hv⟩ | hv
  · linarith only [w.mean_mono hv, (abs_sub_le_iff.mp hm).2, hεδ, mul_nonneg hM.le hp₀]
  · have hminor := weight_error w ha hv hq hm
    have hle : w.mean V - δ ≤ α * ((Klo - 1) / (1 - t) - Klo * (x * N)) - M := by
      linarith only [hminor, hδ]
    have hvpos := w.mean_pos (fun i => (test i).weight_pos)
    rw [Weights.mean_sub, Weights.mean_const] at hvpos
    refine hle.trans (weight_minorant hM hlo hk ht ha ha' hf hf₀ ?_ (hvpos.trans_le hle))
    have ht' := sub_pos.mpr ht
    rw [hp]
    field_simp
    ring

/-- Undo the two continuous quotient corrections. `u = x - r`, `j` is the
auxiliary difference, and `z = N/M`. No division by `u` at the diagonal. -/
theorem Cone.angular {M p u P j z : ℝ} (h : Cone K C A d (M * (1 + 2 * p)) N e)
    (hK : 0 ≤ K) (hM : 0 < M) (hP : M * P = d * u ^ 2)
    (hj : M * j = e * u) (hz : M * z = N) :
    0 ≤ P ∧ (√K * u * z) ^ 2 ≤ C * (1 + 2 * p) * P ∧
      j ^ 2 ≤ A / 100 * (1 + 2 * p) * P := by
  have hMM := sq_pos_of_pos hM
  refine ⟨nonneg_of_mul_nonneg_right (hP.symm ▸ mul_nonneg h.price_pos.le (sq_nonneg u)) hM, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hMM).mp
    calc
      _ = K * N ^ 2 * u ^ 2 := by rw [← hz, mul_pow, mul_pow, Real.sq_sqrt hK]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.price.le (sq_nonneg u)
      _ = C * (1 + 2 * p) * M * (d * u ^ 2) := by ring
      _ = _ := by rw [← hP]; ring
  · apply (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0 : ℝ) < 100) hMM)).mp
    calc
      _ = 100 * e ^ 2 * u ^ 2 := by rw [mul_assoc, ← mul_pow, hj, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right h.auxiliary.le (sq_nonneg u)
      _ = A * (1 + 2 * p) * M * (d * u ^ 2) := by ring
      _ = _ := by rw [← hP]; ring

/-! The moving transverse boundary. -/

def b (K : ℝ) : ℝ := (K - 1) / √K

def tangent (k K : ℝ) : ℝ := (k - 1 + (K - k) * ((k + 1) / (2 * k))) / √k

private theorem root_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v ^ 2 - 1) / v ≤ (u ^ 2 - 1 + (v ^ 2 - u ^ 2) * ((u ^ 2 + 1) / (2 * u ^ 2))) / u := by
  have h : 0 ≤ (v - u) ^ 2 * ((u ^ 2 + 1) * v + 2 * u) := by positivity
  field_simp
  linarith only [h]

theorem b_le_tangent {k : ℝ} (hk : 0 < k) (hK : 0 < K) : b K ≤ tangent k K := by
  have h := root_tangent (Real.sqrt_pos_of_pos hk) (Real.sqrt_pos_of_pos hK)
  rwa [Real.sq_sqrt hk.le, Real.sq_sqrt hK.le] at h

theorem b_mono (hk : 0 < K) (h : K ≤ Kmax) : b K ≤ b Kmax := by
  have he {v : ℝ} (hv : 0 < v) : b v = √v - 1 / √v := by
    have hs := Real.sqrt_pos_of_pos hv
    rw [b, sub_div, div_eq_iff hs.ne' |>.mpr (Real.mul_self_sqrt hv.le).symm]
  rw [he hk, he (hk.trans_le h)]
  exact sub_le_sub (Real.sqrt_le_sqrt h)
    (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos_of_pos hk) (Real.sqrt_le_sqrt h))

/-- Direct form of the projection estimate from (M). Test the signed vector
`U + (√K - x) √K eᵢ` and linearize the resulting square at one. -/
theorem signed_projection {G : ι → ι → ℝ} (i : ι) (U : ι → ℝ) {t x T : ℝ}
    (hK : 0 < K) (ht : 0 < t) (hii : G i i = 1) (hs : ∀ j, G j i = G i j)
    (hM : ∀ y : ι → ℝ, K * t * (∑ j, y j) ^ 2 ≤ ∑ j, ∑ k, y j * (y k * G j k))
    (hU : (∑ j, ∑ k, U j * (U k * G j k)) = K / t)
    (hx : ∑ j, U j * G i j = x * √K) (hT : T = t * ∑ j, U j) :
    T ≤ 1 - t * (√K - x) ^ 2 / 2 := by
  classical
  have hform (s : ℝ) : K * t * ((∑ j, U j) + s) ^ 2 ≤
      K / t + (x * √K) * s + s * (x * √K) + s ^ 2 := by
    have h := hM (fun j => U j + if j = i then s else 0)
    simp only [add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true, hU, hii, mul_one, hs] at h
    have hm : (∑ j, U j * (s * G i j)) = s * (x * √K) := by
      rw [← hx, mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    have hm' : (∑ j, ∑ k, if j = i then s * (U k * G j k) else 0) = s * (x * √K) := by
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true, ← mul_sum, hx]
    rw [hm, hm'] at h
    linarith only [h]
  have haux (a : ℝ) : (T + a * √K * t) ^ 2 ≤ 1 + 2 * a * x * t + a ^ 2 * t := by
    apply (mul_le_mul_iff_right₀ hK).mp
    have h := mul_le_mul_of_nonneg_left (hform (a * √K)) ht.le
    rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ ht.ne'] at h
    rw [hT]
    linarith only [h, congrArg (fun v : ℝ => t * (2 * a * x + a ^ 2) * v) (Real.sq_sqrt hK.le)]
  linarith only [haux (√K - x), sq_nonneg (T + (√K - x) * √K * t - 1)]

/-- The optional projection reduction is `δ = √Klo - h` on a cut cell,
and `δ = 0` on an uncut cell. -/
theorem projection_cut {t tmin T x δ : ℝ} (ht : 0 ≤ tmin) (ht' : tmin ≤ t)
    (hp : T ≤ 1 - t * (√K - x) ^ 2 / 2)
    (hδ : δ ^ 2 ≤ (√K - x) ^ 2) : T ≤ 1 - tmin * δ ^ 2 / 2 := by
  have hs := mul_le_mul ht' hδ (sq_nonneg δ) (ht.trans ht')
  linarith only [hp, hs]

theorem cut_sq {Klo h x : ℝ} (hlo : Klo ≤ K) (hh : h ≤ √Klo) (hx : x ≤ h) :
    (√Klo - h) ^ 2 ≤ (√K - x) ^ 2 := by
  have he := sub_le_sub (Real.sqrt_le_sqrt hlo) hx
  exact (sq_le_sq₀ (sub_nonneg.mpr hh) ((sub_nonneg.mpr hh).trans he)).mpr he

def top (k center width R tmax factor u : ℝ) : ℝ :=
  tangent k (center + width * u) / ((1 - tmax) * R) * factor

theorem top_affine (k center width R tmax factor u : ℝ) :
    top k center width R tmax factor u =
      (1 - u) / 2 * top k center width R tmax factor (-1) +
      (1 + u) / 2 * top k center width R tmax factor 1 := by
  unfold top tangent
  ring

theorem top_mono {k center width R tmax factor u v : ℝ} (hk : 0 < k) (hw : 0 ≤ width)
    (hR : 0 < R) (ht : tmax < 1) (hf : 0 ≤ factor) (hu : u ≤ v) :
    top k center width R tmax factor u ≤ top k center width R tmax factor v := by
  have hm : center + width * u ≤ center + width * v :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hw)
  apply mul_le_mul_of_nonneg_right _ hf
  apply div_le_div_of_nonneg_right _ (mul_pos (sub_pos.mpr ht) hR).le
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub hm le_rfl) (by positivity))

/-- Endpoint checks on the affine polynomial control its range on the entire cell.
The upper endpoint may be greater than one. -/
theorem top_bounds {k center width R tmax factor u B : ℝ} (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hl : 0 < top k center width R tmax factor (-1))
    (hord : top k center width R tmax factor (-1) ≤ top k center width R tmax factor 1)
    (hr : top k center width R tmax factor 1 < B) :
    0 < top k center width R tmax factor u ∧ top k center width R tmax factor u < B := by
  rw [top_affine]
  constructor
  · linarith only [hl, mul_nonneg (show 0 ≤ 1 + u by linarith only [hu]) (sub_nonneg.mpr hord)]
  · linarith only [hr, mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hord)]

/-- A single upper-endpoint comparison for the whole parameter box suffices
on each of its subcells, even when the projection reduction is omitted. -/
theorem top_cell_bounds {k center width R tcell tmax factor u B : ℝ}
    (hk : 0 < k) (hw : 0 ≤ width) (hlo : 1 < center - width)
    (hR : 0 < R) (ht : tcell ≤ tmax) (ht' : tmax < 1)
    (hf : 0 < factor) (hf' : factor ≤ 1) (hu : -1 ≤ u) (hu' : u ≤ 1)
    (hB : 0 < B) (hhi : tangent k (center + width) < B * ((1 - tmax) * R)) :
    0 < top k center width R tcell factor u ∧ top k center width R tcell factor u < B := by
  have hden := mul_pos (sub_pos.mpr (ht.trans_lt ht')) hR
  have htpos {v : ℝ} (hv : 1 < v) : 0 < tangent k v := by
    have h := zero_lt_one.trans hv
    exact (div_pos (sub_pos.mpr hv) (Real.sqrt_pos_of_pos h)).trans_le (b_le_tangent hk h)
  apply top_bounds hu hu' _ (top_mono hk hw hR (ht.trans_lt ht') hf.le (by norm_num)) _
  · rw [top, mul_neg_one, ← sub_eq_add_neg]
    exact mul_pos (div_pos (htpos hlo) hden) hf
  · rw [top, mul_one]
    have hpos := htpos (show 1 < center + width by linarith only [hw, hlo])
    apply lt_of_le_of_lt (mul_le_of_le_one_right (div_pos hpos hden).le hf')
    exact (div_lt_iff₀ hden).mpr (hhi.trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hR.le) hB.le))

/-- Tangency at 15, 29, and 23, respectively. Only the first two boxes
require the entire transformed interval to stay below one. -/
theorem tangent_endpoints :
    tangent 15 18 < 1 * ((1 - 1 / 101) * 4.09) ∧
    tangent 29 30 < 1 * ((1 - 1 / 251) * 5.34) ∧
    tangent 23 24 < 1.01 * ((1 - 1 / 181) * (b 24 / (1 - 1 / 181) + 0.005)) := by
  have h₁ : (3.87 : ℝ) ≤ √15 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h₂ : (5.38 : ℝ) ≤ √29 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h₃ : (4.79 : ℝ) ≤ √23 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h₄ : √24 ≤ (4.90 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have h₅ : (24 - 1 : ℝ) / 4.90 ≤ b 24 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h₄
  unfold tangent
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₁) (by norm_num)
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₂) (by norm_num)
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₃)
    rw [mul_add _ (b 24 / _) _, mul_div_cancel₀ _ (show (1 - 1 / 181 : ℝ) ≠ 0 by norm_num)]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left
      (add_le_add h₅ le_rfl) (by norm_num))

/-- The small rectangles use a constant, possibly rounded-up cell boundary.
Taking `factor = 1` also bounds the physical `q` independently of the tangent. -/
theorem flat_upper {R t tmax T factor : ℝ} (hK : 1 ≤ K) (hhi : K ≤ Kmax)
    (hR : 0 < R) (ht : t ≤ tmax) (ht' : tmax < 1) (hT : 0 ≤ T) (hf : T ≤ factor) :
    b K / ((1 - t) * R) * T ≤ b Kmax / ((1 - tmax) * R) * factor := by
  have hden := mul_pos (sub_pos.mpr ht') hR
  have hden' := mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hR.le
  have hb : 0 ≤ b Kmax := div_nonneg (sub_nonneg.mpr (hK.trans hhi)) (Real.sqrt_nonneg _)
  exact mul_le_mul (div_le_div₀ hb (b_mono (zero_lt_one.trans_le hK) hhi) hden hden')
    hf hT (div_nonneg hb hden.le)

/-- The physical transverse coordinate `q = b(K) T / ((1-t)R)` lies in the
moving interval. This does not assume that the entire envelope lies below one. -/
theorem rescale {k center width R t tmax T factor u : ℝ} (hk : 0 < k)
    (hu : K = center + width * u) (hK : 1 ≤ K) (hR : 0 < R) (ht : t ≤ tmax)
    (ht' : tmax < 1) (hT : 0 ≤ T) (hf : T ≤ factor) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ b K / ((1 - t) * R) * T = y * top k center width R tmax factor u := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hb : 0 ≤ b K := div_nonneg (sub_nonneg.mpr hK) (Real.sqrt_nonneg _)
  have hden := mul_pos (sub_pos.mpr ht') hR
  have hden' := mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hR.le
  have hq := mul_nonneg (div_nonneg hb (hden.le.trans hden')) hT
  have htop : b K / ((1 - t) * R) * T ≤ top k center width R tmax factor u := by
    rw [top, ← hu]
    exact mul_le_mul (div_le_div_of_nonneg_left hb hden hden') hf hT
      (div_nonneg hb hden.le) |>.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (b_le_tangent hk hK') hden.le) (hT.trans hf))
  rcases (hq.trans htop).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; exact le_antisymm (htop.trans_eq h.symm) hq⟩
  · exact ⟨_ / _, div_nonneg hq h.le, (div_le_iff₀ h).mpr (by rw [one_mul]; exact htop),
      (div_mul_cancel₀ _ h.ne').symm⟩

end SphericalCovering.BernsteinCone

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.HilbertSeries
open Filter Finset Topology

/-- Shift a graded count, with no contribution from negative degrees. -/
def shift (j : ℕ) (h : ℕ → ℕ) (d : ℕ) := if j ≤ d then h (d-j) else 0

def series (h : ℕ → ℕ) (z : ℝ) := ∑' d, (h d : ℝ) * z^d

/-- Graded dimensions after successively imposing `m` homogeneous relations.
The first row counts all monomials in `N` variables. The loss at degree `d`
is at most the dimension of the source of multiplication by relation `i`. -/
structure Steps (N m : ℕ) (h : ℕ → ℕ → ℕ) (j : ℕ → ℕ) : Prop where
  initial : ∀ d, h 0 d = Nat.multichoose N d
  positive : ∀ i < m, 1 ≤ j i
  decrease : ∀ i < m, ∀ d, h (i+1) d ≤ h i d
  loss : ∀ i < m, ∀ d, h i d ≤ h (i+1) d + shift (j i) (h i) d

variable {z : ℝ} {N m τ : ℕ} {h : ℕ → ℕ → ℕ} {j : ℕ → ℕ}

/-- Ordinary one-variable Hilbert series of the polynomial ring, also for
zero variables (just the degree-zero coefficient). -/
theorem free_hasSum (N : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun d => (Nat.multichoose N d : ℝ) * z^d) (1 / (1-z)^N) := by
  cases N with
  | zero =>
    rw [← hasSum_nat_add_iff' 1]
    simp
  | succ n =>
    have norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz]
    convert hasSum_choose_mul_geometric_of_norm_lt_one n norm using 1
    funext d
    rw [Nat.multichoose_eq, show n+1+d-1 = d+n by omega,
      Nat.choose_symm_of_eq_add (show d+n = d+n from rfl)]

theorem shift_hasSum {a : ℕ → ℕ} {s : ℝ} (k : ℕ)
    (ha : HasSum (fun d => (a d : ℝ) * z^d) s) :
    HasSum (fun d => (shift k a d : ℝ) * z^d) (z^k * s) := by
  rw [← hasSum_nat_add_iff' k]
  convert ha.mul_left (z^k) using 1
  · funext d
    simp only [shift, Nat.le_add_left, ite_true, Nat.add_sub_cancel, pow_add]
    ring
  · exact sub_eq_self.mpr (sum_eq_zero fun d hd => by
      simp [shift, not_le.mpr (mem_range.mp hd)])

theorem Steps.summable (H : Steps N m h j) (hz : 0 ≤ z) (hz1 : z < 1) {i : ℕ} (hi : i ≤ m) :
    Summable (fun d => (h i d : ℝ) * z^d) := by
  induction i with
  | zero => simpa only [H.initial] using (free_hasSum N hz hz1).summable
  | succ i ih =>
    apply Summable.of_nonneg_of_le (fun d => by positivity) _ (ih (by omega))
    intro d
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.decrease i hi d)) (pow_nonneg hz d)

/-- A degree-`j i` relation costs at most the factor `1-z^(j i)`.
No regular-sequence or independence hypothesis is used. -/
theorem Steps.step_lower (H : Steps N m h j) (hz : 0 ≤ z) (hz1 : z < 1) {i : ℕ} (hi : i < m) :
    (1-z^(j i)) * series (h i) z ≤ series (h (i+1)) z := by
  have before := (H.summable hz hz1 hi.le).hasSum
  have after := (H.summable hz hz1 (show i+1 ≤ m from hi)).hasSum
  have bound : series (h i) z ≤ series (h (i+1)) z + z^(j i) * series (h i) z := by
    apply hasSum_le _ before (after.add (shift_hasSum (j i) before))
    intro d
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.loss i hi d)) (pow_nonneg hz d)
  linarith

theorem Steps.lower (H : Steps N m h j) (hz : 0 ≤ z) (hz1 : z < 1) {i : ℕ} (hi : i ≤ m) :
    (1-z)^i / (1-z)^N ≤ series (h i) z := by
  induction i with
  | zero =>
    simp only [pow_zero, series, H.initial, (free_hasSum N hz hz1).tsum_eq, le_refl]
  | succ i ih =>
    have small : z^(j i) ≤ z := by
      simpa using pow_le_pow_of_le_one hz hz1.le (H.positive i hi)
    have pos : 0 ≤ 1-z := sub_nonneg.mpr hz1.le
    rw [pow_succ', mul_div_assoc]
    apply le_trans _ (H.step_lower hz hz1 hi)
    exact mul_le_mul (sub_le_sub_left small _) (ih (by omega)) (by positivity)
      (pos.trans (sub_le_sub_left small _))

variable {K : Type} [Fintype K] (δ v : K → ℕ)

/-- Each shifted free module contributes a single shifted geometric power. -/
theorem shifted_upper {a : ℕ → ℕ} (hz : 0 ≤ z) (hz1 : z < 1)
    (bound : ∀ d, a d ≤ ∑ k, shift (δ k) (Nat.multichoose (v k)) d) :
    series a z ≤ ∑ k, z^(δ k) / (1-z)^(v k) := by
  have upper : HasSum (fun d => ∑ k, (shift (δ k) (Nat.multichoose (v k)) d : ℝ) * z^d)
      (∑ k, z^(δ k) / (1-z)^(v k)) := by
    refine hasSum_sum fun k _ => ?_
    simpa only [mul_one_div] using shift_hasSum (δ k) (free_hasSum (v k) hz hz1)
  have le (d : ℕ) : (a d : ℝ) * z^d ≤
      ∑ k, (shift (δ k) (Nat.multichoose (v k)) d : ℝ) * z^d := by
    rw [← sum_mul, ← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound d)) (pow_nonneg hz d)
  exact hasSum_le le (Summable.of_nonneg_of_le (fun d => by positivity) le upper.summable).hasSum upper

/-- A finite sum of shifted poles of strictly smaller order vanishes after
normalization, approaching one from below. -/
theorem shifted_limit {r : ℕ} (small : ∀ k, v k < r) :
    Tendsto (fun z : ℝ => (1-z)^r * ∑ k, z^(δ k) / (1-z)^(v k)) (𝓝[<] 1) (𝓝 0) := by
  let f := fun z : ℝ => ∑ k, z^(δ k) * (1-z)^(r-v k)
  have zero : f 1 = 0 := sum_eq_zero fun k _ => by
    simp [zero_pow (Nat.sub_pos_of_lt (small k)).ne']
  have cont : Continuous f := by unfold f; fun_prop
  have limit : Tendsto f (𝓝[<] 1) (𝓝 0) := zero ▸ cont.continuousWithinAt
  refine limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have pos := sub_pos.mpr (show z < 1 from hz)
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_div_assoc, eq_div_iff (pow_pos pos _).ne', mul_assoc, ← pow_add,
    Nat.sub_add_cancel (small k).le, mul_comm]

/-- The pole comparison with an analytic upper bound for the final quotient. -/
theorem Steps.comparison (H : Steps N m h j) (hτ : τ ≤ N) (cap : ∀ k, v k ≤ N-τ)
    (upper : ∀ z : ℝ, 0 < z → z < 1 → series (h m) z ≤ ∑ k, z^(δ k) / (1-z)^(v k)) :
    τ ≤ m := by
  by_contra! short
  have lim := shifted_limit δ v (r := N-m) (fun k => by have := cap k; omega)
  apply (one_pos : (0 : ℝ) < 1).not_ge
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (one_pos : (0:ℝ) < 1))]
    with z hz1 hz
  have pos := sub_pos.mpr (show z < 1 from hz1)
  have le := (H.lower (show 0 < z from hz).le hz1 le_rfl).trans (upper z hz hz1)
  apply le_trans _ (mul_le_mul_of_nonneg_left le (pow_nonneg pos.le (N-m)))
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel (by omega : m ≤ N), div_self (pow_pos pos _).ne']

/-- In particular, use `C = 2^N` to count all possible supports in Theorem 25. -/
theorem Steps.comparison_uniform (H : Steps N m h j) (hτ : τ ≤ N) (C : ℕ)
    (upper : ∀ z : ℝ, 0 < z → z < 1 → series (h m) z ≤ C / (1-z)^(N-τ)) : τ ≤ m := by
  apply H.comparison (fun _ : Fin C => 0) (fun _ => N-τ) hτ (fun _ => le_rfl)
  intro z hz hz1
  simpa [nsmul_eq_mul, div_eq_mul_inv] using upper z hz hz1

/-- Theorems 25–26: after counting a spanning family degree by degree,
any finite collection of degree shifts is allowed, including repetitions. -/
theorem Steps.comparison_of_counts (H : Steps N m h j) (hτ : τ ≤ N) (cap : ∀ k, v k ≤ N-τ)
    (upper : ∀ d, h m d ≤ ∑ k, shift (δ k) (Nat.multichoose (v k)) d) : τ ≤ m :=
  H.comparison δ v hτ cap fun _ hz hz1 => shifted_upper δ v hz.le hz1 upper

#check free_hasSum
#print axioms free_hasSum
#check Steps.summable
#print axioms Steps.summable
#check Steps.step_lower
#print axioms Steps.step_lower
#check Steps.lower
#print axioms Steps.lower
#check shifted_limit
#print axioms shifted_limit
#check Steps.comparison
#print axioms Steps.comparison
#check Steps.comparison_uniform
#print axioms Steps.comparison_uniform
#check Steps.comparison_of_counts
#print axioms Steps.comparison_of_counts
end SliceCore.Block.Rectangular.HilbertSeries

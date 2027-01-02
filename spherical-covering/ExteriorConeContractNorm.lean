module

public import ExteriorConeBackwardError
public import ExteriorConeHomogeneousLift
import all ExteriorConeBackwardError

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Set Hermite

/-- Physical-coordinate bounds rounded up to integer ticks. The floor of
one retains the value estimate even for the constant and linear modes. -/
def weight (order k : ℕ) : ℕ :=
  match order with
  | 0 => 1
  | 1 => max 1 ((4*k^2+10)/11)
  | _+2 => max 1 ((8*k^2*(k^2-1)+362)/363)

lemma weight_pos (order k : ℕ) : 0 < weight order k := by
  match order with
  | 0 => exact Nat.zero_lt_one
  | 1 | _+2 => exact Nat.zero_lt_one.trans_le (le_max_left _ _)

noncomputable section
local notation "I" => Icc (-2.25:ℝ) 3.25

def atOrder (order : ℕ) (a x : ℝ) (f : ℝ → ℝ) : ℝ :=
  match order with
  | 0 => f x
  | 1 => diffAt a f x
  | _+2 => diffAt a (diffAt a f) x

def chebSum (n : ℕ) (c : ℕ → ℝ) (z : ℝ) :=
  ∑ k ∈ range n, c k * cheb ((z-0.5)/2.75) k

variable {a x : ℝ} {f g : ℝ → ℝ} {n : ℕ} {c d E : ℕ → ℝ}

lemma atOrder_add (order : ℕ) (hne : x ≠ a) (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) :
    atOrder order a x (fun z => f z + g z) = atOrder order a x f + atOrder order a x g := by
  match order with
  | 0 => rfl
  | 1 =>
    simp only [atOrder, ← first_hermite, hermite_add hne hf hg]
    change (hermite a x f).b + (hermite a x g).b +
      (x-a)*((hermite a x f).d + (hermite a x g).d) = _
    unfold Hermite.first
    ring
  | _+2 => exact congrArg Hermite.d (hermite_add hne hf hg)

lemma atOrder_sub (order : ℕ) (hne : x ≠ a) (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) :
    atOrder order a x (fun z => f z - g z) = atOrder order a x f - atOrder order a x g := by
  match order with
  | 0 => rfl
  | 1 =>
    simp only [atOrder, ← first_hermite, hermite_sub hne hf hg]
    change (hermite a x f).b - (hermite a x g).b +
      (x-a)*((hermite a x f).d - (hermite a x g).d) = _
    unfold Hermite.first
    ring
  | _+2 => exact congrArg Hermite.d (hermite_sub hne hf hg)

lemma atOrder_scale (order : ℕ) (hne : x ≠ a) (hf : DifferentiableAt ℝ f a) (r : ℝ) :
    atOrder order a x (fun z => r * f z) = r * atOrder order a x f := by
  match order with
  | 0 => rfl
  | 1 =>
    simp only [atOrder, ← first_hermite, hermite_scale hne hf]
    change r*(hermite a x f).b + (x-a)*(r*(hermite a x f).d) = _
    rw [Hermite.first, mul_add, mul_left_comm (x-a)]
  | _+2 => exact congrArg Hermite.d (hermite_scale hne hf r)

lemma atOrder_sum {ι : Type*} (order : ℕ) (hne : x ≠ a) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) a) :
    atOrder order a x (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, atOrder order a x (f i) := by
  match order with
  | 0 => rfl
  | 1 =>
    simp only [atOrder, ← first_hermite, hermite_sum hne s f hf, Hermite.first,
      Hermite.sum, mul_sum, sum_add_distrib]
  | _+2 => exact congrArg Hermite.d (hermite_sum hne s f hf)

lemma first_weight (k : ℕ) : (k:ℝ)^2 / 2.75 ≤ weight 1 k := by
  have h : 4*k^2 ≤ 11*weight 1 k := by rw [weight]; omega
  have h' : 4*(k:ℝ)^2 ≤ 11*(weight 1 k:ℝ) := by exact_mod_cast h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2.75)]
  linarith only [h']

lemma second_weight (o k : ℕ) : (k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2) ≤ weight (o+2) k := by
  by_cases hk : k = 0
  · simp [hk]
  have h : 8*k^2*(k^2-1) ≤ 363*weight (o+2) k := by rw [weight]; omega
  have hk' : 1 ≤ k^2 := one_le_pow₀ (Nat.one_le_iff_ne_zero.mpr hk)
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk'] at h'
  push_cast at h'
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6*2.75^2)]
  linarith only [h']

private lemma physical (hx : x ∈ I) : |(x-0.5)/2.75| ≤ 1 := by
  have hp : (0:ℝ) < 2.75 := by norm_num
  rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [hx.1, hx.2]

lemma atOrder_mode_le (order : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) (k : ℕ) :
    |atOrder order a x (mode k)| ≤ weight order k := by
  match order with
  | 0 =>
    rw [atOrder, mode_eq, weight, Nat.cast_one]
    exact cheb_bound (physical hx) k
  | 1 => exact (Backward.first_mode ha hx hne k).trans (first_weight k)
  | o+2 => exact (Backward.second_mode ha hx hne k).trans (second_weight o k)

lemma chebSum_differentiable (n : ℕ) (c : ℕ → ℝ) : Differentiable ℝ (chebSum n c) := by
  unfold chebSum
  simp only [← mode_eq]
  exact Differentiable.fun_sum fun k _ => (mode_differentiable k).const_mul _

lemma atOrder_chebSum (order : ℕ) (hne : x ≠ a) (n : ℕ) (c : ℕ → ℝ) :
    atOrder order a x (chebSum n c) = ∑ k ∈ range n, c k * atOrder order a x (mode k) := by
  unfold chebSum
  simp only [← mode_eq]
  rw [atOrder_sum order hne _ (fun k z => c k * mode k z)
    (fun k _ => (mode_differentiable k a).const_mul _)]
  simp only [atOrder_scale order hne (mode_differentiable _ a)]

lemma chebSum_bound (order : ℕ) (hx : x ∈ I) (hc : ∀ k < n, |c k| ≤ E k) :
    |chebSum n c x| ≤ ∑ k ∈ range n, (weight order k:ℝ) * E k := by
  unfold chebSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hw : (1:ℝ) ≤ weight order k := by exact_mod_cast weight_pos order k
  rw [abs_mul, mul_comm]
  exact mul_le_mul ((cheb_bound (physical hx) k).trans hw)
    (hc k (mem_range.mp hk)) (abs_nonneg _) (zero_le_one.trans hw)

lemma atOrder_chebSum_le (order : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a)
    (hc : ∀ k < n, |c k| ≤ E k) :
    |atOrder order a x (chebSum n c)| ≤ ∑ k ∈ range n, (weight order k:ℝ) * E k := by
  rw [atOrder_chebSum order hne]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul (atOrder_mode_le order ha hx hne k) (hc k (mem_range.mp hk))
    (abs_nonneg _) (by positivity)

lemma atOrder_chebSum_error (order : ℕ) (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a)
    (hc : ∀ k < n, |c k - d k| ≤ E k) :
    |atOrder order a x (chebSum n c) - atOrder order a x (chebSum n d)| ≤
      ∑ k ∈ range n, (weight order k:ℝ) * E k := by
  simpa only [atOrder_chebSum order hne, sub_mul, sum_sub_distrib] using
    atOrder_chebSum_le (c := fun k => c k - d k) order ha hx hne hc

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction

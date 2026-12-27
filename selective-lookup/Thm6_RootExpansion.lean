module

public import Thm6_RootCore

/-! # Theorem 6: expansion at infinity in the reciprocal variable -/

@[expose] public section
namespace SelectiveLookup.Thm6
open Finset

private theorem product_expansion (f : ℕ → ℝ) (n : ℕ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ x : ℝ, 0 < x →
      (∏ i ∈ range n, (x - f i)) / x ^ n =
        1 - (∑ i ∈ range n, f i) * x⁻¹ + R x⁻¹ * x⁻¹ ^ 2 := by
  induction n with
  | zero => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, e⟩ := ih
    refine ⟨fun t => R t * (1 - f n * t) + (∑ i ∈ range n, f i) * f n, by fun_prop, ?_⟩
    intro x hx
    rw [prod_range_succ, pow_succ, mul_div_mul_comm, e x hx, sum_range_succ,
      sub_div, div_self hx.ne', div_eq_mul_inv]
    ring

private theorem falling_expansion (n : ℕ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ x : ℝ, 0 < x →
      falling n x / x ^ n = 1 - (n : ℝ) * (n - 1) / 2 * x⁻¹ + R x⁻¹ * x⁻¹ ^ 2 := by
  have e : (∑ i ∈ range n, (i : ℝ)) = (n : ℝ) * (n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  simpa only [falling, e] using product_expansion (fun i => i) n

/-- The error coefficient extends continuously to reciprocal argument zero. -/
theorem realCount_expansion (k : ℕ) (hk : 2 ≤ k) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ x : ℝ, 0 < x →
      k.factorial * realCount k x / x ^ k =
        1 - (k : ℝ) * ((k : ℝ) - 3) / 2 * x⁻¹ + R x⁻¹ * x⁻¹ ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro x hx
    norm_num [realCount, sum_range_succ, falling, prod_range_succ, Nat.factorial]
    field_simp
    ring
  | succ n _ ih =>
    obtain ⟨R, hR, e⟩ := falling_expansion (n + 1)
    have step (x : ℝ) (hx : 0 < x) :
        (n + 1).factorial * realCount (n + 1) x / x ^ (n + 1) =
        falling (n + 1) x / x ^ (n + 1) + ((n : ℝ) + 1) * x⁻¹ *
          (n.factorial * realCount n x / x ^ n) := by
      rw [realCount, sum_range_succ, ← realCount, mul_add, mul_div_cancel₀ _
        (show ((n + 1).factorial : ℝ) ≠ 0 by positivity), Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp
      ring
    obtain ⟨S, hS, d⟩ := ih
    refine ⟨fun t => R t + (n + 1 : ℝ) * (S t * t - (n : ℝ) * (n - 3) / 2),
      by fun_prop, ?_⟩
    intro x hx
    rw [step x hx, e x hx, d x hx]
    push_cast
    ring

private theorem pow_gap {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (n : ℕ) :
    (a - b) * a ^ n ≤ a ^ (n + 1) - b ^ (n + 1) := by
  rw [pow_succ, pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h n) hb]

private theorem abs_pow_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 1 / 2 ≤ b) (n : ℕ) :
    |a - b| * a * (1 / 2 : ℝ) ^ n ≤ |a ^ (n + 2) - b ^ (n + 2)| := by
  have hb' : 0 ≤ b := by linarith
  have step (u v : ℝ) (h : v ≤ u) (hv : 0 ≤ v) (hu : a ≤ u) (hp : 1 / 2 ≤ u) :
      |u - v| * a * (1 / 2 : ℝ) ^ n ≤ |u ^ (n + 2) - v ^ (n + 2)| := by
    rw [abs_of_nonneg (sub_nonneg.mpr h), mul_assoc]
    refine le_trans ?_ ((pow_gap hv h (n + 1)).trans (le_abs_self _))
    rw [pow_succ' u n]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hu (pow_le_pow_left₀ (by norm_num) hp n) (by positivity) (ha.trans hu))
      (sub_nonneg.mpr h)
  rcases le_total b a with h | h
  · exact step a b h hb' le_rfl (hb.trans h)
  · rw [abs_sub_comm, abs_sub_comm (a ^ _)]
    exact step b a h ha h hb

/-- A uniform error estimate on the increasing branch, with `X^k = k! M`.
The factor `X` on the left gives the reciprocal-scale correction. -/
theorem realCount_correction {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ r X : ℝ, k ≤ r → 0 ≤ X →
      X ^ k = k.factorial * realCount k r →
      |r - (X + ((k : ℝ) - 3) / 2)| * X ≤ C := by
  let d := ((k : ℝ) - 3) / 2
  obtain ⟨R, hR, e⟩ := realCount_expansion k hk
  obtain ⟨S, hS, f⟩ := product_expansion (fun _ => d) k
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) (f := fun t => R t - S t) (hR.sub hS).continuousOn
  let A := (1 / 2 : ℝ) ^ (k - 2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(|B| + 1) / A, by positivity, ?_⟩
  intro r X hr hX h
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 1 ≤ r := by linarith
  have hp : 0 < r := by linarith
  have hb : 1 / 2 ≤ (r - d) / r := by
    rw [le_div_iff₀ hp]; unfold d; linarith
  have g := abs_pow_gap (div_nonneg hX hp.le) hb (k - 2)
  rw [Nat.sub_add_cancel hk, div_pow X r, div_pow (r - d) r, h, e r hp] at g
  have fs := f r hp
  simp only [prod_const, card_range, sum_const, nsmul_eq_mul] at fs
  rw [fs] at g
  have id : 1 - (k : ℝ) * (k - 3) / 2 * r⁻¹ + R r⁻¹ * r⁻¹ ^ 2 -
      (1 - (k : ℝ) * d * r⁻¹ + S r⁻¹ * r⁻¹ ^ 2) = (R r⁻¹ - S r⁻¹) * r⁻¹ ^ 2 := by
    unfold d; ring
  rw [id, abs_mul, abs_of_nonneg (sq_nonneg r⁻¹), ← sub_div, abs_div, abs_of_pos hp,
    show X - (r - d) = -(r - (X + d)) by ring, abs_neg] at g
  have bound := hB r⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hr'⟩
  rw [Real.norm_eq_abs] at bound
  apply (le_div_iff₀ hA).mpr
  change |r - (X + d)| * X * (1 / 2 : ℝ) ^ (k - 2) ≤ _
  apply le_trans _ (show |R r⁻¹ - S r⁻¹| ≤ |B| + 1 by linarith [le_abs_self B])
  apply le_of_mul_le_mul_right _ (show 0 < r⁻¹ ^ 2 by positivity)
  convert g using 1
  ring

#print axioms realCount_expansion
#print axioms realCount_correction
end SelectiveLookup.Thm6

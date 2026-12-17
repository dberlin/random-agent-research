module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace PartialComposition
open Finset

/-- The focal-distance description implies the quadratic inequality of the
ellipse with semiaxes `a` and `sqrt (a^2 - 1)`. -/
theorem ellipse {a x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (left : s ^ 2 = (x + 1) ^ 2 + y ^ 2) (right : t ^ 2 = (x - 1) ^ 2 + y ^ 2)
    (h : s + t ≤ 2 * a) :
    (a ^ 2 - 1) * x ^ 2 + a ^ 2 * y ^ 2 ≤ a ^ 2 * (a ^ 2 - 1) := by
  have h₁ : 0 ≤ 4 * a ^ 2 - (s + t) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*a + (s+t) by linarith)]
  have h₂ : 0 ≤ 4 * a ^ 2 - (s - t) ^ 2 := by nlinarith [mul_nonneg hs ht]
  have eq : (4 * a ^ 2 - (s + t) ^ 2) * (4 * a ^ 2 - (s - t) ^ 2) =
      (4 * a ^ 2 - s ^ 2 - t ^ 2) ^ 2 - 4 * s ^ 2 * t ^ 2 := by ring
  rw [left, right] at eq
  nlinarith [mul_nonneg h₁ h₂]

/-- A finite sum of Cauchy estimates for one class of discarded coefficients.
`q` denotes reciprocal radii, `N` is the first forbidden exponent at `j`,
and the index at `j` is shifted down by `N`. Entries beyond the support
of the class can be set to zero. -/
theorem box_tail {I : Type} [Fintype I] [DecidableEq I] (d N : ℕ) (hN : N ≠ 0)
    (j : I) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (small : ∑ i, q i ≤ 1/2)
    (c : (I → Fin d) → ℝ)
    (bound : ∀ α, |c α| ≤ (2*q j)^N * ∏ i, (q i)^(α i).val) :
    |∑ α, c α| ≤ 4*q j := by
  let S := fun i => ∑ k : Fin d, (q i)^k.val
  have geom (i : I) : S i * (1-q i) ≤ 1 := by
    unfold S
    rw [Fin.sum_univ_eq_sum_range (fun k => (q i)^k), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (hq i) _)
  have add (s : Finset I) : ∏ i ∈ s, S i ≤ 1 + 2 * ∑ i ∈ s, q i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have total := (sum_le_univ_sum_of_nonneg (s := insert i s) hq).trans small
      rw [sum_insert hi] at total
      rw [prod_insert hi, sum_insert hi]
      have hs : 0 ≤ ∑ k ∈ s, q k := sum_nonneg fun k _ => hq k
      have h₁ : 0 ≤ S i := sum_nonneg fun _ _ => pow_nonneg (hq i) _
      apply (mul_le_mul_iff_of_pos_right (show 0 < 1 - q i by linarith)).mp
      have h₂ := mul_le_mul_of_nonneg_right (geom i) (show 0 ≤ 1 + 2 * ∑ k ∈ s, q k by linarith)
      have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih h₁)
        (show 0 ≤ 1 - q i by linarith)
      linarith [mul_le_mul_of_nonneg_left total (hq i)]
  have qj := (single_le_sum (fun i _ => hq i) (mem_univ j)).trans small
  have hp := pow_le_of_le_one (show 0 ≤ 2*q j by linarith [hq j])
    (show 2*q j ≤ 1 by linarith) hN
  calc
    _ ≤ ∑ α, |c α| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : I → Fin d, (2*q j)^N * ∏ i, (q i)^(α i).val :=
      sum_le_sum fun α _ => bound α
    _ = (2*q j)^N * ∏ i, S i := by
      rw [← mul_sum, ← Fintype.prod_sum (fun i (k : Fin d) => (q i)^k.val)]
    _ ≤ (2*q j)^N * 2 := mul_le_mul_of_nonneg_left (by linarith [add univ])
        (pow_nonneg (by linarith [hq j]) _)
    _ ≤ _ := by linarith

/-- Keep the amplitude only at a legal point with the specified correct sign. -/
noncomputable def keep (g ψ v : ℝ) := if g = 1 ∧ 0 < ψ then v else 0

private theorem pointwise {g μ ψ v w : ℝ} (hμ : 0 ≤ μ)
    (hg : (g = 0 ∧ μ = 0) ∨ g = 1 ∨ g = -1)
    (hv : v ^ 2 = |ψ|) (hw : w ^ 2 = |ψ|) (hvw : v*w = ψ) :
    let p := keep g ψ v
    let m := keep (-g) (-ψ) v
    μ - 3 * |μ*g - ψ| ≤ 2*v*(p+m) - v*v - (w-(p-m))^2 ∧
      p^2 + m^2 ≤ μ + |μ*g - ψ| := by
  have ha := le_abs_self (μ*g-ψ)
  have hb := neg_le_abs (μ*g-ψ)
  have hc := abs_nonneg (μ*g-ψ)
  rcases hg with ⟨rfl, rfl⟩ | rfl | rfl
  · simp [keep] at *
    nlinarith [abs_nonneg ψ]
  · by_cases hp : 0 < ψ
    · rw [abs_of_pos hp] at hv hw
      norm_num [keep, hp] at ha hb hc ⊢
      constructor <;> linarith
    · rw [abs_of_nonpos (le_of_not_gt hp)] at hv hw
      norm_num [keep, hp] at ha hb hc ⊢
      constructor <;> linarith
  · by_cases hm : 0 < -ψ
    · rw [abs_of_neg (by linarith : ψ < 0)] at hv hw
      norm_num [keep, hm] at ha hb hc ⊢
      constructor <;> linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ ψ)] at hv hw
      norm_num [keep, hm] at ha hb hc ⊢
      constructor <;> linarith

section Compression
variable {X : Type} [Fintype X]

/-- Compression to legal sign supports. The real form is `B x y = xᵀAy`.
There is no normalization of the dual vector and no bound on the number
of illegal coordinates. The two inequalities control coupling and length. -/
theorem compression (g μ ψ v w : X → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hμ : ∀ i, 0 ≤ μ i) (mass : ∑ i, μ i = 1)
    (hg : ∀ i, (g i = 0 ∧ μ i = 0) ∨ g i = 1 ∨ g i = -1)
    (loss : ∑ i, |μ i*g i - ψ i| ≤ 1/8)
    (hv : ∀ i, v i ^ 2 = |ψ i|) (hw : ∀ i, w i ^ 2 = |ψ i|)
    (hvw : ∀ i, v i * w i = ψ i)
    (B : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) (upper : ∀ x, B x x ≤ r * ∑ i, (x i)^2)
    (top : ∀ x, B v x = r * ∑ i, v i * x i) (ker : ∀ x, B w x = 0) :
    let p := fun i => keep (g i) (ψ i) (v i)
    let m := fun i => keep (-g i) (-ψ i) (v i)
    5*r/32 ≤ B p m ∧ (∑ i, (p i)^2) + (∑ i, (m i)^2) ≤ 9/8 := by
  intro p m
  have localBound := fun i => pointwise (hμ i) (hg i) (hv i) (hw i) (hvw i)
  constructor
  · have h : (∑ i, (μ i - 3*|μ i*g i - ψ i|)) ≤
        ∑ i, (2*(v i*p i) + 2*(v i*m i) - v i*v i - (w i-(p i-m i))^2) := by
      refine sum_le_sum fun i _ => ?_
      have h₀ : μ i - 3*|μ i*g i - ψ i| ≤
          2*v i*(p i+m i) - v i*v i - (w i-(p i-m i))^2 := (localBound i).1
      linarith
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, mass] at h
    have hp := pos (v - (p + m))
    have hm := upper (w - (p - m))
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      Pi.sub_apply, symm p v, symm m v, symm p w, symm m w, symm m p, top, ker] at hp hm
    linarith [mul_le_mul_of_nonneg_left h hr, mul_le_mul_of_nonneg_left loss hr]
  · have h : ∑ i, ((p i)^2 + (m i)^2) ≤ ∑ i, (μ i + |μ i*g i - ψ i|) :=
      sum_le_sum fun i _ => (localBound i).2
    rw [sum_add_distrib, sum_add_distrib, mass] at h
    linarith

/-- The linear term of squared amplitudes recovers the selected law exactly,
including at coordinates where both singular vectors vanish. -/
theorem recover (p m ap am κ z : ℝ) (hκ : κ ≠ 0)
    (hp : p * am = κ * p^2) (hm : m * ap = κ * m^2) :
    (p^2 + m^2)/2 + z/(2*κ) * (p*am - m*ap) =
      ((1+z)*p^2 + (1-z)*m^2)/2 := by
  rw [hp, hm, ← mul_sub, ← mul_assoc, ← div_div, div_mul_cancel₀ _ hκ]
  ring
end Compression

section Isolation
variable {S J : Type} [Fintype S] [Fintype J] [DecidableEq J]

/-- Bessel's inequality for weighted color averages, including the mask of
true terms. Only pairwise orthogonality, not independent colors, is needed. -/
theorem color_energy (weight f : S → ℝ) (color : J → S → ℝ) (mask : J → ℝ)
    (hw : ∀ s, 0 ≤ weight s) (mass : ∑ s, weight s = 1)
    (bounded : ∀ s, |f s| ≤ 1) (hm : ∀ j, mask j ≤ 1)
    (orth : ∀ i j, ∑ s, weight s * (color i s * color j s) = if i = j then 1 else 0) :
    let c := fun j => ∑ s, weight s * (color j s * f s)
    ∑ j, mask j * (c j)^2 ≤ 1 := by
  intro c
  let u := fun s => ∑ j, c j * color j s
  have proj (i : J) : ∑ s, weight s * (color i s * u s) = c i := by
    simp only [u, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, c j * ∑ s, weight s * (color i s * color j s) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
      _ = c i := by simp [orth]
  have pair (v : S → ℝ) : ∑ s, weight s * (u s * v s) =
      ∑ j, c j * ∑ s, weight s * (color j s * v s) := by
    simp only [u, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring
  have h : ∑ s, (2 * (weight s * (u s * f s)) - weight s * (u s * u s)) ≤
      ∑ s, weight s := by
    refine sum_le_sum fun s _ => ?_
    have hb := abs_le.mp (bounded s)
    have hs : 2*(u s*f s) - u s*u s ≤ 1 := by nlinarith [sq_nonneg (u s - f s)]
    linarith [mul_le_mul_of_nonneg_left hs (hw s)]
  rw [sum_sub_distrib, ← mul_sum, pair f, pair u, mass] at h
  simp only [proj] at h
  change 2 * (∑ j, c j * c j) - (∑ j, c j * c j) ≤ 1 at h
  calc
    _ ≤ ∑ j, c j * c j := by
      refine sum_le_sum fun j _ => ?_
      nlinarith [mul_le_mul_of_nonneg_right (hm j) (sq_nonneg (c j))]
    _ ≤ 1 := by linarith

/-- A single isolated term forces a large Fourier coefficient. -/
theorem isolated_color (weight f color : S → ℝ) (hw : ∀ s, 0 ≤ weight s)
    (mass : ∑ s, weight s = 1) (margin : ∀ s, 1/3 ≤ color s * f s) :
    1/9 ≤ (∑ s, weight s * (color s * f s))^2 := by
  have h : (∑ s, weight s * (1/3)) ≤ ∑ s, weight s * (color s * f s) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (margin s) (hw s)
  rw [← sum_mul, mass] at h
  nlinarith

/-- First two factorial moments suffice to isolate one witness. -/
theorem isolate (weight : S → ℝ) (count : S → ℕ) (t : ℝ) (hw : ∀ s, 0 ≤ weight s)
    (ht : 1/4 ≤ t) (ht' : t ≤ 1/2) (first : ∑ s, weight s * count s = t)
    (second : ∑ s, weight s * ((count s : ℝ) * (count s - 1 : ℝ)) ≤ t^2) :
    1/8 ≤ ∑ s, if count s = 1 then weight s else 0 := by
  have h : (∑ s, (weight s * count s - weight s * ((count s : ℝ) * (count s - 1 : ℝ)))) ≤
      ∑ s, if count s = 1 then weight s else 0 := by
    refine sum_le_sum fun s _ => ?_
    rcases Nat.eq_zero_or_pos (count s) with hz | hp
    · simp [hz]
    by_cases he : count s = 1
    · simp [he]
    rw [ite_eq_right he]
    have h₂ : (2 : ℝ) ≤ count s := by exact_mod_cast (show 2 ≤ count s by omega)
    have h₃ : (count s : ℝ) ≤ count s * (count s - 1 : ℝ) := by nlinarith
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h₃ (hw s))
  rw [sum_sub_distrib, first] at h
  nlinarith
end Isolation

#print axioms ellipse
#print axioms box_tail
#print axioms compression
#print axioms recover
#print axioms color_energy
#print axioms isolated_color
#print axioms isolate
end PartialComposition

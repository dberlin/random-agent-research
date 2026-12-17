module

public import TwoWindowsPhase
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.Int.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals

/-! A squared Dirichlet kernel has summable tails on a separated sample.
The elementary argument avoids any uniformity dependence on the window width. -/
@[expose] public section
namespace GrowingBudget.Windows
noncomputable section
open Finset

/-- A length `2N` (unnormalized) geometric sum. -/
def kernel (N : ℕ) (x : ℝ) : ℂ := ∑ k ∈ range (2*N), phase (k*x)

private def arc (N : ℕ) (x : ℝ) : ℕ := ⌊(N:ℝ) * Int.fract x⌋₊

private theorem arc_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : arc N x < N := by
  rw [arc, Nat.floor_lt' hN.ne']
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hN)

private theorem same_arc {N : ℕ} {x y : ℝ} (e : arc N x = arc N y) :
    |(N:ℝ) * (Int.fract x - Int.fract y)| < 1 := by
  have bounds (z : ℝ) : (arc N z : ℝ) ≤ N * Int.fract z ∧
      (N:ℝ) * Int.fract z < arc N z + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg z)), Nat.lt_floor_add_one _⟩
  have hx := bounds x
  rw [e] at hx
  rw [abs_lt]; constructor <;> linarith [bounds y]

/-- Multiplication by any power of two preserves separation of odd-denominator
fractions, with the original product of denominators as separation scale. -/
private theorem arc_inj {x y : ℚ} {N : ℕ}
    (hx : 0 ≤ x ∧ x < 1 ∧ Odd x.den) (hy : 0 ≤ y ∧ y < 1 ∧ Odd y.den)
    (hn : x.den * y.den ≤ N) (s : ℕ) (t : ℝ)
    (e : arc N (2^s*(x:ℝ)-t) = arc N (2^s*(y:ℝ)-t)) : x = y := by
  let d := x.den * y.den
  let a := x.num*y.den - y.num*x.den
  have hd : 0 < d := Nat.mul_pos x.den_pos y.den_pos
  have hD : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have clear (u : ℚ) : (u.den:ℝ) * u = u.num := by exact_mod_cast u.den_mul_eq_num
  have ha : (a:ℝ) = d * ((x:ℝ)-y) := by
    unfold a d
    push_cast
    rw [← clear x, ← clear y]
    ring
  let u := (2:ℝ)^s*x-t
  let v := (2:ℝ)^s*y-t
  let z := ⌊u⌋ - ⌊v⌋
  have hc : ((2^s*a - d*z : ℤ) : ℝ) = d * (Int.fract u - Int.fract v) := by
    unfold z
    push_cast
    rw [ha, Int.fract, Int.fract]
    unfold u v
    ring
  have hsmall : |((2^s*a - d*z : ℤ) : ℝ)| < 1 := by
    rw [hc, abs_mul, abs_of_pos hD]
    have h := same_arc e
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg _)) h
  have hi : |2^s*a - d*z| < 1 := by exact_mod_cast hsmall
  rw [abs_lt] at hi
  have cop : IsCoprime (d:ℤ) 2 := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact (hx.2.2.mul hy.2.2).coprime_two_right
  have dv : (d:ℤ) ∣ 2^s*a := ⟨z, by omega⟩
  obtain ⟨c,hc'⟩ := (cop.pow_right (n := s)).dvd_of_dvd_mul_left dv
  rw [hc', Int.cast_mul, Int.cast_natCast] at ha
  have he := mul_left_cancel₀ hD.ne' ha
  have hb : |(c:ℝ)| < 1 := by
    rw [he, abs_lt]
    constructor <;> linarith [show (0:ℝ) ≤ x by exact_mod_cast hx.1,
      show (x:ℝ) < 1 by exact_mod_cast hx.2.1, show (0:ℝ) ≤ y by exact_mod_cast hy.1,
      show (y:ℝ) < 1 by exact_mod_cast hy.2.1]
  have hci : |c| < 1 := by exact_mod_cast hb
  rw [abs_lt] at hci
  rw [show c = 0 by omega, Int.cast_zero] at he
  exact_mod_cast sub_eq_zero.mp he.symm

private theorem chord (x : ℝ) :
    4 * min (Int.fract x) (1-Int.fract x) ≤ ‖phase x - 1‖ := by
  let y := Int.fract x
  let z := min y (1-y)
  have hz : 0 ≤ z := le_min (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)
  have hhalf : z ≤ 1/2 := by
    have h1 : z ≤ y := min_le_left _ _
    have h2 : z ≤ 1-y := min_le_right _ _
    linarith
  have hsin : Real.sin (Real.pi*z) = Real.sin (Real.pi*y) := by
    unfold z
    rcases le_total y (1-y) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, mul_sub, mul_one, Real.sin_pi_sub]
  have hs := Real.mul_le_sin (show 0 ≤ Real.pi*z by positivity) (by
    linarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le])
  rw [hsin, show 2/Real.pi * (Real.pi*z) = 2*z by field_simp] at hs
  have hf : phase x = phase (Int.fract x) := by
    conv_lhs => rw [← Int.fract_add_floor x, phase_add, phase_int, mul_one]
  rw [hf, phase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, show 2*Real.pi*Int.fract x/2 = Real.pi*y by unfold y; ring]
  exact le_trans (by linarith only [hs]) (le_abs_self _)

private def tailWeight (i : ℕ) : ℝ := (2/((i:ℝ)+1))^2

private theorem sum_tail (N : ℕ) : (∑ i ∈ range N, tailWeight i) ≤ 8 := by
  have h (i : ℕ) : tailWeight i ≤ 8 / ((i:ℝ)+1) - 8 / ((i:ℝ)+1+1) := by
    unfold tailWeight
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hs := sum_range_sub' (fun i : ℕ => 8 / ((i:ℝ)+1)) N
  apply (sum_le_sum (s := range N) fun i _ => h i).trans
  push_cast at hs
  linarith [show 0 ≤ 8 / ((N:ℝ)+1) by positivity]

private theorem kernel_tail {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ‖kernel N x‖^2 ≤ (N:ℝ)^2 * (tailWeight (arc N x) + tailWeight (N-1-arc N x)) := by
  have ht : ‖kernel N x‖ ≤ 2*N := by
    unfold kernel
    apply (norm_sum_le _ _).trans
    simp [norm_phase]
  have hg : ‖kernel N x‖ * ‖phase x-1‖ ≤ 2 := by
    rw [← norm_mul, kernel]
    simp_rw [phase_mul]
    rw [geom_sum_mul]
    apply (norm_sub_le _ _).trans
    norm_num [norm_pow, norm_phase]
  have step (i : ℕ) (hi : (i:ℝ) ≤ N * min (Int.fract x) (1-Int.fract x)) :
      ‖kernel N x‖^2 ≤ (N:ℝ)^2 * tailWeight i := by
    unfold tailWeight
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (i:ℝ)+1)]
    by_cases h : i = 0
    · simpa [h, mul_comm] using ht
    have h4 : 4*(i:ℝ) ≤ N * ‖phase x-1‖ := by
      linarith only [hi, mul_le_mul_of_nonneg_left (chord x) (Nat.cast_nonneg N)]
    have h1 : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith only [mul_le_mul_of_nonneg_left h4 (norm_nonneg (kernel N x)),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left h1 (norm_nonneg (kernel N x)), Nat.cast_nonneg (α := ℝ) N]
  rw [mul_add]
  rcases le_total (Int.fract x) (1-Int.fract x) with h|h
  · refine le_add_of_le_of_nonneg (step _ ?_) (by unfold tailWeight; positivity)
    rw [min_eq_left h]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
  · refine le_add_of_nonneg_of_le (by unfold tailWeight; positivity) (step _ ?_)
    have hi := arc_lt hN x
    rw [min_eq_right h, Nat.cast_sub (by omega : arc N x ≤ N-1), Nat.cast_sub hN, Nat.cast_one]
    unfold arc
    linarith only [Nat.lt_floor_add_one ((N:ℝ) * Int.fract x)]

/-- The squared kernel has a uniform row bound on all the shifted samples. -/
theorem kernel_sum {n : ℕ} {S : Finset ℚ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1 ∧ Odd x.den ∧ x.den ≤ 2^n) (s : ℕ) (t : ℝ) :
    (∑ x ∈ S, ‖kernel (2^(2*n)) (2^s*(x:ℝ)-t)‖^2) ≤ 16*((2:ℝ)^(2*n))^2 := by
  let N := 2^(2*n)
  have hN : 0 < N := by unfold N; positivity
  let f := fun x : ℚ => arc N (2^s*(x:ℝ)-t)
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := hS x hx
    obtain ⟨hy₁,hy₂,hy₃,hy₄⟩ := hS y hy
    exact arc_inj ⟨hx₁,hx₂,hx₃⟩ ⟨hy₁,hy₂,hy₃⟩ (by
      unfold N; rw [two_mul, pow_add]; exact Nat.mul_le_mul hx₄ hy₄) s t e
  have sub : S.image f ⊆ range N := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (arc_lt hN _)
  calc
    _ ≤ ∑ x ∈ S, (N:ℝ)^2 * (tailWeight (f x) + tailWeight (N-1-f x)) :=
      sum_le_sum fun _ _ => kernel_tail hN _
    _ = (N:ℝ)^2 * ∑ i ∈ S.image f, (tailWeight i + tailWeight (N-1-i)) := by
      rw [sum_image inj, mul_sum]
    _ ≤ (N:ℝ)^2 * ∑ i ∈ range N, (tailWeight i + tailWeight (N-1-i)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i _ _; unfold tailWeight; positivity
    _ ≤ (N:ℝ)^2 * 16 := by
      rw [sum_add_distrib, sum_range_reflect tailWeight N]
      exact mul_le_mul_of_nonneg_left (by linarith [sum_tail N]) (sq_nonneg _)
    _ = _ := by unfold N; push_cast; ring

end
end GrowingBudget.Windows

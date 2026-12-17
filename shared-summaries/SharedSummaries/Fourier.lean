module

public import SharedSummaries.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Field

/-! Fourier conventions for both the dyadic grid and the prime moduli. -/
@[expose] public section
namespace SharedSummaries
open Finset
open scoped ComplexConjugate
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x : ℝ) : ℂ) * Complex.I)

def trig {n : ℕ} (f : Word n → ℝ) (x : ℝ) : ℂ :=
  (∑ y : Word n, (f y : ℂ) * phase (value y * x)) / (2:ℂ)^n

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_mul (k : ℕ) (x : ℝ) : phase (k*x) = phase x ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_nat (n : ℕ) : phase n = 1 := by
  unfold phase
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2
  push_cast
  ring

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = star (phase x) := by
  change phase (-x) = conj (phase x)
  simp [phase, ← Complex.exp_conj, map_ofNat]

theorem phase_sub (x y : ℝ) : phase (x-y) = phase x * star (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_ortho_zero {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∑ k ∈ range d, phase ((m:ℝ) * ((k:ℝ)/d)) = if d ∣ m then (d:ℂ) else 0 := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  let z := phase ((m:ℝ)/d)
  have hz : z = 1 ↔ d ∣ m := by
    unfold z phase
    convert Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := m) hd.ne' using 3
    push_cast
    ring
  have hz' : z^d = 1 := by
    unfold z
    rw [← phase_mul, mul_div_cancel₀ _ hd', phase_nat]
  have eq (k : ℕ) : phase ((m:ℝ) * ((k:ℝ)/d)) = z^k := by
    unfold z
    rw [← phase_mul]
    congr 1
    ring
  simp only [eq]
  split_ifs with h
  · simp [hz.mpr h]
  · exact (mul_eq_zero.mp ((geom_sum_mul z d).trans (sub_eq_zero.mpr hz'))).resolve_right
      (sub_ne_zero.mpr (mt hz.mp h))

theorem phase_ortho_mod {p : ℕ} (hp : 0 < p) (a d : ℕ) :
    (∑ j ∈ range p, phase (a * ((j:ℝ)/p)) * star (phase (d * ((j:ℝ)/p)))) =
      if a % p = d % p then (p : ℂ) else 0 := by
  have hle : d ≤ a + d*p := by nlinarith
  have eq (j : ℕ) : phase (a * ((j:ℝ)/p)) * star (phase (d * ((j:ℝ)/p))) =
      phase (((a+d*p-d : ℕ) : ℝ) * ((j:ℝ)/p)) := by
    rw [← phase_sub, Nat.cast_sub hle]
    push_cast
    rw [show ((a:ℝ) + d*p - d) * (j/p) = (a * ((j:ℝ)/p) - d * ((j:ℝ)/p)) +
      ((d*j : ℕ) : ℝ) by push_cast; field_simp; ring, phase_add, phase_nat, mul_one]
  have hiff : p ∣ a+d*p-d ↔ a % p = d % p := by
    rw [← Nat.modEq_iff_dvd' hle]
    change d % p = (a+d*p) % p ↔ _
    rw [Nat.add_mul_mod_self_right, eq_comm]
  simp only [eq, phase_ortho_zero hp, hiff]

theorem phase_ortho {d m n : ℕ} (hm : m < d) (hn : n < d) :
    ∑ k ∈ range d, phase (((m:ℝ) - n) * ((k:ℝ)/d)) = if m = n then (d:ℂ) else 0 := by
  simp only [sub_mul, phase_sub, phase_ortho_mod (Nat.zero_lt_of_lt hm),
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]

theorem trig_parseval {n : ℕ} (f : Word n → ℝ) :
    (∑ k ∈ range (2^n), ‖trig f ((k:ℝ)/2^n)‖^2) = (∑ y, (f y)^2) / (2:ℝ)^n := by
  let N := 2^n
  let u (k : ℕ) (y : Word n) := phase (value y * ((k:ℝ)/2^n))
  have cross (y z : Word n) : ∑ k ∈ range N, u k y * conj (u k z) =
      if y = z then (2:ℂ)^n else 0 := by
    have h := phase_ortho_mod (show 0 < 2^n by positivity) (value y) (value z)
    have hv : value y = value z ↔ y = z := ⟨fun h => by
      simpa only [bits_value] using congrArg (bits n) h, congrArg value⟩
    simp only [Nat.mod_eq_of_lt (value_lt y), Nat.mod_eq_of_lt (value_lt z), hv] at h
    push_cast at h
    exact h
  apply Complex.ofReal_injective
  push_cast
  have expand (k : ℕ) :
      (‖trig f ((k:ℝ)/2^n)‖ : ℂ)^2 =
      (∑ y, ∑ z, (f y : ℂ) * f z * (u k y * conj (u k z))) / ((2:ℂ)^n)^2 := by
    rw [← Complex.mul_conj']
    change ((∑ y, (f y : ℂ) * u k y) / (2:ℂ)^n) * conj _ = _
    simp only [trig, map_div₀, map_sum, map_mul, Complex.conj_ofReal, map_pow, map_ofNat,
      div_mul_div_comm, sq, sum_mul, mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    unfold u
    ring
  simp only [expand, ← sum_div]
  rw [sum_comm]
  have diag (y : Word n) : (∑ k ∈ range (2^n), ∑ z, (f y : ℂ) * f z *
      (u k y * conj (u k z))) = (f y : ℂ)^2 * (2:ℂ)^n := by
    rw [sum_comm]
    simp only [← mul_sum, show 2^n = N from rfl, cross]
    simp [sq]
  simp only [diag, ← sum_mul]
  field_simp

theorem phase_centered {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (∑ j ∈ Ico 1 p, phase (m * ((j:ℝ)/p))) =
    (if p ∣ m then (p:ℂ) else 0) - 1 := by
  have h := phase_ortho_zero hp m
  rw [← sum_range_add_sum_Ico _ hp] at h
  simp only [sum_range_one, Nat.cast_zero, zero_div, mul_zero, phase_zero] at h
  exact eq_sub_of_add_eq (by rw [add_comm, h])

theorem discrepancy_fourier {b : ℕ} (f : Word (2*b) → ℝ) (g : ℕ → ℝ) :
    (discrepancy b f g : ℂ) = ∑ p ∈ primes b, ∑ j ∈ Ico 1 p,
      ((g p : ℂ)/p) * trig f ((j:ℝ)/p) := by
  unfold discrepancy trig
  push_cast
  simp only [← mul_div_assoc _ _ ((2:ℂ)^(2*b)), ← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have hpos := (mem_filter.mp hp).2.pos
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← mul_sum, phase_centered hpos]
  have hne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  split_ifs <;> push_cast <;> field_simp [hne]
  ring

theorem discrepancy_le {b : ℕ} (f : Word (2*b) → ℝ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ primes b, |g p| ≤ 1) :
    |discrepancy b f g| ≤ (∑ p ∈ primes b, ∑ j ∈ Ico 1 p,
      ‖trig f ((j:ℝ)/p)‖) / (2:ℝ)^(b-1) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, discrepancy_fourier, sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  have hle : (2:ℝ)^(b-1) ≤ p := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hle)
  simpa using mul_le_mul_of_nonneg_right (hg p hp) (norm_nonneg (trig f ((j:ℝ)/p)))

end
end SharedSummaries

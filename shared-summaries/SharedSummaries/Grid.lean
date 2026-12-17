module

public import SharedSummaries.Fourier
public import Mathlib.Data.Fin.Tuple.Basic

/-! Eliminate one binary digit at a time, pairing frequencies a half turn apart. -/
@[expose] public section
namespace SharedSummaries.Transfer
open Finset
noncomputable section

def tail {n : ℕ} (a : Word (n+1)) : Word n := fun i => a i.succ

theorem zeros_succ {n : ℕ} (a : Word (n+1)) :
    zeros a = (if a 0 = 0 then 1 else 0) + zeros (tail a) := by
  unfold zeros
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  rfl

theorem trig_add_one {n : ℕ} (f : Word n → ℝ) (x : ℝ) : trig f (x+1) = trig f x := by
  simp only [trig, mul_add, mul_one, phase_add, phase_nat]

theorem trig_succ {n : ℕ} (a : Word (n+1)) (x : ℝ) :
    trig (chi a) x = (1 + (sign (a 0) : ℂ) * phase x)/2 * trig (chi (tail a)) (2*x) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bit)
  have dec (b : Bit) (v : Word n) :
      (chi a (e (b,v)) : ℂ) * phase (value (e (b,v)) * x) =
      ((sign (a 0 * b) : ℂ) * phase (b.val * x)) *
        ((chi (tail a) v : ℂ) * phase (value v * (2*x))) := by
    have ht : (fun i : Fin n => e (b,v) i.succ) = v := by
      funext i; simp [e, Fin.consEquiv]
    have hh : e (b,v) 0 = b := by simp [e, Fin.consEquiv]
    rw [value_succ, ht, hh]
    have hs : chi a (e (b,v)) = sign (a 0*b) * chi (tail a) v := by
      unfold chi
      rw [Fin.sum_univ_succ, sign_add, hh]
      simp [tail, e, Fin.consEquiv]
    rw [hs]
    push_cast
    rw [add_mul, phase_add, mul_assoc (2:ℝ), mul_left_comm (2:ℝ)]
    ring
  have hu : (univ : Finset Bit) = {0,1} := by ext b; simp [bit_cases b]
  unfold trig
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [dec, ← mul_sum]
  rw [hu, sum_insert (by simp : (0:Bit) ∉ ({1} : Finset Bit)), sum_singleton, pow_succ]
  simp only [mul_zero, show sign 0 = 1 by simp [sign], ZMod.val_zero, ZMod.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, phase_zero, mul_one, Complex.ofReal_one]
  ring

def amp (b : Bit) (x : ℝ) : ℝ := ‖1 + (sign b : ℂ) * phase x‖ / 2

def step (b : Bit) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  amp b (x/2) * h (x/2) + amp b (x/2 + 1/2) * h (x/2 + 1/2)

def grid {n : ℕ} (a : Word n) (h : ℝ → ℝ) : ℝ :=
  ∑ k ∈ range (2^n), ‖trig (chi a) ((k:ℝ)/2^n)‖ * h ((k:ℝ)/2^n)

theorem grid_succ {n : ℕ} (a : Word (n+1)) (h : ℝ → ℝ) :
    grid a h = grid (tail a) (step (a 0) h) := by
  have pair (x : ℝ) : ‖trig (chi a) (x/2)‖ * h (x/2) +
      ‖trig (chi a) (x/2+1/2)‖ * h (x/2+1/2) =
      ‖trig (chi (tail a)) x‖ * step (a 0) h x := by
    rw [trig_succ, trig_succ, show 2*(x/2) = x by ring,
      show 2*(x/2+1/2) = x+1 by ring, trig_add_one]
    simp only [step, amp, norm_mul, norm_div, Complex.norm_ofNat]
    ring
  unfold grid
  rw [pow_succ (2:ℕ) n, mul_two, sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) n,
    show (2^n + (k:ℝ))/(2^n * 2) = (k:ℝ)/2^n/2+1/2 by field_simp; ring,
    show (k:ℝ)/(2^n * 2) = (k:ℝ)/2^n/2 by ring, pair]

theorem grid_le {n : ℕ} (a : Word n) {h g : ℝ → ℝ} {c : ℝ} (hle : ∀ x, h x ≤ c * g x) :
    grid a h ≤ c * grid a g := by
  unfold grid
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hle _) (norm_nonneg _)

end
end SharedSummaries.Transfer

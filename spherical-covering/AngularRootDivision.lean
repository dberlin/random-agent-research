module

public import ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Division
open Exterior.C16.Cone (diffAt diffAt_mul)
open Finset

/-- Synthetic division of `T^a * x^i` at the moving root `b*T`. -/
def first (a i : ℕ) (b T x : ℝ) : ℝ :=
  ∑ j ∈ range i, T^(a+j) * b^j * x^(i-1-j)

/-- The repeated-root quotient; the weight counts the possible first cuts. -/
def second (a i : ℕ) (b T x : ℝ) : ℝ :=
  ∑ j ∈ range (i-1), ((j:ℝ)+1) * T^(a+j) * b^j * x^(i-2-j)

private lemma step (f : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    ∑ j ∈ range (k+1), f j * x^(k-j) =
      x * (∑ j ∈ range k, f j * x^(k-1-j)) + f k := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show k-j = k-1-j+1 by omega, pow_succ', mul_left_comm]

private lemma first_succ (a i : ℕ) (b T x : ℝ) :
    first a (i+1) b T x = x * first a i b T x + T^a * (b*T)^i := by
  unfold first
  rw [Nat.add_sub_cancel, step (fun j => T^(a+j) * b^j), pow_add, mul_pow]
  ring

private lemma second_succ (a i : ℕ) (b T x : ℝ) :
    second a (i+1) b T x = x * second a i b T x + T^a * (i * (b*T)^(i-1)) := by
  cases i with
  | zero => simp [second]
  | succ k =>
    simp only [second, Nat.add_sub_cancel, show k+1+1-2 = k by omega,
      show k+1-2 = k-1 by omega]
    rw [step (fun j => ((j:ℝ)+1) * T^(a+j) * b^j) x k, pow_add, mul_pow, Nat.cast_succ]
    ring

variable {b T x r : ℝ} {ι κ : Type*}

theorem deriv_mono (a i : ℕ) (b T : ℝ) :
    deriv (fun y => T^a * y^i) (b*T) = T^a * (i * (b*T)^(i-1)) :=
  ((hasDerivAt_pow i (b*T)).const_mul (T^a)).deriv

/-- Carry the value and the derivative together so summation never needs
any differentiability assumption on a divided difference. -/
private structure Expansion (r x : ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop where
  value : f x - f r = (x-r)*u
  slope : HasDerivAt f (u - (x-r)*v) r

private lemma mono (a i : ℕ) (b T x : ℝ) :
    Expansion (b*T) x (fun y => T^a * y^i) (first a i b T x) (second a i b T x) := by
  induction i with
  | zero =>
    refine ⟨by simp [first], ((hasDerivAt_pow 0 (b*T)).const_mul (T^a)).congr_deriv ?_⟩
    simp [first, second]
  | succ i ih =>
    constructor
    · rw [first_succ, pow_succ x, pow_succ (b*T)]
      have h : T^a * x^i - T^a * (b*T)^i = (x-b*T)*first a i b T x := ih.value
      linear_combination x * h
    · refine ((hasDerivAt_pow (i+1) (b*T)).const_mul (T^a)).congr_deriv ?_
      have h := (deriv_mono a i b T).symm.trans ih.slope.deriv
      rw [first_succ, second_succ, Nat.cast_succ, Nat.add_sub_cancel]
      have hp : (i:ℝ) * (b*T)^i = b*T * (i * (b*T)^(i-1)) := by
        cases i with
        | zero => simp
        | succ k => rw [Nat.succ_sub_one, pow_succ]; ring
      linear_combination x * h + T^a * hp

variable {f : ℝ → ℝ} {u v : ℝ}

private lemma Expansion.eval (h : Expansion r x f u v) (hx : x ≠ r) :
    diffAt r f x = u ∧ diffAt r (diffAt r f) x = v := by
  have h₁ := mul_left_cancel₀ (sub_ne_zero.mpr hx) ((diffAt_mul r x f).trans h.value)
  refine ⟨h₁, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
  rw [diffAt_mul, h₁, show diffAt r f r = u - (x-r)*v by simp [diffAt, h.slope.deriv],
    sub_sub_cancel]

private lemma Expansion.scale (h : Expansion r x f u v) (c : ℝ) :
    Expansion r x (fun y => c * f y) (c*u) (c*v) := by
  refine ⟨?_, (h.slope.const_mul c).congr_deriv (by ring)⟩
  rw [← mul_sub, h.value, mul_left_comm]

private lemma expansion_sum (s : Finset ι) {F : ι → ℝ → ℝ} {U V : ι → ℝ}
    (h : ∀ k, Expansion r x (F k) (U k) (V k)) :
    Expansion r x (fun y => ∑ k ∈ s, F k y) (∑ k ∈ s, U k) (∑ k ∈ s, V k) := by
  constructor
  · rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun k _ => (h k).value
  · rw [mul_sum, ← sum_sub_distrib]
    exact HasDerivAt.fun_sum fun k _ => (h k).slope

theorem first_mono (a i : ℕ) (hx : x ≠ b*T) :
    diffAt (b*T) (fun y => T^a * y^i) x = first a i b T x :=
  ((mono a i b T x).eval hx).1

theorem second_mono (a i : ℕ) (hx : x ≠ b*T) :
    diffAt (b*T) (diffAt (b*T) (fun y => T^a * y^i)) x = second a i b T x :=
  ((mono a i b T x).eval hx).2

private lemma weighted (s : Finset ι) (c : ι → ℝ) (a i : ι → ℕ) (b T x : ℝ) :
    Expansion (b*T) x (fun y => ∑ k ∈ s, c k * T^(a k) * y^(i k))
      (∑ k ∈ s, c k * first (a k) (i k) b T x)
      (∑ k ∈ s, c k * second (a k) (i k) b T x) := by
  simp only [mul_assoc]
  exact expansion_sum s fun k => (mono (a k) (i k) b T x).scale (c k)

theorem first_sum (s : Finset ι) (c : ι → ℝ) (a i : ι → ℕ) (hx : x ≠ b*T) :
    diffAt (b*T) (fun y => ∑ k ∈ s, c k * T^(a k) * y^(i k)) x =
      ∑ k ∈ s, c k * first (a k) (i k) b T x :=
  ((weighted s c a i b T x).eval hx).1

theorem second_sum (s : Finset ι) (c : ι → ℝ) (a i : ι → ℕ) (hx : x ≠ b*T) :
    diffAt (b*T) (diffAt (b*T) (fun y => ∑ k ∈ s, c k * T^(a k) * y^(i k))) x =
      ∑ k ∈ s, c k * second (a k) (i k) b T x :=
  ((weighted s c a i b T x).eval hx).2

theorem first_rect (s : Finset ι) (t : ι → Finset κ) (c : ι → κ → ℝ) (a i : ι → κ → ℕ)
    (hx : x ≠ b*T) :
    diffAt (b*T) (fun y => ∑ k ∈ s, ∑ l ∈ t k, c k l * T^(a k l) * y^(i k l)) x =
      ∑ k ∈ s, ∑ l ∈ t k, c k l * first (a k l) (i k l) b T x :=
  ((expansion_sum s fun k => weighted (t k) (c k) (a k) (i k) b T x).eval hx).1

theorem second_rect (s : Finset ι) (t : ι → Finset κ) (c : ι → κ → ℝ) (a i : ι → κ → ℕ)
    (hx : x ≠ b*T) :
    diffAt (b*T) (diffAt (b*T) (fun y => ∑ k ∈ s, ∑ l ∈ t k, c k l * T^(a k l) * y^(i k l))) x =
      ∑ k ∈ s, ∑ l ∈ t k, c k l * second (a k l) (i k l) b T x :=
  ((expansion_sum s fun k => weighted (t k) (c k) (a k) (i k) b T x).eval hx).2

end SphericalCovering.AngularLoss.AngularRoot.Cell.Division
end

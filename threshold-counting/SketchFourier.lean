module

public import Mathlib

@[expose] public section

/-!
# Fourier analysis on the Boolean cube for Theorem 4

Words are functions `I → Bool`; addition in `𝔽₂^I` is coordinatewise `xor` (`sh`).
A parity query with label `u` returns `dotZ u x : ZMod 2`. Everything here is elementary
and self-contained: characters, inversion, Parseval, and the identity expressing the
Fourier mass above a partial label as a correlation of two copies sharing the unread
coordinates.
-/

namespace ThresholdCounting.Sketch
open Finset

variable {I : Type}

/-- Coordinatewise addition in `𝔽₂^I`. -/
def sh (x y : I → Bool) : I → Bool := fun i => xor (x i) (y i)

/-- The zero word. -/
def zero : I → Bool := fun _ => false

lemma sh_comm (x y : I → Bool) : sh x y = sh y x := by
  funext i; simp [sh, Bool.xor_comm]

lemma sh_assoc (x y z : I → Bool) : sh (sh x y) z = sh x (sh y z) := by
  funext i; simp [sh]

@[simp] lemma sh_self (x : I → Bool) : sh x x = zero := by
  funext i; simp [sh, zero]

@[simp] lemma sh_zero (x : I → Bool) : sh x zero = x := by
  funext i; simp [sh, zero]

@[simp] lemma zero_sh (x : I → Bool) : sh zero x = x := by
  funext i; simp [sh, zero]

@[simp] lemma sh_sh_cancel_left (x y : I → Bool) : sh x (sh x y) = y := by
  funext i; simp [sh]

@[simp] lemma sh_sh_cancel_right (x y : I → Bool) : sh (sh x y) y = x := by
  funext i; simp [sh]

lemma sh_eq_zero_iff (x y : I → Bool) : sh x y = zero ↔ x = y := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simpa [sh, zero] using this
  · rintro rfl; simp

/-- Translation by a fixed word, as a permutation of the cube. -/
def shEquiv (v : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun x := sh x v
  invFun x := sh x v
  left_inv x := by simp
  right_inv x := by simp

/-- Translation on the left. -/
def shEquiv' (v : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun x := sh v x
  invFun x := sh v x
  left_inv x := by simp
  right_inv x := by simp

/-- Keep the coordinates selected by `s`, zero the others. -/
def mask (s : I → Bool) (u : I → Bool) : I → Bool := fun i => s i && u i

/-- Read `β` on the coordinates selected by `s` and `α` elsewhere. -/
def mix (s : I → Bool) (α β : I → Bool) : I → Bool := fun i => if s i then β i else α i

/-- The sign `(-1)^a` of an element of `𝔽₂`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sgn, h1]

lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

lemma sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  unfold sgn; split <;> norm_num

lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  unfold sgn; split <;> norm_num

variable [Fintype I]

/-- The answer of the parity query with label `u` on the word `x`. -/
def dotZ (u x : I → Bool) : ZMod 2 := ∑ i, if u i && x i then 1 else 0

private lemma bit_xor : ∀ a b c : Bool, (if a && xor b c then (1 : ZMod 2) else 0) =
    (if a && b then 1 else 0) + (if a && c then 1 else 0) := by decide

private lemma bit_xor' : ∀ a b c : Bool, (if xor a b && c then (1 : ZMod 2) else 0) =
    (if a && c then 1 else 0) + (if b && c then 1 else 0) := by decide

lemma dotZ_sh_right (u x y : I → Bool) : dotZ u (sh x y) = dotZ u x + dotZ u y := by
  unfold dotZ
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => bit_xor _ _ _

lemma dotZ_sh_left (u v x : I → Bool) : dotZ (sh u v) x = dotZ u x + dotZ v x := by
  unfold dotZ
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => bit_xor' _ _ _

lemma dotZ_comm (u x : I → Bool) : dotZ u x = dotZ x u := by
  unfold dotZ
  exact sum_congr rfl fun i _ => by rw [Bool.and_comm]

@[simp] lemma dotZ_zero_left (x : I → Bool) : dotZ zero x = 0 := by simp [dotZ, zero]

@[simp] lemma dotZ_zero_right (u : I → Bool) : dotZ u zero = 0 := by simp [dotZ, zero]

/-- The character with label `u`. -/
def chi (u x : I → Bool) : ℝ := ∏ i, if u i && x i then -1 else 1

lemma chi_eq_sgn (u x : I → Bool) : chi u x = sgn (dotZ u x) := by
  unfold chi dotZ
  suffices ∀ s : Finset I, (∏ i ∈ s, if u i && x i then (-1 : ℝ) else 1) =
      sgn (∑ i ∈ s, if u i && x i then 1 else 0) from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sgn_add, ih]
    congr 1
    split <;> simp [sgn]

lemma chi_sh_right (u x y : I → Bool) : chi u (sh x y) = chi u x * chi u y := by
  simp only [chi_eq_sgn, dotZ_sh_right, sgn_add]

lemma chi_sh_left (u v x : I → Bool) : chi (sh u v) x = chi u x * chi v x := by
  simp only [chi_eq_sgn, dotZ_sh_left, sgn_add]

lemma chi_comm (u x : I → Bool) : chi u x = chi x u := by
  simp only [chi_eq_sgn, dotZ_comm]

lemma chi_sq (u x : I → Bool) : chi u x * chi u x = 1 := by
  rw [chi_eq_sgn]; exact sgn_sq _

lemma abs_chi (u x : I → Bool) : |chi u x| = 1 := by
  rw [chi_eq_sgn]; exact abs_sgn _

lemma chi_mix (s w α β : I → Bool) :
    chi w (mix s α β) = chi (mask (fun i => !s i) w) α * chi (mask s w) β := by
  unfold chi
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases h : s i <;> simp [mix, mask, h]

/-- The size of the cube. -/
def cubeSize (I : Type) [Fintype I] : ℝ := 2 ^ Fintype.card I

lemma cubeSize_pos : 0 < cubeSize I := by unfold cubeSize; positivity

lemma card_cube [DecidableEq I] : (Fintype.card (I → Bool) : ℝ) = cubeSize I := by
  simp [cubeSize]

section
variable [DecidableEq I]

lemma sum_chi (u : I → Bool) : ∑ x, chi u x = if u = zero then cubeSize I else 0 := by
  unfold chi
  have h := (Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i b => if u i && b then (-1 : ℝ) else 1)).symm
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have e (i : I) : (∑ b : Bool, if u i && b then (-1 : ℝ) else 1) = if u i then 0 else 2 := by
    cases u i <;> simp
  simp_rw [e]
  split_ifs with hu
  · subst hu
    simp [zero, cubeSize]
  · have : ∃ i, u i = true := by
      by_contra hne
      rw [not_exists] at hne
      exact hu (funext fun i => by simpa [zero] using hne i)
    obtain ⟨i, hi⟩ := this
    exact prod_eq_zero (mem_univ i) (by simp [hi])

lemma sum_chi_mul (u v : I → Bool) :
    ∑ x, chi u x * chi v x = if u = v then cubeSize I else 0 := by
  simp_rw [← chi_sh_left, sum_chi, sh_eq_zero_iff]

lemma sum_chi_mul' (x y : I → Bool) :
    ∑ u, chi u x * chi u y = if x = y then cubeSize I else 0 := by
  simp_rw [chi_comm _ x, chi_comm _ y]
  exact sum_chi_mul x y

/-- Fourier coefficient with respect to the uniform measure. -/
noncomputable def coef (f : (I → Bool) → ℝ) (u : I → Bool) : ℝ :=
  (∑ x, f x * chi u x) / cubeSize I

lemma sum_mul_chi (f : (I → Bool) → ℝ) (u : I → Bool) :
    ∑ x, f x * chi u x = cubeSize I * coef f u := by
  unfold coef
  rw [mul_div_cancel₀ _ cubeSize_pos.ne']

theorem inversion (f : (I → Bool) → ℝ) (x : I → Bool) : f x = ∑ u, coef f u * chi u x := by
  unfold coef
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, sum_chi_mul']
  rw [eq_div_iff cubeSize_pos.ne']
  simp

/-- Parseval, in bilinear form. -/
theorem parseval (f g : (I → Bool) → ℝ) :
    ∑ u, coef f u * coef g u = (∑ x, f x * g x) / cubeSize I := by
  have h : ∑ x, f x * g x = ∑ u, coef f u * (cubeSize I * coef g u) := by
    simp_rw [← sum_mul_chi g, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [inversion f x, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  rw [h, eq_div_iff cubeSize_pos.ne', sum_mul]
  exact sum_congr rfl fun u _ => by ring

theorem parseval_sq (f : (I → Bool) → ℝ) :
    ∑ u, coef f u ^ 2 = (∑ x, f x ^ 2) / cubeSize I := by
  simp_rw [sq]; exact parseval f f

/-- A translate has the same coefficients up to the character value at the shift. -/
lemma coef_shift (f : (I → Bool) → ℝ) (v u : I → Bool) :
    coef (fun x => f (sh x v)) u = chi u v * coef f u := by
  unfold coef
  rw [← mul_div_assoc]
  congr 1
  rw [← Equiv.sum_comp (shEquiv v) (fun x => f x * chi u x), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change f (sh x v) * chi u x = chi u v * (f (sh x v) * chi u (sh x v))
  rw [chi_sh_right]
  have := chi_sq u v
  linear_combination (f (sh x v) * chi u x) * this.symm

lemma coef_sub (f g : (I → Bool) → ℝ) (u : I → Bool) :
    coef (fun x => f x - g x) u = coef f u - coef g u := by
  unfold coef
  rw [← sub_div]
  congr 1
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma abs_coef_le (f : (I → Bool) → ℝ) (u : I → Bool) :
    |coef f u| ≤ (∑ x, |f x|) / cubeSize I := by
  unfold coef
  rw [abs_div, abs_of_pos cubeSize_pos]
  refine div_le_div_of_nonneg_right ?_ cubeSize_pos.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_chi, mul_one]

/-- Total squared Fourier weight of the labels agreeing with `u` on the selected coordinates. -/
noncomputable def mass (f : (I → Bool) → ℝ) (s u : I → Bool) : ℝ :=
  ∑ w, if mask s w = mask s u then coef f w ^ 2 else 0

lemma mass_nonneg (f : (I → Bool) → ℝ) (s u : I → Bool) : 0 ≤ mass f s u :=
  sum_nonneg fun w _ => by split <;> positivity

lemma coef_sq_le_mass (f : (I → Bool) → ℝ) (s w : I → Bool) : coef f w ^ 2 ≤ mass f s w := by
  unfold mass
  have h := single_le_sum (f := fun w' => if mask s w' = mask s w then coef f w' ^ 2 else 0)
    (fun w' _ => by split <;> positivity) (mem_univ w)
  simpa using h

lemma mass_mask (f : (I → Bool) → ℝ) (s u : I → Bool) : mass f s (mask s u) = mass f s u := by
  unfold mass
  have : mask s (mask s u) = mask s u := by funext i; simp [mask]
  rw [this]

lemma mass_all (f : (I → Bool) → ℝ) (u : I → Bool) :
    mass f (fun _ => true) u = coef f u ^ 2 := by
  unfold mass
  have h (w : I → Bool) : mask (fun _ => true) w = w := by funext i; simp [mask]
  simp_rw [h]
  simp

lemma mass_none (f : (I → Bool) → ℝ) (u : I → Bool) :
    mass f (fun _ => false) u = (∑ x, f x ^ 2) / cubeSize I := by
  unfold mass
  have h (w : I → Bool) : mask (fun _ => false) w = zero := by funext i; simp [mask, zero]
  simp_rw [h]
  simpa using parseval_sq f

/-- **Finding large coefficients**: the mass above a partial label is the correlation of two
copies of `f` which share the unselected coordinates, twisted by the partial character. -/
theorem mass_eq_correlation (f : (I → Bool) → ℝ) (s u : I → Bool) :
    mass f s u = (∑ α, ∑ β, f α * f (mix s α β) * (chi (mask s u) α * chi (mask s u) β)) /
      (cubeSize I * cubeSize I) := by
  have key : ∑ α, ∑ β, f α * f (mix s α β) * (chi (mask s u) α * chi (mask s u) β) =
      ∑ w, coef f w * ((∑ α, f α * chi (sh (mask (fun i => !s i) w) (mask s u)) α) *
        ∑ β, chi (mask s w) β * chi (mask s u) β) := by
    symm
    simp_rw [sum_mul_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [inversion f (mix s α β), mul_sum, sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [chi_mix, chi_sh_left]
    ring
  rw [key]
  simp_rw [sum_chi_mul, sum_mul_chi]
  rw [eq_div_iff (mul_pos cubeSize_pos cubeSize_pos).ne']
  unfold mass
  rw [sum_mul]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with h
  · have e : sh (mask (fun i => !s i) w) (mask s u) = w := by
      rw [← h]
      funext i
      cases hs : s i <;> simp [sh, mask, hs]
    rw [e]; ring
  · ring

end

end ThresholdCounting.Sketch

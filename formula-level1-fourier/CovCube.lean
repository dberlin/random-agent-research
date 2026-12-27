module

public import LevelOne

/-! Uniform cube identities for exposing one coordinate at a time. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ}

abbrev val (f : Cube n → Bool) (x : Cube n) : ℝ := sign (f x)

def covariance (F G : Cube n → ℝ) : ℝ :=
  (𝔼 x, F x * G x) - (𝔼 x, F x) * 𝔼 x, G x

def first (F : Cube n → ℝ) (i : Fin n) : ℝ := 𝔼 x, F x * sign (x i)

def mix (S : Finset (Fin n)) (x y : Cube n) : Cube n := fun i => if i ∈ S then y i else x i

def pin {α : Type*} (S : Finset (Fin n)) (x : Cube n) (F : Cube n → α) (y : Cube n) : α :=
  F (mix S x y)

def flip (i : Fin n) (x : Cube n) : Cube n := update x i (!x i)

theorem flip_inv (i : Fin n) : Involutive (flip i) := by
  intro x
  simp [flip]

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

theorem sign_flip (i : Fin n) (x : Cube n) : sign (flip i x i) = -sign (x i) := by
  simp only [flip, update_self]; cases x i <;> simp [sign]

theorem flip_mean (F : Cube n → ℝ) (i : Fin n) : (𝔼 x, F (flip i x)) = 𝔼 x, F x :=
  Fintype.expect_bijective _ (flip_inv i).bijective _ _ fun _ => rfl

theorem odd_mean (F : Cube n → ℝ) (i : Fin n) (h : ∀ x, F (flip i x) = -F x) :
    (𝔼 x, F x) = 0 := by
  have e := flip_mean F i
  simp_rw [h, expect_neg_distrib] at e
  linarith

theorem split_mean (F : Cube n → ℝ) (i : Fin n) :
    (𝔼 x, F x) = 𝔼 x, (F (update x i true) + F (update x i false)) / 2 := by
  have h (x : Cube n) : F (update x i true) + F (update x i false) = F x + F (flip i x) := by
    have e := update_eq_self i x
    unfold flip
    cases hb : x i <;> rw [hb] at e <;> simp [e, add_comm]
  simp_rw [h, ← expect_div, expect_add_distrib, flip_mean]
  ring

def diff (F : Cube n → ℝ) (i : Fin n) (x : Cube n) : ℝ :=
  (F (update x i true) - F (update x i false)) / 2

theorem first_diff (F : Cube n → ℝ) (i : Fin n) : first F i = 𝔼 x, diff F i x := by
  unfold first
  rw [split_mean _ i]
  simp [diff, sign, sub_eq_add_neg]

theorem mean_pin (S : Finset (Fin n)) (F : Cube n → ℝ) :
    (𝔼 x, 𝔼 y, pin S x F y) = 𝔼 x, F x := by
  let e : Cube n × Cube n → Cube n × Cube n := fun p => (mix S p.1 p.2, mix S p.2 p.1)
  have he : Involutive e := by
    rintro ⟨x,y⟩; apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [e, mix, hi]
  have h := Fintype.expect_bijective _ he.bijective (fun p => pin S p.1 F p.2)
    (fun p => F p.1) (fun _ => rfl)
  simp only [← univ_product_univ, expect_product] at h
  simpa only [Fintype.expect_const] using h

theorem first_pin_mean (S : Finset (Fin n)) (F : Cube n → ℝ) {i : Fin n} (hi : i ∈ S) :
    (𝔼 x, first (pin S x F) i) = first F i := by
  simpa only [pin, mix, hi, ite_true, first] using mean_pin S (fun x => F x * sign (x i))

theorem first_pin_abs (S : Finset (Fin n)) (F : Cube n → ℝ) {i : Fin n} (hi : i ∈ S) :
    (𝔼 x, |first (pin S x F) i|) ≤ 𝔼 x, |diff F i x| := by
  have eq (x y : Cube n) (b : Bool) : mix S x (update y i b) = update (mix S x y) i b := by
    funext j
    by_cases hj : j = i <;> simp [mix, hj, hi]
  rw [← mean_pin S (fun x => |diff F i x|)]
  apply expect_le_expect
  intro x _
  rw [first_diff]
  exact (abs_expect_le _ _).trans_eq (expect_congr rfl fun y _ => by simp only [diff, pin, eq])

def avg (S : Finset (Fin n)) (F : Cube n → ℝ) (x : Cube n) : ℝ :=
  𝔼 y, pin S x F y

private theorem avg_erase (S : Finset (Fin n)) (F : Cube n → ℝ) (x : Cube n)
    {i : Fin n} (hi : i ∈ S) :
    avg (S.erase i) F x = avg S F x + sign (x i) * first (pin S x F) i := by
  have he (y : Cube n) : mix (S.erase i) x y = mix S x (update y i (x i)) := by
    funext j
    by_cases hj : j = i <;> simp [mix, hi, hj]
  have h (y : Cube n) : pin (S.erase i) x F y =
      (pin S x F (update y i true) + pin S x F (update y i false)) / 2 +
      sign (x i) * diff (pin S x F) i y := by
    simp only [diff, pin, he]
    cases x i <;> norm_num [sign] <;> ring
  unfold avg
  rw [split_mean (pin S x F) i, first_diff, mul_expect, ← expect_add_distrib]
  exact expect_congr rfl fun y _ => h y

def residual (S : Finset (Fin n)) (F G : Cube n → ℝ) : ℝ :=
  (𝔼 x, F x * G x) - 𝔼 x, avg S F x * avg S G x

theorem residual_empty (F G : Cube n → ℝ) : residual ∅ F G = 0 := by
  have e (x y : Cube n) : mix ∅ x y = x := by funext i; simp [mix]
  simp only [residual, avg, pin, e, Fintype.expect_const, sub_self]

theorem residual_univ (F G : Cube n → ℝ) : residual univ F G = covariance F G := by
  have e (x y : Cube n) : mix univ x y = y := by funext i; simp [mix]
  simp only [residual, covariance, avg, pin, e, Fintype.expect_const]

/-- The covariance remaining before exposure splits into the covariance after
exposure and the product of the two martingale increments. -/
theorem residual_step (S : Finset (Fin n)) (F G : Cube n → ℝ) {i : Fin n} (hi : i ∈ S) :
    residual S F G = residual (S.erase i) F G +
      𝔼 x, first (pin S x F) i * first (pin S x G) i := by
  let cross := fun x => sign (x i) * (avg S F x * first (pin S x G) i +
    avg S G x * first (pin S x F) i)
  have z : (𝔼 x, cross x) = 0 := by
    apply odd_mean _ i
    intro x
    have he {α : Type} (H : Cube n → α) : pin S (flip i x) H = pin S x H := by
      funext y
      unfold pin
      congr 1
      funext j
      by_cases hj : j = i <;> simp [mix, hj, hi, flip]
    simp only [cross, sign_flip, avg, he, neg_mul]
  have e (x : Cube n) : avg (S.erase i) F x * avg (S.erase i) G x =
      avg S F x * avg S G x + first (pin S x F) i * first (pin S x G) i + cross x := by
    rw [avg_erase _ _ _ hi, avg_erase _ _ _ hi]
    unfold cross
    linear_combination first (pin S x F) i * first (pin S x G) i * sign_sq (x i)
  simp only [residual, e, expect_add_distrib, z]
  ring

end
end LevelOne.Cov

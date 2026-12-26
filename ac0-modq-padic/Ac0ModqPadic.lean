module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# PEER38: p-adic and Characteristic-Free Algebra for AC⁰[MOD_q]

This file formalizes the core algebraic foundations for the p-adic / cyclotomic
and characteristic-free Künneth framework for `AC⁰[MOD_q]`:

1. Two-basis Smith Normal Form for `j(x,y) = ζ^(xy)` over any `CommRing R`
   with unit `ζ` and uniformizer `π = 1 - ζ`.
2. Odd-prime single-basis algebra for `j_sign(x,y) = (-1)^(xy) = 1 - 2xy`.
3. Characteristic-free Künneth conjugation algebra in any `Ring A`.
4. Arbitrary `g(x)` + `ℤ/qℤ`-affine `g'(y)` cancellation (`Theorem 4`).
5. Padding error budget, `MOD_p` offset zeroing with `p - 1` surviving variables,
   and prime-power cyclotomic totient valuation.
-/

namespace Ac0ModqPadic

/-! ### 1. Two-Basis Smith Normal Form for `j(x,y) = ζ^(xy)` -/

/-- Boolean indicator `0, 1` in any commutative ring. -/
def bVal {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then 1 else 0

/-- The `2 × 2` phase kernel `j(x, y) = ζ^(x ∧ y)`. -/
def j {R : Type*} [CommRing R] (ζ : R) (x y : Bool) : R :=
  if x && y then ζ else 1

/-- Standard `π`-scaled monomial basis `{1, πx, πy, π²xy}` on `Bool × Bool`. -/
def monoBasis {R : Type*} [CommRing R] (π : R) (x y : Bool) : Fin 4 → R
  | 0 => 1
  | 1 => π * bVal x
  | 2 => π * bVal y
  | 3 => π ^ 2 * (bVal x * bVal y)

/-- Source basis element `u₁ = 1`. -/
def u₁ {R : Type*} [CommRing R] (_x _y : Bool) : R := 1

/-- Source basis element `u₂ = π + ζ⁻¹ π² xy`, with `π = 1 - ζ`. -/
def u₂ {R : Type*} [CommRing R] (ζ ζ_inv : R) (x y : Bool) : R :=
  (1 - ζ) + ζ_inv * (1 - ζ) ^ 2 * (bVal x * bVal y)

/-- Source basis element `u₃ = π (1 - x)`, with `π = 1 - ζ`. -/
def u₃ {R : Type*} [CommRing R] (ζ : R) (x _y : Bool) : R :=
  (1 - ζ) * (1 - bVal x)

/-- Source basis element `u₄ = π (1 - y)`, with `π = 1 - ζ`. -/
def u₄ {R : Type*} [CommRing R] (ζ : R) (_x y : Bool) : R :=
  (1 - ζ) * (1 - bVal y)

/-- Target basis element `v₁ = π - π² xy`, with `π = 1 - ζ`. -/
def v₁ {R : Type*} [CommRing R] (ζ : R) (x y : Bool) : R :=
  (1 - ζ) - (1 - ζ) ^ 2 * (bVal x * bVal y)

/-- Target basis element `v₂ = 1`. -/
def v₂ {R : Type*} [CommRing R] (_x _y : Bool) : R := 1

/-- Target basis element `v₃ = π (1 - x)`, with `π = 1 - ζ`. -/
def v₃ {R : Type*} [CommRing R] (ζ : R) (x _y : Bool) : R :=
  (1 - ζ) * (1 - bVal x)

/-- Target basis element `v₄ = π (1 - y)`, with `π = 1 - ζ`. -/
def v₄ {R : Type*} [CommRing R] (ζ : R) (_x y : Bool) : R :=
  (1 - ζ) * (1 - bVal y)

/-- SNF identity 1: `π · (j · u₁) = v₁`. -/
theorem snf_ju1 {R : Type*} [CommRing R] (ζ : R) (x y : Bool) :
    (1 - ζ) * (j ζ x y * u₁ x y) = v₁ ζ x y := by
  cases x <;> cases y <;> simp [j, u₁, v₁, bVal]; ring

/-- SNF identity 2: `j · u₂ = π · v₂` whenever `ζ · ζ_inv = 1`. -/
theorem snf_ju2 {R : Type*} [CommRing R] (ζ ζ_inv : R) (hζ : ζ * ζ_inv = 1) (x y : Bool) :
    j ζ x y * u₂ ζ ζ_inv x y = (1 - ζ) * v₂ x y := by
  cases x <;> cases y <;> simp [j, u₂, v₂, bVal]
  calc
    ζ * (1 - ζ + ζ_inv * (1 - ζ) ^ 2)
        = ζ * (1 - ζ) + (ζ * ζ_inv) * (1 - ζ) ^ 2 := by ring
    _ = ζ * (1 - ζ) + 1 * (1 - ζ) ^ 2 := by rw [hζ]
    _ = 1 - ζ := by ring

/-- SNF identity 3: `j · u₃ = v₃`. -/
theorem snf_ju3 {R : Type*} [CommRing R] (ζ : R) (x y : Bool) :
    j ζ x y * u₃ ζ x y = v₃ ζ x y := by
  cases x <;> cases y <;> simp [j, u₃, v₃, bVal]

/-- SNF identity 4: `j · u₄ = v₄`. -/
theorem snf_ju4 {R : Type*} [CommRing R] (ζ : R) (x y : Bool) :
    j ζ x y * u₄ ζ x y = v₄ ζ x y := by
  cases x <;> cases y <;> simp [j, u₄, v₄, bVal]

/-- Change-of-basis matrix from `{1, πx, πy, π²xy}` to `{u₁, u₂, u₃, u₄}`. -/
def snfUMat {R : Type*} [CommRing R] (π ζ_inv : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     π, 0, 0, ζ_inv;
     π, -1, 0, 0;
     π, 0, -1, 0]

/-- Change-of-basis matrix from `{1, πx, πy, π²xy}` to `{v₁, v₂, v₃, v₄}`. -/
def snfVMat {R : Type*} [CommRing R] (π : R) : Matrix (Fin 4) (Fin 4) R :=
  !![π, 0, 0, -1;
     1, 0, 0, 0;
     π, -1, 0, 0;
     π, 0, -1, 0]

/-- Exact expansion of `{u₁, u₂, u₃, u₄}` in `{1, πx, πy, π²xy}` via `snfUMat`. -/
theorem snf_u_basis_repr {R : Type*} [CommRing R] (ζ ζ_inv : R) (x y : Bool) :
    Matrix.mulVec (snfUMat (1 - ζ) ζ_inv) (monoBasis (1 - ζ) x y) =
      ![u₁ x y, u₂ ζ ζ_inv x y, u₃ ζ x y, u₄ ζ x y] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, snfUMat, monoBasis, u₁, u₂, u₃, u₄] <;>
    ring

/-- Determinant of `snfUMat` is `ζ_inv`. -/
theorem snf_u_basis_det {R : Type*} [CommRing R] (π ζ_inv : R) :
    (snfUMat π ζ_inv).det = ζ_inv := by
  simp [snfUMat, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

/-- `snfUMat` has unit determinant whenever `ζ · ζ_inv = 1`. -/
theorem snf_u_basis_isUnit {R : Type*} [CommRing R] (π ζ ζ_inv : R) (hζ : ζ * ζ_inv = 1) :
    IsUnit (snfUMat π ζ_inv).det := by
  rw [snf_u_basis_det]
  exact ⟨⟨ζ_inv, ζ, by rw [mul_comm, hζ], hζ⟩, rfl⟩

/-- Exact expansion of `{v₁, v₂, v₃, v₄}` in `{1, πx, πy, π²xy}` via `snfVMat`. -/
theorem snf_v_basis_repr {R : Type*} [CommRing R] (ζ : R) (x y : Bool) :
    Matrix.mulVec (snfVMat (1 - ζ)) (monoBasis (1 - ζ) x y) =
      ![v₁ ζ x y, v₂ x y, v₃ ζ x y, v₄ ζ x y] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, snfVMat, monoBasis, v₁, v₂, v₃, v₄] <;>
    ring

/-- Determinant of `snfVMat` is `1` (a unit in every `CommRing`). -/
theorem snf_v_basis_det {R : Type*} [CommRing R] (π : R) :
    (snfVMat π).det = 1 := by
  simp [snfVMat, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  ring

/-! ### 2. Odd-Prime Single-Basis Algebra for `j_sign(x,y) = (-1)^(xy)` -/

/-- Sign kernel `j_sign(x, y) = (-1)^(x ∧ y)`. -/
def jSign {R : Type*} [CommRing R] (x y : Bool) : R :=
  if x && y then -1 else 1

/-- Single-basis elements `u₊, u₋, uₓ, uᵧ` for `j_sign`. -/
def uPlus {R : Type*} [CommRing R] (_x _y : Bool) : R := 1

def uMinus {R : Type*} [CommRing R] (π : R) (x y : Bool) : R :=
  π ^ 2 * jSign x y

def uX {R : Type*} [CommRing R] (π : R) (x _y : Bool) : R :=
  π * (1 - bVal x)

def uY {R : Type*} [CommRing R] (π : R) (_x y : Bool) : R :=
  π * (1 - bVal y)

/-- `j_sign(x, y) = 1 - 2xy`. -/
theorem odd_p_j_sign_eq {R : Type*} [CommRing R] (x y : Bool) :
    (jSign x y : R) = 1 - 2 * (bVal x * bVal y) := by
  cases x <;> cases y <;> simp [jSign, bVal]; ring

/-- Involution property: `j_sign(x, y)² = 1`. -/
theorem odd_p_j_sign_sq {R : Type*} [CommRing R] (x y : Bool) :
    (jSign x y : R) * jSign x y = 1 := by
  cases x <;> cases y <;> simp [jSign]

/-- Action of `j_sign` on `{u₊, u₋, uₓ, uᵧ}`. -/
theorem odd_p_j_sign_action {R : Type*} [CommRing R] (π : R) (x y : Bool) :
    π ^ 2 * (jSign x y * uPlus x y) = uMinus π x y ∧
    jSign x y * uMinus π x y = π ^ 2 * uPlus x y ∧
    jSign x y * uX π x y = uX π x y ∧
    jSign x y * uY π x y = uY π x y := by
  cases x <;> cases y <;> simp [jSign, uPlus, uMinus, uX, uY, bVal]

/-- Change-of-basis matrix from `{1, πx, πy, π²xy}` to `{u₊, u₋, uₓ, uᵧ}`. -/
def oddPMat {R : Type*} [CommRing R] (π : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     π ^ 2, 0, 0, -2;
     π, -1, 0, 0;
     π, 0, -1, 0]

/-- Determinant of `oddPMat` is `-2` (a unit whenever `2` is a unit in `R`). -/
theorem odd_p_basis_det {R : Type*} [CommRing R] (π : R) :
    (oddPMat π).det = -2 := by
  simp [oddPMat, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]

/-- `oddPMat` has unit determinant whenever `IsUnit (2 : R)`. -/
theorem odd_p_basis_isUnit {R : Type*} [CommRing R] (π : R) (h2 : IsUnit (2 : R)) :
    IsUnit (oddPMat π).det := by
  rw [odd_p_basis_det]
  exact h2.neg

/-! ### 3. Characteristic-Free Künneth Conjugation Algebra -/

/-- Invertibility of `G = 1 + dc` with `G⁻¹ = 1 - dc` when `dc² = 0`, in any `Ring A`. -/
theorem kunneth_G_inv {A : Type*} [Ring A] (dc : A) (hd : dc ^ 2 = 0) :
    (1 + dc) * (1 - dc) = 1 ∧ (1 - dc) * (1 + dc) = 1 := by
  have hmul : dc * dc = 0 := by simpa [sq] using hd
  constructor
  · simp [mul_sub, add_mul, hmul]
  · simp [mul_add, sub_mul, hmul]

/-- Characteristic-free conjugation of `f` by `1 + dc`:
    `(1 + dc) f (1 - dc) = f + (1 - 2f) dc`. -/
theorem kunneth_conj_f {A : Type*} [Ring A] (dc f : A)
    (hd : dc ^ 2 = 0) (hcomm : dc * f = (1 - f) * dc) :
    (1 + dc) * f * (1 - dc) = f + (1 - 2 * f) * dc := by
  have hmul : dc * dc = 0 := by simpa [sq] using hd
  have htriple : dc * f * dc = 0 := by
    calc
      dc * f * dc = ((1 - f) * dc) * dc := by rw [hcomm]
      _ = (1 - f) * (dc * dc) := by rw [mul_assoc]
      _ = 0 := by rw [hmul, mul_zero]
  have hexp : (1 + dc) * f * (1 - dc) = f + dc * f - f * dc - dc * f * dc := by
    simp only [add_mul, one_mul, mul_sub, mul_one]
    abel
  rw [hexp, htriple, hcomm, sub_zero]
  simp only [sub_mul, one_mul, two_mul, add_mul]
  abel

/-- Characteristic-free conjugation of an arbitrary operator `p` by `1 + dc`. -/
theorem kunneth_conj_p {A : Type*} [Ring A] (dc p : A) (hd : dc ^ 2 = 0) :
    (1 + dc) * p * (1 - dc) = p + (dc * p - p * dc) - dc * p * dc ∧
    p + (dc * p - p * dc) - dc * p * dc =
      p + (dc * p - p * dc) + dc * (dc * p - p * dc) := by
  have hmul : dc * dc = 0 := by simpa [sq] using hd
  constructor
  · simp only [add_mul, one_mul, mul_sub, mul_one]
    abel
  · have haux : dc * (dc * p - p * dc) = -(dc * p * dc) := by
      rw [mul_sub, ← mul_assoc, hmul, zero_mul, zero_sub, ← mul_assoc]
    rw [haux]
    abel

/-- Contracting homotopy implies exactness `ker d = im d` in any characteristic. -/
theorem kunneth_comm_homotopy {A : Type*} [Ring A] (d σ : A)
    (h_hom : d * σ + σ * d = 1) (hd : d ^ 2 = 0) :
    ∀ x : A, d * x = 0 ↔ ∃ y : A, x = d * y := by
  have hmul : d * d = 0 := by simpa [sq] using hd
  intro x
  constructor
  · intro hx
    refine ⟨σ * x, ?_⟩
    calc
      x = 1 * x := (one_mul x).symm
      _ = (d * σ + σ * d) * x := by rw [h_hom]
      _ = d * (σ * x) + σ * (d * x) := by rw [add_mul, mul_assoc, mul_assoc]
      _ = d * (σ * x) := by rw [hx, mul_zero, add_zero]
  · rintro ⟨y, rfl⟩
    calc
      d * (d * y) = (d * d) * y := (mul_assoc d d y).symm
      _ = 0 := by rw [hmul, zero_mul]

/-! ### 4. Arbitrary `g(x)` + `ℤ/qℤ`-Affine `g'(y)` Cancellation (`Theorem 4`) -/

/-- Weighted single-basis action for arbitrary `g(x)` with exponent parameter `m`. -/
theorem unbounded_gx_action {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) (x y : Bool) :
    let uP : Bool → Bool → R := fun _ _ => 1
    let uM : Bool → Bool → R := fun a b => ϖ ^ (m + 1) * jSign a b
    let uX' : Bool → Bool → R := fun a _ => ϖ * (1 - bVal a)
    let uY' : Bool → Bool → R := fun _ b => ϖ ^ m * (1 - bVal b)
    ϖ ^ (m + 1) * (jSign x y * uP x y) = uM x y ∧
    jSign x y * uM x y = ϖ ^ (m + 1) * uP x y ∧
    jSign x y * uX' x y = uX' x y ∧
    jSign x y * uY' x y = uY' x y := by
  cases x <;> cases y <;> simp [jSign, bVal]

/-- Weighted change-of-basis matrix for `{u₊, u₋, uₓ, uᵧ}` relative to `{1, ϖx, ϖ^m y, ϖ^(m+1) xy}`. -/
def unboundedGxMat {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     ϖ ^ (m + 1), 0, 0, -2;
     ϖ, -1, 0, 0;
     ϖ ^ m, 0, -1, 0]

/-- Determinant of `unboundedGxMat` is `-2`, independent of `m`. -/
theorem unbounded_gx_basis_det {R : Type*} [CommRing R] (ϖ : R) (m : ℕ) :
    (unboundedGxMat ϖ m).det = -2 := by
  simp [unboundedGxMat, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.succAbove]

/-- Exact cancellation of `m` in the exponent budget:
    if `m ≥ 1`, `κ_factor ≥ 1`, `δ ≥ 2 κ_factor + 2`, then `(m + 1) δ ≥ 2 (κ_factor m) + 2`. -/
theorem unbounded_gx_m_cancellation (m κ_factor δ : ℕ)
    (hm : 1 ≤ m) (hκ : 1 ≤ κ_factor) (hδ : 2 * κ_factor + 2 ≤ δ) :
    2 * (κ_factor * m) + 2 ≤ (m + 1) * δ := by
  have h1 : (m + 1) * (2 * κ_factor + 2) ≤ (m + 1) * δ :=
    Nat.mul_le_mul_left (m + 1) hδ
  nlinarith

/-! ### 5. Padding Error Budget & Composite-`m` Cyclotomic Unit Barrier -/

/-- Padding error budget: `ε < 1 / (2 q 4^(q-1))` implies `q · 4^(q-1) · ε < 1/2`. -/
theorem padding_error_budget (q : ℕ) (ε : ℝ) (hq : 2 ≤ q) (_hε0 : 0 ≤ ε)
    (hε : ε < 1 / (2 * (q : ℝ) * (4 : ℝ) ^ (q - 1))) :
    (q : ℝ) * (4 : ℝ) ^ (q - 1) * ε < 1 / 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (q - 1) := by positivity
  have hprod : (0 : ℝ) < (q : ℝ) * (4 : ℝ) ^ (q - 1) := mul_pos hqpos h4pos
  have hmul :
      (q : ℝ) * (4 : ℝ) ^ (q - 1) * ε <
        (q : ℝ) * (4 : ℝ) ^ (q - 1) * (1 / (2 * (q : ℝ) * (4 : ℝ) ^ (q - 1))) :=
    mul_lt_mul_of_pos_left hε hprod
  have hne : (q : ℝ) * (4 : ℝ) ^ (q - 1) ≠ 0 := hprod.ne'
  have hsimp :
      (q : ℝ) * (4 : ℝ) ^ (q - 1) * (1 / (2 * (q : ℝ) * (4 : ℝ) ^ (q - 1))) = 1 / 2 := by
    rw [mul_assoc (2 : ℝ), mul_one_div, mul_comm (2 : ℝ), div_mul_eq_div_div, div_self hne]
  linarith

/-- Offset zeroing with `p - 1` surviving variables:
    for any prime `p` and offset `c : ZMod p`, some `k ≤ p - 1` satisfies `c + k = 0`. -/
theorem offset_zeroing_p_vars (p : ℕ) (hp : p.Prime) (c : ZMod p) :
    ∃ k : ℕ, k ≤ p - 1 ∧ c + (k : ZMod p) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(-c).val, ?_, ?_⟩
  · have hlt : (-c).val < p := ZMod.val_lt (-c)
    omega
  · rw [ZMod.natCast_zmod_val, add_neg_cancel]

/-- Prime-power totient formula for cyclotomic ramification degree:
    `φ(p^k) = p^(k-1) (p - 1)` for prime `p` and `k ≥ 1`. -/
theorem prime_power_valuation (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) :=
  Nat.totient_prime_pow hp hk

end Ac0ModqPadic

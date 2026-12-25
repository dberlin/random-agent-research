module

public import WalkBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical
noncomputable section

/-!
# Spectral Building Blocks for the Wide Replacement Walk

Formalization of the two spectral building blocks behind Lemma 3a's wide replacement walk
(Section 3.1 "Walk" of `Paper.typ`), matching the exact `OpNormLe`, `shiftOp`, `projH`,
`avgPermOp`, and `unifOp` interfaces of `WalkBound.lean`:

1. **Auxiliary shift multiset existence (`exists_shift_multiset`):**
   On `H = Fin r → (Fin d → ZMod 2)` (binary vectors of length `r * d`), Walsh–Fourier
   diagonalization of translations shows `OpNormLe (shiftOp μ - projH) δ` whenever every
   non-trivial character `χ ≠ 0` satisfies `|∑ s, μ s * zmod2Char χ s| ≤ δ`. A Hoeffding
   bound via `Real.cosh_le_exp_half_sq` and union bound over the `2^(r * d) - 1` non-trivial
   characters yield a multiset `shifts : Fin D' → (Fin r → (Fin d → ZMod 2))` whenever
   `2 * ((2 : ℝ) ^ (r * d) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) < 1`.
2. **Outer permutation power amplification (`opNormLe_avgPermOp_pow`):**
   If `π : G → Equiv.Perm X` satisfies `OpNormLe (avgPermOp π - unifOp) ρ`, then the `t`-step
   composed permutation family `permPow π t : (Fin t → G) → Equiv.Perm X` satisfies
   `OpNormLe (avgPermOp (permPow π t) - unifOp) (ρ ^ t)`.
3. **End-to-end composition (`exists_amplified_walk_bound`):**
   Combines power amplification, shift multiset existence, and `WalkBound.walk_expectation_bound`.
-/

/-! ### Section 1: Walsh–Fourier Analysis on `Fin r → Fin d → ZMod 2` -/

/-- Single-bit character `(-1)^(c * x)` on `ZMod 2`. -/
def zmod2BitChar (c x : ZMod 2) : ℝ :=
  if c * x = 1 then (-1 : ℝ) else 1

lemma zmod2BitChar_zero_left (x : ZMod 2) : zmod2BitChar 0 x = 1 := by
  simp [zmod2BitChar]

lemma zmod2BitChar_zero_right (c : ZMod 2) : zmod2BitChar c 0 = 1 := by
  simp [zmod2BitChar]

lemma zmod2BitChar_comm (c x : ZMod 2) : zmod2BitChar c x = zmod2BitChar x c := by
  simp [zmod2BitChar, mul_comm]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp [show (0 : ZMod 2) ≠ 1 from zero_ne_one]
  · simp [show (1 : ZMod 2) ≠ 0 from one_ne_zero]
  · simp [zmod2_add_self]

lemma zmod2BitChar_add_right (c x y : ZMod 2) :
    zmod2BitChar c (x + y) = zmod2BitChar c x * zmod2BitChar c y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [zmod2BitChar, zmod2_add_self]

lemma zmod2BitChar_add_left (c₁ c₂ x : ZMod 2) :
    zmod2BitChar (c₁ + c₂) x = zmod2BitChar c₁ x * zmod2BitChar c₂ x := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    simp [zmod2BitChar, zmod2_add_self]

lemma zmod2BitChar_eq_one_or_neg_one (c x : ZMod 2) :
    zmod2BitChar c x = 1 ∨ zmod2BitChar c x = -1 := by
  unfold zmod2BitChar
  split_ifs <;> simp

lemma sum_zmod2BitChar (c : ZMod 2) :
    ∑ x : ZMod 2, zmod2BitChar c x = if c = 0 then (2 : ℝ) else 0 := by
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact zmod2_eq_zero_or_one x
  rw [huniv, sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [zmod2BitChar]; norm_num
  · simp [zmod2BitChar]

/-- Walsh–Fourier character `χ ↦ (-1)^⟨χ, s⟩` on `Fin r → Fin d → ZMod 2`. -/
def zmod2Char {r d : ℕ} (χ s : Fin r → Fin d → ZMod 2) : ℝ :=
  ∏ i : Fin r, ∏ j : Fin d, zmod2BitChar (χ i j) (s i j)

lemma zmod2Char_zero_left {r d : ℕ} (s : Fin r → Fin d → ZMod 2) :
    zmod2Char 0 s = 1 := by
  simp [zmod2Char, zmod2BitChar_zero_left]

lemma zmod2Char_zero_right {r d : ℕ} (χ : Fin r → Fin d → ZMod 2) :
    zmod2Char χ 0 = 1 := by
  simp [zmod2Char, zmod2BitChar_zero_right]

lemma zmod2Char_comm {r d : ℕ} (χ s : Fin r → Fin d → ZMod 2) :
    zmod2Char χ s = zmod2Char s χ := by
  unfold zmod2Char
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => zmod2BitChar_comm _ _

lemma zmod2Char_add_right {r d : ℕ} (χ s₁ s₂ : Fin r → Fin d → ZMod 2) :
    zmod2Char χ (s₁ + s₂) = zmod2Char χ s₁ * zmod2Char χ s₂ := by
  unfold zmod2Char
  simp_rw [Pi.add_apply, zmod2BitChar_add_right, prod_mul_distrib]

lemma zmod2Char_add_left {r d : ℕ} (χ₁ χ₂ s : Fin r → Fin d → ZMod 2) :
    zmod2Char (χ₁ + χ₂) s = zmod2Char χ₁ s * zmod2Char χ₂ s := by
  unfold zmod2Char
  simp_rw [Pi.add_apply, zmod2BitChar_add_left, prod_mul_distrib]

lemma zmod2Char_eq_one_or_neg_one {r d : ℕ} (χ s : Fin r → Fin d → ZMod 2) :
    zmod2Char χ s = 1 ∨ zmod2Char χ s = -1 := by
  unfold zmod2Char
  have hprod : ∀ {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ),
      (∀ i ∈ S, f i = 1 ∨ f i = -1) → (∏ i ∈ S, f i) = 1 ∨ (∏ i ∈ S, f i) = -1 := by
    intro n S f hf
    induction S using Finset.induction_on with
    | empty => left; simp
    | insert a S ha ih =>
      rw [prod_insert ha]
      rcases hf a (mem_insert_self a S) with h1 | h1 <;>
        rcases ih (fun i hi => hf i (mem_insert_of_mem hi)) with h2 | h2 <;>
        simp [h1, h2]
  exact hprod (univ : Finset (Fin r)) _ fun i _ =>
    hprod (univ : Finset (Fin d)) _ fun j _ => zmod2BitChar_eq_one_or_neg_one _ _

lemma card_auxSpace (r d : ℕ) :
    Fintype.card (Fin r → Fin d → ZMod 2) = 2 ^ (r * d) := by
  simp [ZMod.card, ← pow_mul, mul_comm]

private lemma auxSpace_add_self {r d : ℕ} (s : Fin r → Fin d → ZMod 2) : s + s = 0 := by
  funext i j
  exact zmod2_add_self (s i j)

private lemma auxSpace_add_eq_zero_iff {r d : ℕ} (s₁ s₂ : Fin r → Fin d → ZMod 2) :
    s₁ + s₂ = 0 ↔ s₁ = s₂ := by
  constructor
  · intro h
    funext i j
    exact (zmod2_add_eq_zero_iff (s₁ i j) (s₂ i j)).mp (congrFun (congrFun h i) j)
  · rintro rfl
    exact auxSpace_add_self s₁

lemma sum_zmod2Char {r d : ℕ} (χ : Fin r → Fin d → ZMod 2) :
    ∑ s : Fin r → Fin d → ZMod 2, zmod2Char χ s =
      if χ = 0 then (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) else 0 := by
  have hfact :
      ∏ i : Fin r, ∏ j : Fin d, ∑ b : ZMod 2, zmod2BitChar (χ i j) b =
        ∑ s : Fin r → Fin d → ZMod 2, zmod2Char χ s := by
    calc
      ∏ i : Fin r, ∏ j : Fin d, ∑ b : ZMod 2, zmod2BitChar (χ i j) b
          = ∏ i : Fin r, ∑ row : Fin d → ZMod 2, ∏ j : Fin d, zmod2BitChar (χ i j) (row j) :=
            prod_congr rfl fun i _ => Fintype.prod_sum _
      _ = ∑ s : Fin r → Fin d → ZMod 2, zmod2Char χ s :=
            Fintype.prod_sum _
  rw [← hfact]
  simp_rw [sum_zmod2BitChar]
  by_cases hχ : χ = 0
  · subst hχ
    simp [← pow_mul, mul_comm]
  · simp only [hχ, ↓reduceIte]
    have hex : ∃ i : Fin r, ∃ j : Fin d, χ i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hχ (funext fun i => funext fun j => hall i j)
    obtain ⟨i, j, hij⟩ := hex
    refine prod_eq_zero (mem_univ i) ?_
    exact prod_eq_zero (mem_univ j) (by simp [hij])

lemma zmod2Char_orthog {r d : ℕ} (χ₁ χ₂ : Fin r → Fin d → ZMod 2) :
    (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
        ∑ s : Fin r → Fin d → ZMod 2, zmod2Char χ₁ s * zmod2Char χ₂ s =
      if χ₁ = χ₂ then 1 else 0 := by
  simp_rw [← zmod2Char_add_left]
  rw [sum_zmod2Char]
  simp only [auxSpace_add_eq_zero_iff]
  split_ifs with h
  · have hpos : (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel₀ hpos
  · simp

/-- Walsh–Fourier coefficient `v̂(χ) = |H|⁻¹ ∑_h v(h) χ(h)`. -/
def walshCoeff {r d : ℕ} (v : (Fin r → Fin d → ZMod 2) → ℝ)
    (χ : Fin r → Fin d → ZMod 2) : ℝ :=
  (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
    ∑ h : Fin r → Fin d → ZMod 2, v h * zmod2Char χ h

/-- Unnormalized Walsh–Fourier transform `μ̂(χ) = ∑_s μ(s) χ(s)` of a measure `μ`. -/
def walshHat {r d : ℕ} (μ : (Fin r → Fin d → ZMod 2) → ℝ)
    (χ : Fin r → Fin d → ZMod 2) : ℝ :=
  ∑ s : Fin r → Fin d → ZMod 2, μ s * zmod2Char χ s

lemma walsh_inversion {r d : ℕ} (v : (Fin r → Fin d → ZMod 2) → ℝ)
    (h : Fin r → Fin d → ZMod 2) :
    v h = ∑ χ : Fin r → Fin d → ZMod 2, walshCoeff v χ * zmod2Char χ h := by
  unfold walshCoeff
  calc
    v h = ∑ h' : Fin r → Fin d → ZMod 2, v h' * (if h' = h then (1 : ℝ) else 0) := by
          simp
    _ = ∑ h' : Fin r → Fin d → ZMod 2, v h' *
          ((Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
            ∑ χ : Fin r → Fin d → ZMod 2, zmod2Char h' χ * zmod2Char h χ) := by
          refine sum_congr rfl fun h' _ => ?_
          rw [zmod2Char_orthog]
    _ = ∑ χ : Fin r → Fin d → ZMod 2,
          ((Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
            ∑ h' : Fin r → Fin d → ZMod 2, v h' * zmod2Char χ h') * zmod2Char χ h := by
          simp_rw [mul_sum, ← mul_assoc]
          rw [sum_comm]
          refine sum_congr rfl fun χ _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun h' _ => ?_
          rw [zmod2Char_comm h' χ, zmod2Char_comm h χ]
          ring

lemma walsh_parseval {r d : ℕ} (v : (Fin r → Fin d → ZMod 2) → ℝ) :
    uInner v v = ∑ χ : Fin r → Fin d → ZMod 2, (walshCoeff v χ) ^ 2 := by
  unfold uInner
  have h1 : ∑ h : Fin r → Fin d → ZMod 2, v h * v h =
      ∑ h : Fin r → Fin d → ZMod 2,
        v h * ∑ χ : Fin r → Fin d → ZMod 2, walshCoeff v χ * zmod2Char χ h :=
    sum_congr rfl fun h _ => by rw [← walsh_inversion v h]
  rw [h1]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  have hterm :
      ∑ h : Fin r → Fin d → ZMod 2,
          (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
            (v h * (walshCoeff v χ * zmod2Char χ h)) =
        walshCoeff v χ * walshCoeff v χ := by
    rw [← mul_sum]
    have h2 : ∑ h : Fin r → Fin d → ZMod 2, v h * (walshCoeff v χ * zmod2Char χ h) =
        walshCoeff v χ * ∑ h : Fin r → Fin d → ZMod 2, v h * zmod2Char χ h := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => by ring
    rw [h2]
    unfold walshCoeff
    ring
  rw [hterm, sq]

lemma walshCoeff_convolve {r d : ℕ} (ν v : (Fin r → Fin d → ZMod 2) → ℝ)
    (χ : Fin r → Fin d → ZMod 2) :
    walshCoeff (fun h => ∑ s, ν s * v (h + s)) χ = walshHat ν χ * walshCoeff v χ := by
  unfold walshCoeff walshHat
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hshift :
      ∑ h : Fin r → Fin d → ZMod 2, ν s * v (h + s) * zmod2Char χ h =
        ν s * zmod2Char χ s * ∑ h' : Fin r → Fin d → ZMod 2, v h' * zmod2Char χ h' := by
    have hcomp :
        ∑ h' : Fin r → Fin d → ZMod 2, v h' * zmod2Char χ h' =
          ∑ h : Fin r → Fin d → ZMod 2, v (h + s) * zmod2Char χ (h + s) :=
      (Equiv.sum_comp (Equiv.addRight s) fun h' => v h' * zmod2Char χ h').symm
    rw [hcomp, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [zmod2Char_add_right]
    have hsq : zmod2Char χ s * zmod2Char χ s = 1 := by
      rcases zmod2Char_eq_one_or_neg_one χ s with h1 | h1 <;> simp [h1]
    calc
      ν s * v (h + s) * zmod2Char χ h
          = ν s * (zmod2Char χ s * zmod2Char χ s) * (v (h + s) * zmod2Char χ h) := by
            rw [hsq, mul_one]; ring
      _ = ν s * zmod2Char χ s * (v (h + s) * (zmod2Char χ h * zmod2Char χ s)) := by ring
  rw [hshift]
  ring

/-- Spectral characterization of `shiftOp μ - projH` on `X × (Fin r → Fin d → ZMod 2)`:
if `∑ s, μ s = 1` and every non-trivial character `χ ≠ 0` has `|walshHat μ χ| ≤ δ`, then
`OpNormLe (shiftOp (X := X) μ - projH) δ`. -/
theorem opNormLe_shiftOp_sub_projH_of_walshHat {X : Type*} [Fintype X] {r d : ℕ}
    {μ : (Fin r → Fin d → ZMod 2) → ℝ} (hμ_sum : ∑ s, μ s = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hhat : ∀ χ ≠ 0, |walshHat μ χ| ≤ δ) :
    OpNormLe (shiftOp (X := X) μ - projH) δ := by
  let ν : (Fin r → Fin d → ZMod 2) → ℝ :=
    fun s => μ s - (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹
  have hν_hat : ∀ χ : Fin r → Fin d → ZMod 2,
      walshHat ν χ = if χ = 0 then 0 else walshHat μ χ := by
    intro χ
    unfold walshHat ν
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    rw [sum_zmod2Char]
    split_ifs with hχ
    · subst hχ
      have hpos : (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [zmod2Char_zero_left, mul_one, hμ_sum, inv_mul_cancel₀ hpos, sub_self]
    · simp
  have hfiber : ∀ v : (Fin r → Fin d → ZMod 2) → ℝ,
      uInner (fun h => ∑ s, ν s * v (h + s)) (fun h => ∑ s, ν s * v (h + s)) ≤
        δ ^ 2 * uInner v v := by
    intro v
    rw [walsh_parseval, walsh_parseval, mul_sum]
    refine sum_le_sum fun χ _ => ?_
    rw [walshCoeff_convolve, hν_hat]
    split_ifs with hχ
    · simp only [zero_mul]
      rw [zero_pow (by norm_num : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg δ) (sq_nonneg (walshCoeff v χ))
    · rw [mul_pow]
      have hsq : walshHat μ χ ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hhat χ hχ) 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  refine ⟨hδ0, fun g => ?_⟩
  have hnn : 0 ≤ δ * uNorm g := mul_nonneg hδ0 (uNorm_nonneg g)
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, uNorm_sq]
  unfold uInner
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have heval : ∀ (x : X) (h : Fin r → Fin d → ZMod 2),
      (shiftOp (X := X) μ - projH (X := X) (G := Fin d → ZMod 2) (r := r)) g (x, h) =
        ∑ s, ν s * g (x, h + s) := by
    intro x h
    change shiftOp (X := X) μ g (x, h) -
      projH (X := X) (G := Fin d → ZMod 2) (r := r) g (x, h) = _
    rw [shiftOp_apply, projH, shiftOp_apply]
    simp only [ν, sub_mul, sum_sub_distrib]
  calc
    (Fintype.card X : ℝ)⁻¹ * (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
        ∑ x : X, ∑ h : Fin r → Fin d → ZMod 2,
          (shiftOp (X := X) μ - projH (X := X) (G := Fin d → ZMod 2) (r := r)) g (x, h) *
            (shiftOp (X := X) μ - projH (X := X) (G := Fin d → ZMod 2) (r := r)) g (x, h)
        = (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            uInner (fun h => ∑ s, ν s * g (x, h + s))
              (fun h => ∑ s, ν s * g (x, h + s)) := by
          rw [mul_assoc, mul_sum]
          congr 1
          refine sum_congr rfl fun x _ => ?_
          unfold uInner
          congr 1
          refine sum_congr rfl fun h _ => by rw [heval x h]
    _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, (δ ^ 2 * uInner (fun h => g (x, h))
            (fun h => g (x, h))) := by
          apply mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hfiber (fun h => g (x, h)))
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
    _ = δ ^ 2 * ((Fintype.card X : ℝ)⁻¹ * (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ)⁻¹ *
            ∑ x : X, ∑ h : Fin r → Fin d → ZMod 2, g (x, h) * g (x, h)) := by
          unfold uInner
          rw [← mul_sum, ← mul_sum]
          ring

/-! ### Section 2: Empirical Shift Distribution, Hoeffding Tail, and Multiset Existence -/

/-- Empirical probability distribution of a multiset `shifts : Fin D' → H`. -/
def empiricalDist {H : Type*} [Fintype H] [DecidableEq H] {D' : ℕ}
    (shifts : Fin D' → H) (s : H) : ℝ :=
  (D' : ℝ)⁻¹ * ((univ.filter fun j : Fin D' => shifts j = s).card : ℝ)

lemma empiricalDist_nonneg {H : Type*} [Fintype H] [DecidableEq H] {D' : ℕ}
    (shifts : Fin D' → H) (s : H) :
    0 ≤ empiricalDist shifts s := by
  unfold empiricalDist
  positivity

lemma sum_empiricalDist {H : Type*} [Fintype H] [DecidableEq H] {D' : ℕ} (hD' : 0 < D')
    (shifts : Fin D' → H) :
    ∑ s : H, empiricalDist shifts s = 1 := by
  unfold empiricalDist
  rw [← mul_sum]
  have hsum : ∑ s : H, ((univ.filter fun j : Fin D' => shifts j = s).card : ℝ) = (D' : ℝ) := by
    have hnat : ∑ s : H, (univ.filter fun j : Fin D' => shifts j = s).card = D' := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset (Fin D')))
        (t := (univ : Finset H)) (g := shifts)
    exact_mod_cast hnat
  rw [hsum]
  have hne : (D' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD')
  exact inv_mul_cancel₀ hne

lemma walshHat_empiricalDist {r d D' : ℕ}
    (shifts : Fin D' → (Fin r → Fin d → ZMod 2)) (χ : Fin r → Fin d → ZMod 2) :
    walshHat (empiricalDist shifts) χ =
      (D' : ℝ)⁻¹ * ∑ j : Fin D', zmod2Char χ (shifts j) := by
  unfold walshHat empiricalDist
  have hfib :
      ∑ j : Fin D', zmod2Char χ (shifts j) =
        ∑ s : Fin r → Fin d → ZMod 2,
          ∑ j ∈ univ.filter (fun j : Fin D' => shifts j = s), zmod2Char χ (shifts j) :=
    (Finset.sum_fiberwise_of_maps_to (g := shifts) (t := univ) (fun _ _ => mem_univ _)
      (fun j => zmod2Char χ (shifts j))).symm
  rw [hfib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hconst :
      ∑ j ∈ univ.filter (fun j : Fin D' => shifts j = s), zmod2Char χ (shifts j) =
        ((univ.filter fun j : Fin D' => shifts j = s).card : ℝ) * zmod2Char χ s := by
    have : ∑ j ∈ univ.filter (fun j : Fin D' => shifts j = s), zmod2Char χ (shifts j) =
        ∑ _j ∈ univ.filter (fun j : Fin D' => shifts j = s), zmod2Char χ s :=
      sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    rw [this, sum_const, nsmul_eq_mul]
  rw [hconst]
  ring

private lemma exp_mul_eq_cosh_add_mul_sinh (t : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Real.exp (t * ε) = Real.cosh t + ε * Real.sinh t := by
  rw [Real.cosh_eq, Real.sinh_eq]
  rcases hε with rfl | rfl <;> ring_nf

private lemma sum_exp_zmod2Char_le {r d : ℕ} {χ : Fin r → Fin d → ZMod 2} (hχ : χ ≠ 0) (t : ℝ) :
    ∑ s : Fin r → Fin d → ZMod 2, Real.exp (t * zmod2Char χ s) ≤
      (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) * Real.exp (t ^ 2 / 2) := by
  have hlin :
      ∑ s : Fin r → Fin d → ZMod 2, Real.exp (t * zmod2Char χ s) =
        (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) * Real.cosh t := by
    calc
      ∑ s : Fin r → Fin d → ZMod 2, Real.exp (t * zmod2Char χ s)
          = ∑ s : Fin r → Fin d → ZMod 2,
              (Real.cosh t + zmod2Char χ s * Real.sinh t) :=
            sum_congr rfl fun s _ =>
              exp_mul_eq_cosh_add_mul_sinh t (zmod2Char_eq_one_or_neg_one χ s)
      _ = (∑ _s : Fin r → Fin d → ZMod 2, Real.cosh t) +
            (∑ s : Fin r → Fin d → ZMod 2, zmod2Char χ s) * Real.sinh t := by
            rw [sum_add_distrib, ← sum_mul]
      _ = (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) * Real.cosh t := by
            rw [sum_zmod2Char]
            simp [hχ]
  rw [hlin]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (Nat.cast_nonneg _)

private lemma zmod2Char_mgf_le {r d : ℕ} (D' : ℕ) {χ : Fin r → Fin d → ZMod 2} (hχ : χ ≠ 0)
    (t : ℝ) :
    ∑ shifts : Fin D' → (Fin r → Fin d → ZMod 2),
        Real.exp (t * ∑ j : Fin D', zmod2Char χ (shifts j)) ≤
      (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) ^ D' * Real.exp ((D' : ℝ) * (t ^ 2 / 2)) := by
  have hprod :
      ∑ shifts : Fin D' → (Fin r → Fin d → ZMod 2),
          Real.exp (t * ∑ j : Fin D', zmod2Char χ (shifts j)) =
        ∏ _j : Fin D', ∑ s : Fin r → Fin d → ZMod 2, Real.exp (t * zmod2Char χ s) := by
    simp_rw [mul_sum, Real.exp_sum]
    exact (Fintype.prod_sum (fun (_ : Fin D') (s : Fin r → Fin d → ZMod 2) =>
      Real.exp (t * zmod2Char χ s))).symm
  rw [hprod, prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_exp_zmod2Char_le hχ t) D'

private lemma card_bad_shifts_le {r d D' : ℕ} (hD' : 0 < D') {χ : Fin r → Fin d → ZMod 2}
    (hχ : χ ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ((univ.filter fun shifts : Fin D' → (Fin r → Fin d → ZMod 2) =>
        δ < |walshHat (empiricalDist shifts) χ|).card : ℝ) ≤
      2 * (Fintype.card (Fin r → Fin d → ZMod 2) : ℝ) ^ D' *
        Real.exp (-(D' : ℝ) * δ ^ 2 / 2) := by
  let H := Fin r → Fin d → ZMod 2
  let B : Finset (Fin D' → H) :=
    univ.filter fun shifts => δ < |walshHat (empiricalDist shifts) χ|
  let S (shifts : Fin D' → H) : ℝ := ∑ j : Fin D', zmod2Char χ (shifts j)
  have hD'pos : (0 : ℝ) < D' := Nat.cast_pos.mpr hD'
  have hsum :
      (B.card : ℝ) * Real.exp ((D' : ℝ) * δ ^ 2) ≤
        2 * ((Fintype.card H : ℝ) ^ D' * Real.exp ((D' : ℝ) * (δ ^ 2 / 2))) := by
    calc
      (B.card : ℝ) * Real.exp ((D' : ℝ) * δ ^ 2)
          = ∑ _shifts ∈ B, Real.exp ((D' : ℝ) * δ ^ 2) := by simp
      _ ≤ ∑ shifts ∈ B, (Real.exp (δ * S shifts) + Real.exp (-δ * S shifts)) := by
            refine sum_le_sum fun shifts hshifts => ?_
            have hlt : δ < |walshHat (empiricalDist shifts) χ| := (mem_filter.mp hshifts).2
            rw [walshHat_empiricalDist, abs_mul, abs_of_pos (inv_pos.mpr hD'pos)] at hlt
            have hS : (D' : ℝ) * δ < |S shifts| := by
              have h1 := mul_lt_mul_of_pos_left hlt hD'pos
              rwa [← mul_assoc, mul_inv_cancel₀ hD'pos.ne', one_mul] at h1
            have hexp_le : (D' : ℝ) * δ ^ 2 ≤ δ * |S shifts| := by
              have : (D' : ℝ) * δ * δ ≤ |S shifts| * δ :=
                mul_le_mul_of_nonneg_right hS.le hδ0
              linarith
            rcases le_total 0 (S shifts) with hs | hs
            · rw [abs_of_nonneg hs] at hexp_le
              exact (Real.exp_le_exp.mpr hexp_le).trans
                (le_add_of_nonneg_right (Real.exp_pos _).le)
            · rw [abs_of_nonpos hs, mul_neg, ← neg_mul] at hexp_le
              exact (Real.exp_le_exp.mpr hexp_le).trans
                (le_add_of_nonneg_left (Real.exp_pos _).le)
      _ ≤ ∑ shifts : Fin D' → H, (Real.exp (δ * S shifts) + Real.exp (-δ * S shifts)) :=
            sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ _ := by
            rw [sum_add_distrib, two_mul]
            exact add_le_add (zmod2Char_mgf_le D' hχ δ)
              (by simpa only [neg_sq] using zmod2Char_mgf_le D' hχ (-δ))
  have hmul :
      (B.card : ℝ) ≤
        2 * ((Fintype.card H : ℝ) ^ D' * Real.exp ((D' : ℝ) * (δ ^ 2 / 2))) *
          Real.exp (-((D' : ℝ) * δ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-((D' : ℝ) * δ ^ 2))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    exact h1
  refine hmul.trans (le_of_eq ?_)
  have hexp :
      Real.exp ((D' : ℝ) * (δ ^ 2 / 2)) * Real.exp (-((D' : ℝ) * δ ^ 2)) =
        Real.exp (-(D' : ℝ) * δ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    2 * ((Fintype.card H : ℝ) ^ D' * Real.exp ((D' : ℝ) * (δ ^ 2 / 2))) *
        Real.exp (-((D' : ℝ) * δ ^ 2))
        = 2 * (Fintype.card H : ℝ) ^ D' *
            (Real.exp ((D' : ℝ) * (δ ^ 2 / 2)) * Real.exp (-((D' : ℝ) * δ ^ 2))) := by ring
    _ = 2 * (Fintype.card H : ℝ) ^ D' * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) := by rw [hexp]

/-- Existence of a shift multiset on `Fin r → (Fin d → ZMod 2)` with all non-trivial Walsh–Fourier
coefficients bounded by `δ`. -/
theorem exists_shift_multiset_walsh {r d D' : ℕ} (hD' : 0 < D') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : 2 * ((2 : ℝ) ^ (r * d) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) < 1) :
    ∃ shifts : Fin D' → (Fin r → (Fin d → ZMod 2)),
      ∀ χ ≠ 0, |walshHat (empiricalDist shifts) χ| ≤ δ := by
  let H := Fin r → Fin d → ZMod 2
  let Nonzero : Finset H := univ.filter (· ≠ 0)
  let Bad (χ : H) : Finset (Fin D' → H) :=
    univ.filter fun shifts => δ < |walshHat (empiricalDist shifts) χ|
  have hcard_nz : (Nonzero.card : ℝ) = (2 : ℝ) ^ (r * d) - 1 := by
    have h0 : (0 : H) ∈ (univ : Finset H) := mem_univ 0
    have hfilt : Nonzero = univ.erase (0 : H) := by
      ext χ
      simp [Nonzero]
    rw [hfilt, card_erase_of_mem h0, card_univ, card_auxSpace]
    have hge1 : 1 ≤ 2 ^ (r * d) := Nat.one_le_two_pow
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) ^ D' := by
    have : 0 < Fintype.card H := Fintype.card_pos
    positivity
  have hunion : ((Nonzero.biUnion Bad).card : ℝ) < (Fintype.card (Fin D' → H) : ℝ) := by
    calc
      ((Nonzero.biUnion Bad).card : ℝ)
          ≤ ∑ χ ∈ Nonzero, ((Bad χ).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _χ ∈ Nonzero,
            (2 * (Fintype.card H : ℝ) ^ D' * Real.exp (-(D' : ℝ) * δ ^ 2 / 2)) :=
            sum_le_sum fun χ hχ => card_bad_shifts_le hD' (mem_filter.mp hχ).2 hδ0
      _ = (Nonzero.card : ℝ) *
            (2 * (Fintype.card H : ℝ) ^ D' * Real.exp (-(D' : ℝ) * δ ^ 2 / 2)) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (2 * ((2 : ℝ) ^ (r * d) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2)) *
            (Fintype.card H : ℝ) ^ D' := by
            rw [hcard_nz]
            ring
      _ < 1 * (Fintype.card H : ℝ) ^ D' := mul_lt_mul_of_pos_right hbound hHpos
      _ = (Fintype.card (Fin D' → H) : ℝ) := by
            rw [one_mul]
            have hcard : Fintype.card (Fin D' → H) = Fintype.card H ^ D' := by
              rw [Fintype.card_fun, Fintype.card_fin]
            rw [hcard, Nat.cast_pow]
  have hlt_nat : (Nonzero.biUnion Bad).card < (univ : Finset (Fin D' → H)).card := by
    rw [card_univ]
    exact_mod_cast hunion
  have hne : Nonzero.biUnion Bad ≠ univ := fun h => by
    rw [h] at hlt_nat
    exact lt_irrefl _ hlt_nat
  have hex : ∃ shifts : Fin D' → H, shifts ∉ Nonzero.biUnion Bad := by
    by_contra hall
    push Not at hall
    exact hne (eq_univ_iff_forall.mpr hall)
  obtain ⟨shifts, hshifts⟩ := hex
  refine ⟨shifts, fun χ hχ => ?_⟩
  have hnotbad : shifts ∉ Bad χ := fun hb =>
    hshifts (mem_biUnion.mpr ⟨χ, mem_filter.mpr ⟨mem_univ _, hχ⟩, hb⟩)
  exact not_lt.mp fun hgt => hnotbad (mem_filter.mpr ⟨mem_univ _, hgt⟩)

/-- **Auxiliary shift multiset existence (Building Block 1):**
For any `r d D' : ℕ` (`0 < D'`) and `δ ≥ 0` satisfying
`2 * ((2 : ℝ) ^ (r * d) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) < 1`, there exists a multiset
`shifts : Fin D' → (Fin r → (Fin d → ZMod 2))` whose empirical distribution `μ = empiricalDist shifts`
is a probability distribution satisfying `OpNormLe (shiftOp (X := X) μ - projH) δ`. -/
theorem exists_shift_multiset {X : Type*} [Fintype X]
    {r d D' : ℕ} (hD' : 0 < D') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : 2 * ((2 : ℝ) ^ (r * d) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) < 1) :
    ∃ shifts : Fin D' → (Fin r → (Fin d → ZMod 2)),
      let μ := empiricalDist shifts
      (∀ s, 0 ≤ μ s) ∧
      (∑ s, μ s = 1) ∧
      OpNormLe (shiftOp (X := X) μ - projH) δ := by
  obtain ⟨shifts, hhat⟩ := exists_shift_multiset_walsh hD' hδ0 hbound
  refine ⟨shifts, empiricalDist_nonneg shifts, sum_empiricalDist hD' shifts, ?_⟩
  exact opNormLe_shiftOp_sub_projH_of_walshHat (sum_empiricalDist hD' shifts) hδ0 hhat

/-! ### Section 3: Outer Permutation Power Amplification -/

/-- The `t`-step composed permutation family `permPow π t : (Fin t → G) → Equiv.Perm X`,
ordered so that `avgPermOp (permPow π (t + 1)) = (avgPermOp π).comp (avgPermOp (permPow π t))`. -/
def permPow {X G : Type*} (π : G → Equiv.Perm X) :
    (t : ℕ) → (Fin t → G) → Equiv.Perm X
  | 0, _ => 1
  | t + 1, g => permPow π t (fun i => g i.succ) * π (g 0)

lemma permOp_one {X : Type*} :
    permOp (1 : Equiv.Perm X) = LinearMap.id := by
  ext v x
  rfl

lemma permOp_mul {X : Type*} (σ₁ σ₂ : Equiv.Perm X) :
    permOp (σ₂ * σ₁) = (permOp σ₁).comp (permOp σ₂) := by
  ext v x
  rfl

lemma avgPermOp_permPow_zero {X G : Type*} [Fintype G] (π : G → Equiv.Perm X) :
    avgPermOp (permPow π 0) = LinearMap.id := by
  apply LinearMap.ext; intro v; ext x
  rw [avgPermOp_apply, Fintype.sum_unique]
  simp [permPow]

lemma avgPermOp_permPow_succ {X G : Type*} [Fintype G] (π : G → Equiv.Perm X) (t : ℕ) :
    avgPermOp (permPow π (t + 1)) = (avgPermOp π).comp (avgPermOp (permPow π t)) := by
  apply LinearMap.ext; intro v; ext x
  simp only [LinearMap.comp_apply, avgPermOp_apply]
  have hsplit :
      ∑ g : Fin (t + 1) → G, v (permPow π (t + 1) g x) =
        ∑ a : G, ∑ g' : Fin t → G, v (permPow π t g' (π a x)) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => G)).symm _ _ ?_
    intro g
    rfl
  rw [hsplit]
  have hcard : Fintype.card (Fin (t + 1) → G) =
      Fintype.card G * Fintype.card (Fin t → G) := by
    simp [pow_succ']
  rw [hcard, Nat.cast_mul, mul_inv]
  simp_rw [← mul_sum]
  ring

lemma permOp_comp_unifOp {X : Type*} [Fintype X] (σ : Equiv.Perm X) :
    (permOp σ).comp unifOp = unifOp := by
  apply LinearMap.ext; intro v; ext x
  rfl

lemma unifOp_comp_permOp {X : Type*} [Fintype X] (σ : Equiv.Perm X) :
    unifOp.comp (permOp σ) = unifOp := by
  apply LinearMap.ext; intro v; ext x
  simp only [LinearMap.comp_apply, unifOp, permOp, mean, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact Equiv.sum_comp σ v

lemma avgPermOp_comp_unifOp {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (π : G → Equiv.Perm X) :
    (avgPermOp π).comp unifOp = unifOp := by
  apply LinearMap.ext; intro v; ext x
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avgPermOp_apply, unifOp, hpos]

lemma unifOp_comp_avgPermOp {X G : Type*} [Fintype X] [Fintype G] [Nonempty G]
    (π : G → Equiv.Perm X) :
    unifOp.comp (avgPermOp π) = unifOp := by
  apply LinearMap.ext; intro v; ext x
  have hpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [LinearMap.comp_apply, unifOp, avgPermOp_apply, mean, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_sum, sum_comm]
  have hperm : ∑ g : G, ∑ y : X, v (π g y) = ∑ _g : G, ∑ y : X, v y :=
    sum_congr rfl fun g _ => Equiv.sum_comp (π g) v
  rw [hperm, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hpos]

lemma opNormLe_id_sub_unifOp {X : Type*} [Fintype X] [Nonempty X] :
    OpNormLe (LinearMap.id - unifOp (X := X)) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [one_mul]
  apply Real.sqrt_le_sqrt
  have hpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp :
      uInner (v - unifOp v) (v - unifOp v) = uInner v v - (mean v) ^ 2 := by
    unfold uInner unifOp
    simp only [Pi.sub_apply, LinearMap.coe_mk, AddHom.coe_mk]
    unfold mean
    have hsum :
        ∑ x : X, (v x - (Fintype.card X : ℝ)⁻¹ * ∑ y : X, v y) *
            (v x - (Fintype.card X : ℝ)⁻¹ * ∑ y : X, v y) =
          (∑ x : X, v x * v x) -
            2 * ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, v y) * (∑ x : X, v x) +
            (Fintype.card X : ℝ) * ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, v y) ^ 2 := by
      set m := (Fintype.card X : ℝ)⁻¹ * ∑ y : X, v y
      have : ∑ x : X, (v x - m) * (v x - m) =
          ∑ x : X, (v x * v x - 2 * m * v x + m ^ 2) :=
        sum_congr rfl fun x _ => by ring
      rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum]
    field_simp [hpos]
    ring
  change uInner (v - unifOp v) (v - unifOp v) ≤ uInner v v
  rw [hexp]
  linarith [sq_nonneg (mean v)]

lemma avgPermOp_permPow_sub_unifOp_succ {X G : Type*} [Fintype X] [Nonempty X]
    [Fintype G] [Nonempty G] (π : G → Equiv.Perm X) (t : ℕ) :
    avgPermOp (permPow π (t + 1)) - unifOp =
      (avgPermOp π - unifOp).comp (avgPermOp (permPow π t) - unifOp) := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
    ← avgPermOp_permPow_succ, avgPermOp_comp_unifOp, unifOp_comp_avgPermOp, unifOp_comp_unifOp]
  abel

/-- **Outer permutation power amplification (Building Block 2):**
If `π : G → Equiv.Perm X` satisfies `OpNormLe (avgPermOp π - unifOp) ρ`, then the `t`-step
composed permutation family `permPow π t : (Fin t → G) → Equiv.Perm X` satisfies
`OpNormLe (avgPermOp (permPow π t) - unifOp) (ρ ^ t)`. -/
theorem opNormLe_avgPermOp_pow {X G : Type*} [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    (π : G → Equiv.Perm X) {ρ : ℝ} (hρ : OpNormLe (avgPermOp π - unifOp) ρ) (t : ℕ) :
    OpNormLe (avgPermOp (permPow π t) - unifOp) (ρ ^ t) := by
  induction t with
  | zero =>
    rw [avgPermOp_permPow_zero, pow_zero]
    exact opNormLe_id_sub_unifOp
  | succ t ih =>
    rw [avgPermOp_permPow_sub_unifOp_succ, pow_succ']
    exact hρ.comp ih

/-- Spectral-gap amplification to `δ ^ 2`: any constant-gap outer expander (`ρ < 1`) reaches
operator norm error `≤ δ ^ 2` after `t` steps (for any `t` with `ρ ^ t ≤ δ ^ 2`, and such `t`
always exists when `0 < δ`). -/
theorem exists_pow_opNormLe_sq {X G : Type*} [Fintype X] [Nonempty X] [Fintype G] [Nonempty G]
    (π : G → Equiv.Perm X) {ρ δ : ℝ}
    (hρ : OpNormLe (avgPermOp π - unifOp) ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    ∃ t : ℕ, OpNormLe (avgPermOp (permPow π t) - unifOp) (δ ^ 2) := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (sq_pos_of_pos hδ) hρ1
  exact ⟨t, (opNormLe_avgPermOp_pow π hρ t).mono ht.le⟩

/-! ### Section 4: Reindexing `permPow` onto Bit-Vectors and Composing with `WalkBound` -/

/-- Reindex a permutation family `π : G → Equiv.Perm X` along an equivalence `e : G' ≃ G`. -/
lemma avgPermOp_comp_equiv {X G G' : Type*} [Fintype G] [Fintype G']
    (π : G → Equiv.Perm X) (e : G' ≃ G) :
    avgPermOp (fun g' => π (e g')) = avgPermOp π := by
  ext v x
  simp only [avgPermOp_apply]
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Reindex the `t`-step walk on `Fin d₀ → ZMod 2` to a single bit-vector index
`Fin (t * d₀) → ZMod 2`. -/
def permPowBits {X : Type*} {d₀ : ℕ} (π₀ : (Fin d₀ → ZMod 2) → Equiv.Perm X) (t : ℕ) :
    (Fin (t * d₀) → ZMod 2) → Equiv.Perm X :=
  fun b => permPow π₀ t (fun i j => b (finProdFinEquiv (i, j)))

lemma avgPermOp_permPowBits {X : Type*} {d₀ : ℕ}
    (π₀ : (Fin d₀ → ZMod 2) → Equiv.Perm X) (t : ℕ) :
    avgPermOp (permPowBits π₀ t) = avgPermOp (permPow π₀ t) := by
  let e : (Fin (t * d₀) → ZMod 2) ≃ (Fin t → Fin d₀ → ZMod 2) :=
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2))).symm.trans
      (Equiv.curry (Fin t) (Fin d₀) (ZMod 2))
  exact avgPermOp_comp_equiv (permPow π₀ t) e

/-- End-to-end wide replacement walk instantiation: given a base expander `π₀` on `X` indexed by
`d₀`-bit strings with spectral norm `ρ` (`ρ ^ t ≤ δ ^ 2`), and shift multiset size `D'` satisfying
the Hoeffding union bound `2 * (2^(r * (t * d₀)) - 1) * exp(-D' * δ^2 / 2) < 1`, there exists an
explicit empirical shift distribution `μ` on `Fin r → (Fin (t * d₀) → ZMod 2)` such that the
wide replacement walk with `permPowBits π₀ t` and `μ` satisfies `WalkBound.walk_expectation_bound`. -/
theorem exists_amplified_walk_bound {X : Type*} [Fintype X] [Nonempty X]
    {d₀ t r D' : ℕ} (hr : 0 < r) (hD' : 0 < D')
    (π₀ : (Fin d₀ → ZMod 2) → Equiv.Perm X) {ρ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : OpNormLe (avgPermOp π₀ - unifOp) ρ) (ht : ρ ^ t ≤ δ ^ 2)
    (hbound : 2 * ((2 : ℝ) ^ (r * (t * d₀)) - 1) * Real.exp (-(D' : ℝ) * δ ^ 2 / 2) < 1) :
    ∃ shifts : Fin D' → (Fin r → (Fin (t * d₀) → ZMod 2)),
      ∀ {w v : ℕ}, r ∣ w → ∀ (f : Fin w → X → ℝ),
        (∀ i x, |f i x| ≤ 1) →
        (univ.filter fun i : Fin w => 2 * δ < |mean (f i)|).card ≤ v →
        |uInner (fun _ => 1)
          (walkOp (permPowBits π₀ t) (empiricalDist shifts) hr w f (fun _ => 1))| ≤
          (8 : ℝ) ^ w * δ ^ (w - 3 * (w / r) - v) := by
  obtain ⟨shifts, hμ_nn, hμ_sum, hB⟩ :=
    exists_shift_multiset (X := X) (r := r) (d := t * d₀) hD' hδ0 hbound
  have hA : OpNormLe (avgPermOp (permPowBits π₀ t) - unifOp) (δ ^ 2) := by
    rw [avgPermOp_permPowBits]
    exact (opNormLe_avgPermOp_pow π₀ hρ t).mono ht
  refine ⟨shifts, fun hdvd f hf hbad => ?_⟩
  exact walk_expectation_bound (permPowBits π₀ t) (empiricalDist shifts)
    hμ_nn hμ_sum hr hδ0 hδ1 hA hB hdvd f hf hbad

end
end AdaptiveMCSP

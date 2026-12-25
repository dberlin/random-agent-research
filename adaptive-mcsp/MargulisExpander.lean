module

public import WalkBound
public import ExpanderWalk
public import Gates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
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
# Explicit Lazy 16-Move Margulis–Gabber–Galil Expander on the Power-of-Two Torus

Formalization of the explicit lazy 16-move Margulis–Gabber–Galil expander on the square
power-of-two torus `Torus m = ZMod (2 ^ m) × ZMod (2 ^ m)`:

1. **Explicit 16-move lazy permutation family (`mggMoves`):**
   8 affine moves `T₁±(x, y) = (x ± 2y, y)`, `T₂±(x, y) = (x ± (2y + 1), y)`,
   `S₁±(x, y) = (x, y ± 2x)`, `S₂±(x, y) = (x, y ± (2x + 1))` plus 8 identity moves,
   indexed by `Fin 4 → ZMod 2` (`d₀ = 4` bits per step).
2. **Constant spectral gap (`opNormLe_mggMoves`, `opNormLe_mggMoves_rational`):**
   Elementary Fourier-character proof (following Jimbo–Maruoka 1987) establishing
   `OpNormLe (avgPermOp (mggAffineMoves m) - unifOp) ((1 + 2 * Real.sqrt 2) / 4)` and
   `OpNormLe (avgPermOp (mggMoves m) - unifOp) ((5 + 2 * Real.sqrt 2) / 8)` (hence `< 49 / 50 < 1`).
3. **Linear binary circuit gate cost (`mggStep_cost`, `mggWalk_cost`, `mggWalkBits_cost`):**
   `34 * m` gates in `Gates.Cost` for one lazy MGG step (ripple-carry `m`-bit modular
   addition/subtraction + move-selector muxing), and `t * (34 * m)` gates for `t` steps.
-/

/-! ### Section 1: The Power-of-Two Torus and the 16-Move Lazy MGG Family -/

/-- The square power-of-two torus `ℤ_{2^m} × ℤ_{2^m}`. -/
abbrev Torus (m : ℕ) := ZMod (2 ^ m) × ZMod (2 ^ m)

/-- `T₁⁺(x, y) = (x + 2y, y)`. -/
def mggT1Pos (m : ℕ) : Equiv.Perm (Torus m) where
  toFun p := (p.1 + 2 * p.2, p.2)
  invFun p := (p.1 - 2 * p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `T₁⁻(x, y) = (x - 2y, y)`. -/
def mggT1Neg (m : ℕ) : Equiv.Perm (Torus m) := (mggT1Pos m).symm

/-- `T₂⁺(x, y) = (x + (2y + 1), y)`. -/
def mggT2Pos (m : ℕ) : Equiv.Perm (Torus m) where
  toFun p := (p.1 + (2 * p.2 + 1), p.2)
  invFun p := (p.1 - (2 * p.2 + 1), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `T₂⁻(x, y) = (x - (2y + 1), y)`. -/
def mggT2Neg (m : ℕ) : Equiv.Perm (Torus m) := (mggT2Pos m).symm

/-- `S₁⁺(x, y) = (x, y + 2x)`. -/
def mggS1Pos (m : ℕ) : Equiv.Perm (Torus m) where
  toFun p := (p.1, p.2 + 2 * p.1)
  invFun p := (p.1, p.2 - 2 * p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `S₁⁻(x, y) = (x, y - 2x)`. -/
def mggS1Neg (m : ℕ) : Equiv.Perm (Torus m) := (mggS1Pos m).symm

/-- `S₂⁺(x, y) = (x, y + (2x + 1))`. -/
def mggS2Pos (m : ℕ) : Equiv.Perm (Torus m) where
  toFun p := (p.1, p.2 + (2 * p.1 + 1))
  invFun p := (p.1, p.2 - (2 * p.1 + 1))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- `S₂⁻(x, y) = (x, y - (2x + 1))`. -/
def mggS2Neg (m : ℕ) : Equiv.Perm (Torus m) := (mggS2Pos m).symm

/-- The 8 affine Margulis–Gabber–Galil moves indexed by `Fin 3 → ZMod 2`:
`b 0` selects `T` (`0`) vs `S` (`1`), `b 1` selects `+` (`0`) vs `-` (`1`),
and `b 2` selects offset `0` (`0`) vs `1` (`1`). -/
def mggAffineMoves (m : ℕ) (b : Fin 3 → ZMod 2) : Equiv.Perm (Torus m) :=
  if b 0 = 1 then
    if b 1 = 1 then
      if b 2 = 1 then mggS2Neg m else mggS1Neg m
    else
      if b 2 = 1 then mggS2Pos m else mggS1Pos m
  else
    if b 1 = 1 then
      if b 2 = 1 then mggT2Neg m else mggT1Neg m
    else
      if b 2 = 1 then mggT2Pos m else mggT1Pos m

/-- The 16 lazy Margulis–Gabber–Galil moves indexed by `Fin 4 → ZMod 2`:
`b 0 = 0` gives 8 identity moves; `b 0 = 1` gives the 8 affine moves. -/
def mggMoves (m : ℕ) (b : Fin 4 → ZMod 2) : Equiv.Perm (Torus m) :=
  if b 0 = 1 then mggAffineMoves m (fun i => b i.succ) else 1

private lemma sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    fin_cases x
    · left; rfl
    · right; rfl
  rw [huniv, sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)]

private lemma avgPermOp_mggMoves (m : ℕ) :
    avgPermOp (mggMoves m) =
      (1 / 2 : ℝ) • (LinearMap.id : (Torus m → ℝ) →ₗ[ℝ] (Torus m → ℝ)) +
        (1 / 2 : ℝ) • avgPermOp (mggAffineMoves m) := by
  apply LinearMap.ext; intro v; ext p
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, avgPermOp_apply]
  have hsplit :
      ∑ b : Fin 4 → ZMod 2, v (mggMoves m b p) =
        ∑ a : ZMod 2, ∑ b' : Fin 3 → ZMod 2, v (mggMoves m (Fin.cons a b') p) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 4 => ZMod 2)).symm _ _ (fun _ => rfl)
  rw [hsplit, sum_zmod2]
  have h0 : ∀ b' : Fin 3 → ZMod 2, mggMoves m (Fin.cons 0 b') p = p := by
    intro b'
    simp [mggMoves]
  have h1 : ∀ b' : Fin 3 → ZMod 2, mggMoves m (Fin.cons 1 b') p = mggAffineMoves m b' p := by
    intro b'
    simp [mggMoves]
  simp_rw [h0, h1]
  have hc4 : (Fintype.card (Fin 4 → ZMod 2) : ℝ) = 16 := by simp [ZMod.card]
  have hc3 : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by simp [ZMod.card]
  rw [sum_const, card_univ, hc4, hc3]
  simp only [nsmul_eq_mul, hc3]
  ring

private lemma avgPermOp_mggAffineMoves_apply (m : ℕ) (v : Torus m → ℝ) (p : Torus m) :
    avgPermOp (mggAffineMoves m) v p =
      (8 : ℝ)⁻¹ * (v (mggT1Pos m p) + v (mggT2Pos m p) + v (mggT1Neg m p) + v (mggT2Neg m p) +
        v (mggS1Pos m p) + v (mggS2Pos m p) + v (mggS1Neg m p) + v (mggS2Neg m p)) := by
  rw [avgPermOp_apply]
  have hc3 : (Fintype.card (Fin 3 → ZMod 2) : ℝ) = 8 := by simp [ZMod.card]
  rw [hc3]
  congr 1
  have h1 :
      ∑ b : Fin 3 → ZMod 2, v (mggAffineMoves m b p) =
        ∑ a : ZMod 2, ∑ b' : Fin 2 → ZMod 2, v (mggAffineMoves m (Fin.cons a b') p) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => ZMod 2)).symm _ _ (fun _ => rfl)
  have h2 : ∀ a : ZMod 2,
      ∑ b' : Fin 2 → ZMod 2, v (mggAffineMoves m (Fin.cons a b') p) =
        ∑ c : ZMod 2, ∑ d : Fin 1 → ZMod 2, v (mggAffineMoves m (Fin.cons a (Fin.cons c d)) p) := by
    intro a
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 2 => ZMod 2)).symm _ _ (fun _ => rfl)
  have h3 : ∀ a c : ZMod 2,
      ∑ d : Fin 1 → ZMod 2, v (mggAffineMoves m (Fin.cons a (Fin.cons c d)) p) =
        ∑ e : ZMod 2, v (mggAffineMoves m (Fin.cons a (Fin.cons c (fun _ => e))) p) := by
    intro a c
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ (fun d =>
      congrArg (fun f => v (mggAffineMoves m (Fin.cons a (Fin.cons c f)) p))
        (funext fun i => by rw [Fin.eq_zero i]; rfl))
  have heval : ∀ a c e : ZMod 2,
      mggAffineMoves m (Fin.cons a (Fin.cons c (fun _ : Fin 1 => e))) =
        if a = 1 then
          if c = 1 then (if e = 1 then mggS2Neg m else mggS1Neg m)
          else (if e = 1 then mggS2Pos m else mggS1Pos m)
        else
          if c = 1 then (if e = 1 then mggT2Neg m else mggT1Neg m)
          else (if e = 1 then mggT2Pos m else mggT1Pos m) := fun _ _ _ => rfl
  rw [h1]
  simp_rw [h2, h3, heval, sum_zmod2]
  simp [add_assoc]

/-! ### Section 2: Self-Adjoint Polarization Lemma -/

private lemma uInner_add_left {Ω : Type*} [Fintype Ω] (u₁ u₂ v : Ω → ℝ) :
    uInner (u₁ + u₂) v = uInner u₁ v + uInner u₂ v := by
  unfold uInner
  simp only [Pi.add_apply, add_mul, sum_add_distrib, mul_add]

private lemma uInner_sub_left {Ω : Type*} [Fintype Ω] (u₁ u₂ v : Ω → ℝ) :
    uInner (u₁ - u₂) v = uInner u₁ v - uInner u₂ v := by
  unfold uInner
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]

private lemma uInner_add_right {Ω : Type*} [Fintype Ω] (u v₁ v₂ : Ω → ℝ) :
    uInner u (v₁ + v₂) = uInner u v₁ + uInner u v₂ := by
  rw [uInner_comm, uInner_add_left, uInner_comm v₁, uInner_comm v₂]

private lemma uInner_sub_right {Ω : Type*} [Fintype Ω] (u v₁ v₂ : Ω → ℝ) :
    uInner u (v₁ - v₂) = uInner u v₁ - uInner u v₂ := by
  rw [uInner_comm, uInner_sub_left, uInner_comm v₁, uInner_comm v₂]

private lemma uInner_smul_left {Ω : Type*} [Fintype Ω] (a : ℝ) (u v : Ω → ℝ) :
    uInner (a • u) v = a * uInner u v := by
  unfold uInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

private lemma uInner_smul_right {Ω : Type*} [Fintype Ω] (a : ℝ) (u v : Ω → ℝ) :
    uInner u (a • v) = a * uInner u v := by
  rw [uInner_comm, uInner_smul_left, uInner_comm]

/-- For a self-adjoint operator `L` on `L²(Ω)`, the quadratic form bound `|⟨u, L u⟩| ≤ ρ ‖u‖²`
implies the operator norm bound `OpNormLe L ρ`. -/
lemma opNormLe_of_selfAdjoint_quad {Ω : Type*} [Fintype Ω]
    (L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsa : ∀ u v : Ω → ℝ, uInner u (L v) = uInner (L u) v)
    (hquad : ∀ u : Ω → ℝ, |uInner u (L u)| ≤ ρ * uInner u u) :
    OpNormLe L ρ := by
  refine ⟨hρ, fun v => ?_⟩
  by_cases hLv : uNorm (L v) = 0
  · rw [hLv]; exact mul_nonneg hρ (uNorm_nonneg v)
  have ha : 0 < uNorm (L v) := lt_of_le_of_ne (uNorm_nonneg _) (Ne.symm hLv)
  by_cases hv : uNorm v = 0
  · exfalso
    have hvv : uInner v v = 0 := by rw [← uNorm_sq, hv]; norm_num
    have hv0 : v = 0 := by
      ext ω
      by_contra hne
      have hpos : 0 < v ω * v ω := mul_self_pos.mpr hne
      have hsum : 0 < ∑ x : Ω, v x * v x :=
        Finset.sum_pos' (fun x _ => mul_self_nonneg (v x)) ⟨ω, mem_univ ω, hpos⟩
      have hcard : 0 < (Fintype.card Ω : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨ω⟩))
      have : 0 < uInner v v := mul_pos hcard hsum
      linarith
    rw [hv0, map_zero, uNorm_zero] at hLv
    exact hLv rfl
  have hb : 0 < uNorm v := lt_of_le_of_ne (uNorm_nonneg _) (Ne.symm hv)
  set a := uNorm (L v)
  set b := uNorm v
  set x : Ω → ℝ := a • v
  set y : Ω → ℝ := b • L v
  have hxx : uInner x x = a ^ 2 * b ^ 2 := by
    rw [uInner_smul_left, uInner_smul_right, ← uNorm_sq]; ring
  have hyy : uInner y y = a ^ 2 * b ^ 2 := by
    rw [uInner_smul_left, uInner_smul_right, ← uNorm_sq]; ring
  have hxy : uInner x (L y) = a ^ 3 * b := by
    rw [hsa, uInner_smul_right, map_smul, uInner_smul_left, ← uNorm_sq]; ring
  have hpol :
      uInner (x + y) (L (x + y)) - uInner (x - y) (L (x - y)) = 4 * uInner x (L y) := by
    rw [map_add, map_sub, uInner_add_left, uInner_add_right, uInner_add_right,
      uInner_sub_left, uInner_sub_right, uInner_sub_right, hsa y x, uInner_comm (L y) x]
    ring
  have hnorm_sum :
      uInner (x + y) (x + y) + uInner (x - y) (x - y) = 2 * uInner x x + 2 * uInner y y := by
    rw [uInner_add_left, uInner_add_right, uInner_add_right,
      uInner_sub_left, uInner_sub_right, uInner_sub_right, uInner_comm y x]
    ring
  have h4 : 4 * (a ^ 3 * b) ≤ 4 * (ρ * a ^ 2 * b ^ 2) := by
    calc
      4 * (a ^ 3 * b) = 4 * uInner x (L y) := by rw [hxy]
      _ = uInner (x + y) (L (x + y)) - uInner (x - y) (L (x - y)) := hpol.symm
      _ ≤ |uInner (x + y) (L (x + y))| + |uInner (x - y) (L (x - y))| := by
            linarith [le_abs_self (uInner (x + y) (L (x + y))),
              neg_le_abs (uInner (x - y) (L (x - y)))]
      _ ≤ ρ * uInner (x + y) (x + y) + ρ * uInner (x - y) (x - y) :=
            add_le_add (hquad (x + y)) (hquad (x - y))
      _ = ρ * (uInner (x + y) (x + y) + uInner (x - y) (x - y)) := by ring
      _ = ρ * (2 * uInner x x + 2 * uInner y y) := by rw [hnorm_sum]
      _ = 4 * (ρ * a ^ 2 * b ^ 2) := by rw [hxx, hyy]; ring
  have hpos_fac : 0 < 4 * a ^ 2 * b := by positivity
  nlinarith

private lemma uInner_permOp {X : Type*} [Fintype X] (σ : Equiv.Perm X) (u v : X → ℝ) :
    uInner u (permOp σ v) = uInner (permOp σ.symm u) v := by
  unfold uInner permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  exact (Equiv.sum_comp σ.symm fun x => u x * v (σ x)).symm.trans
    (sum_congr rfl fun x _ => by simp)

private lemma mggAffineMoves_selfAdjoint (m : ℕ) (u v : Torus m → ℝ) :
    uInner u (avgPermOp (mggAffineMoves m) v) = uInner (avgPermOp (mggAffineMoves m) u) v := by
  have h1 : ∀ u v : Torus m → ℝ,
      uInner u (avgPermOp (mggAffineMoves m) v) =
        (8 : ℝ)⁻¹ * (uInner u (permOp (mggT1Pos m) v) + uInner u (permOp (mggT2Pos m) v) +
          uInner u (permOp (mggT1Neg m) v) + uInner u (permOp (mggT2Neg m) v) +
          uInner u (permOp (mggS1Pos m) v) + uInner u (permOp (mggS2Pos m) v) +
          uInner u (permOp (mggS1Neg m) v) + uInner u (permOp (mggS2Neg m) v)) := by
    intro u v
    unfold uInner permOp
    simp only [avgPermOp_mggAffineMoves_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [mul_left_comm (u _) (8 : ℝ)⁻¹, ← mul_sum, mul_add, sum_add_distrib]
    ring
  rw [h1 u v, uInner_comm (avgPermOp (mggAffineMoves m) u) v, h1 v u]
  rw [uInner_permOp (mggT1Pos m), uInner_permOp (mggT2Pos m),
    uInner_permOp (mggT1Neg m), uInner_permOp (mggT2Neg m),
    uInner_permOp (mggS1Pos m), uInner_permOp (mggS2Pos m),
    uInner_permOp (mggS1Neg m), uInner_permOp (mggS2Neg m)]
  simp only [mggT1Neg, mggT2Neg, mggS1Neg, mggS2Neg, Equiv.symm_symm]
  simp_rw [uInner_comm _ v]
  ring

private lemma unifOp_selfAdjoint {X : Type*} [Fintype X] (u v : X → ℝ) :
    uInner u (unifOp v) = uInner (unifOp u) v := by
  simp only [uInner, unifOp, mean, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sum_mul, ← mul_sum]
  ring

private lemma mean_sub_unifOp {X : Type*} [Fintype X] [Nonempty X] (u : X → ℝ) :
    mean (u - unifOp u) = 0 := by
  have hpos : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [mean, unifOp, Pi.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp [hpos]
  ring

private lemma uInner_sub_unifOp_quad {X G : Type*} [Fintype X] [Nonempty X]
    [Fintype G] [Nonempty G] (π : G → Equiv.Perm X) (u : X → ℝ) :
    uInner u ((avgPermOp π - unifOp (X := X)) u) =
      uInner (u - unifOp u) (avgPermOp π (u - unifOp u)) := by
  have hA1 : avgPermOp π (unifOp u) = unifOp u := by
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe (avgPermOp_comp_unifOp π)) u
  have hA2 : unifOp (avgPermOp π u) = unifOp u := by
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe (unifOp_comp_avgPermOp π)) u
  have hJ2 : unifOp (unifOp u) = unifOp u := by
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe (unifOp_comp_unifOp (X := X))) u
  rw [LinearMap.sub_apply, map_sub, hA1, uInner_sub_left, uInner_sub_right, uInner_sub_right]
  have h1 : uInner (unifOp u) (avgPermOp π u) = uInner u (unifOp u) := by
    rw [← unifOp_selfAdjoint, hA2]
  have h2 : uInner (unifOp u) (unifOp u) = uInner u (unifOp u) := by
    rw [← unifOp_selfAdjoint, hJ2]
  linarith

/-! ### Section 3: Discrete Fourier Analysis on `Torus m = ZMod (2 ^ m) × ZMod (2 ^ m)` -/

/-- Additive character `k ↦ exp(2πi k / n)` on `ZMod n`. -/
def eChar1 (n : ℕ) (k : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ))

private lemma eChar1_zero (n : ℕ) : eChar1 n 0 = 1 := by
  simp [eChar1]

private lemma eChar1_natCast {n : ℕ} [NeZero n] (j : ℕ) :
    eChar1 n (j : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) := by
  unfold eChar1
  rw [ZMod.val_natCast]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (j : ℂ) = ((j % n : ℕ) : ℂ) + (n : ℂ) * ((j / n : ℕ) : ℂ) := by
    have h := (Nat.mod_add_div j n).symm
    exact_mod_cast h
  have hexp :
      2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * ((j % n : ℕ) : ℂ) / (n : ℂ) +
          ((j / n : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hn]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma eChar1_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    eChar1 n (a + b) = eChar1 n a * eChar1 n b := by
  have ha : ((a.val : ℕ) : ZMod n) = a := ZMod.natCast_zmod_val a
  have hb : ((b.val : ℕ) : ZMod n) = b := ZMod.natCast_zmod_val b
  calc
    eChar1 n (a + b) = eChar1 n (((a.val + b.val : ℕ) : ZMod n)) := by
          rw [Nat.cast_add, ha, hb]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((a.val + b.val : ℕ) : ℂ) / (n : ℂ)) :=
          eChar1_natCast (a.val + b.val)
    _ = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) +
          2 * Real.pi * Complex.I * (b.val : ℂ) / (n : ℂ)) := by
          congr 1; push_cast; ring
    _ = eChar1 n a * eChar1 n b := by
          rw [Complex.exp_add]; rfl

private lemma norm_eChar1 (n : ℕ) (k : ZMod n) : ‖eChar1 n k‖ = 1 := by
  unfold eChar1
  have h : 2 * Real.pi * Complex.I * (k.val : ℂ) / (n : ℂ) =
      (((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma eChar1_neg {n : ℕ} [NeZero n] (k : ZMod n) :
    eChar1 n (-k) = starRingEnd ℂ (eChar1 n k) := by
  have hmul : eChar1 n (-k) * eChar1 n k = 1 := by
    rw [← eChar1_add, neg_add_cancel, eChar1_zero]
  have hstar : starRingEnd ℂ (eChar1 n k) * eChar1 n k = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eChar1]
    simp
  have hne : eChar1 n k ≠ 0 := by
    intro h0
    have := norm_eChar1 n k
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

private lemma eChar1_ne_one {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    eChar1 n a ≠ 1 := by
  unfold eChar1
  intro h
  have h0 : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
  have hlt : a.val < n := ZMod.val_lt a
  have hθ : 2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hθ] at h
  have hcos : Real.cos (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) = 1 := by
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    exact hre
  have hsin : Real.sin (2 * Real.pi * (a.val : ℝ) / (n : ℝ)) = 0 := by
    have him := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact him
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hpos : 0 < 2 * Real.pi * (a.val : ℝ) / (n : ℝ) := by
    have : (0 : ℝ) < a.val := Nat.cast_pos.mpr h0
    positivity
  have hlt2pi : 2 * Real.pi * (a.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have : (a.val : ℝ) < n := Nat.cast_lt.mpr hlt
    nlinarith [Real.pi_pos]
  -- If sin θ = 0 and 0 < θ < 2π, then θ = π, so cos θ = -1 ≠ 1.
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hk0 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hk2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
  have hk1 : k = 1 := by
    have h1 : (0 : ℤ) < k := by exact_mod_cast hk0
    have h2 : k < (2 : ℤ) := by exact_mod_cast hk2
    omega
  subst hk1
  have hθpi : 2 * Real.pi * (a.val : ℝ) / (n : ℝ) = Real.pi := by linarith
  rw [hθpi, Real.cos_pi] at hcos
  norm_num at hcos

private lemma sum_eChar1 {n : ℕ} [NeZero n] (a : ZMod n) :
    ∑ x : ZMod n, eChar1 n (a * x) = if a = 0 then (n : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eChar1_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift :
        eChar1 n a * ∑ x : ZMod n, eChar1 n (a * x) = ∑ x : ZMod n, eChar1 n (a * x) := by
      rw [mul_sum]
      calc
        ∑ x : ZMod n, eChar1 n a * eChar1 n (a * x)
            = ∑ x : ZMod n, eChar1 n (a * (x + 1)) := by
              refine sum_congr rfl fun x _ => ?_
              rw [← eChar1_add]; congr 1; ring
        _ = ∑ x : ZMod n, eChar1 n (a * x) :=
              Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun x => eChar1 n (a * x)
    have hfac : (eChar1 n a - 1) * ∑ x : ZMod n, eChar1 n (a * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (eChar1_ne_one ha))

/-- 2D character on `Torus m = ZMod (2 ^ m) × ZMod (2 ^ m)`. -/
def torusChar (m : ℕ) (a b : Torus m) : ℂ :=
  eChar1 (2 ^ m) (a.1 * b.1 + a.2 * b.2)

private lemma torusChar_orthog (m : ℕ) (a b : Torus m) :
    ((Fintype.card (Torus m) : ℂ)⁻¹) * ∑ p : Torus m, torusChar m a p * starRingEnd ℂ (torusChar m b p) =
      if a = b then 1 else 0 := by
  have hsimp : ∀ p : Torus m,
      torusChar m a p * starRingEnd ℂ (torusChar m b p) =
        eChar1 (2 ^ m) ((a.1 - b.1) * p.1) * eChar1 (2 ^ m) ((a.2 - b.2) * p.2) := by
    intro p
    unfold torusChar
    rw [← eChar1_neg, ← eChar1_add, ← eChar1_add]
    congr 1; ring
  simp_rw [hsimp]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul, sum_eChar1]
  have hcard : (Fintype.card (Torus m) : ℂ) = ((2 ^ m : ℕ) : ℂ) * ((2 ^ m : ℕ) : ℂ) := by
    simp [ZMod.card]
  have hne : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte, hcard]
    field_simp [hne]
  · simp only [hab, ↓reduceIte]
    by_cases h1 : a.1 - b.1 = 0
    · have h2 : a.2 - b.2 ≠ 0 := by
        intro h2
        exact hab (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
      simp [h1, h2]
    · simp [h1]

/-- Normalized 2D discrete Fourier transform on `Torus m`. -/
def torusFourier (m : ℕ) (v : Torus m → ℝ) (a : Torus m) : ℂ :=
  (Fintype.card (Torus m) : ℂ)⁻¹ * ∑ p : Torus m, (v p : ℂ) * starRingEnd ℂ (torusChar m a p)

private lemma torusFourier_zero (m : ℕ) (v : Torus m → ℝ) :
    torusFourier m v (0, 0) = (mean v : ℂ) := by
  unfold torusFourier mean torusChar
  simp [eChar1_zero]

private lemma torus_plancherel (m : ℕ) (u v : Torus m → ℝ) :
    (uInner u v : ℂ) =
      ∑ a : Torus m, torusFourier m u a * starRingEnd ℂ (torusFourier m v a) := by
  unfold torusFourier
  simp_rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h1 :
      ∑ a : Torus m,
          ((Fintype.card (Torus m) : ℂ)⁻¹ * ∑ p : Torus m, (u p : ℂ) * starRingEnd ℂ (torusChar m a p)) *
          ((Fintype.card (Torus m) : ℂ)⁻¹ * ∑ q : Torus m, (v q : ℂ) * torusChar m a q) =
        (Fintype.card (Torus m) : ℂ)⁻¹ *
          ∑ p : Torus m, ∑ q : Torus m, (u p : ℂ) * (v q : ℂ) *
            ((Fintype.card (Torus m) : ℂ)⁻¹ *
              ∑ a : Torus m, torusChar m q a * starRingEnd ℂ (torusChar m p a)) := by
    have hcomm : ∀ a p : Torus m, torusChar m a p = torusChar m p a := by
      intro a p; unfold torusChar; congr 1; ring
    have hstep :
        ∑ a : Torus m,
            ((Fintype.card (Torus m) : ℂ)⁻¹ * ∑ p : Torus m, (u p : ℂ) * starRingEnd ℂ (torusChar m a p)) *
            ((Fintype.card (Torus m) : ℂ)⁻¹ * ∑ q : Torus m, (v q : ℂ) * torusChar m a q) =
          ∑ a : Torus m, ∑ p : Torus m, ∑ q : Torus m,
            (Fintype.card (Torus m) : ℂ)⁻¹ * ((u p : ℂ) * (v q : ℂ) *
              ((Fintype.card (Torus m) : ℂ)⁻¹ * (torusChar m q a * starRingEnd ℂ (torusChar m p a)))) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [hcomm a p, hcomm a q]
      ring
    rw [hstep, sum_comm]
    simp_rw [← mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, ← mul_sum]
  rw [h1]
  simp_rw [torusChar_orthog]
  unfold uInner
  push_cast
  congr 1
  refine sum_congr rfl fun p _ => ?_
  symm
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [hqp]
  · intro hp; exact absurd (mem_univ p) hp

private lemma torus_parseval (m : ℕ) (v : Torus m → ℝ) :
    uInner v v = ∑ a : Torus m, ‖torusFourier m v a‖ ^ 2 := by
  have h := congrArg Complex.re (torus_plancherel m v v)
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma torusFourier_T1Pos (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggT1Pos m) v) a = torusFourier m v (a.1, a.2 - 2 * a.1) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Equiv.sum_comp (mggT1Pos m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 2
  unfold torusChar mggT1Pos
  simp only [Equiv.coe_fn_symm_mk]
  congr 1; ring

private lemma torusFourier_T1Neg (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggT1Neg m) v) a = torusFourier m v (a.1, a.2 + 2 * a.1) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Equiv.sum_comp (mggT1Neg m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 2
  unfold torusChar mggT1Neg mggT1Pos
  simp only [Equiv.symm_symm, Equiv.coe_fn_mk]
  congr 1; ring

private lemma torusFourier_T2Pos (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggT2Pos m) v) a =
      eChar1 (2 ^ m) a.1 * torusFourier m v (a.1, a.2 - 2 * a.1) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_left_comm (eChar1 (2 ^ m) a.1) ((Fintype.card (Torus m) : ℂ)⁻¹)]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (mggT2Pos m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [mul_left_comm (eChar1 (2 ^ m) a.1) (v p : ℂ)]
  congr 1
  unfold torusChar mggT2Pos
  simp only [Equiv.coe_fn_symm_mk]
  rw [← eChar1_neg, ← eChar1_neg, ← eChar1_add]
  congr 1; ring

private lemma torusFourier_T2Neg (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggT2Neg m) v) a =
      eChar1 (2 ^ m) (-a.1) * torusFourier m v (a.1, a.2 + 2 * a.1) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_left_comm (eChar1 (2 ^ m) (-a.1)) ((Fintype.card (Torus m) : ℂ)⁻¹)]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (mggT2Neg m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [mul_left_comm (eChar1 (2 ^ m) (-a.1)) (v p : ℂ)]
  congr 1
  unfold torusChar mggT2Neg mggT2Pos
  simp only [Equiv.symm_symm, Equiv.coe_fn_mk]
  rw [← eChar1_neg, ← eChar1_neg, ← eChar1_add]
  congr 1; ring

private lemma torusFourier_S1Pos (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggS1Pos m) v) a = torusFourier m v (a.1 - 2 * a.2, a.2) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Equiv.sum_comp (mggS1Pos m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 2
  unfold torusChar mggS1Pos
  simp only [Equiv.coe_fn_symm_mk]
  congr 1; ring

private lemma torusFourier_S1Neg (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggS1Neg m) v) a = torusFourier m v (a.1 + 2 * a.2, a.2) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [← Equiv.sum_comp (mggS1Neg m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 2
  unfold torusChar mggS1Neg mggS1Pos
  simp only [Equiv.symm_symm, Equiv.coe_fn_mk]
  congr 1; ring

private lemma torusFourier_S2Pos (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggS2Pos m) v) a =
      eChar1 (2 ^ m) a.2 * torusFourier m v (a.1 - 2 * a.2, a.2) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_left_comm (eChar1 (2 ^ m) a.2) ((Fintype.card (Torus m) : ℂ)⁻¹)]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (mggS2Pos m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [mul_left_comm (eChar1 (2 ^ m) a.2) (v p : ℂ)]
  congr 1
  unfold torusChar mggS2Pos
  simp only [Equiv.coe_fn_symm_mk]
  rw [← eChar1_neg, ← eChar1_neg, ← eChar1_add]
  congr 1; ring

private lemma torusFourier_S2Neg (m : ℕ) (v : Torus m → ℝ) (a : Torus m) :
    torusFourier m (permOp (mggS2Neg m) v) a =
      eChar1 (2 ^ m) (-a.2) * torusFourier m v (a.1 + 2 * a.2, a.2) := by
  unfold torusFourier permOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_left_comm (eChar1 (2 ^ m) (-a.2)) ((Fintype.card (Torus m) : ℂ)⁻¹)]
  congr 1
  rw [mul_sum, ← Equiv.sum_comp (mggS2Neg m).symm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Equiv.apply_symm_apply]
  rw [mul_left_comm (eChar1 (2 ^ m) (-a.2)) (v p : ℂ)]
  congr 1
  unfold torusChar mggS2Neg mggS2Pos
  simp only [Equiv.symm_symm, Equiv.coe_fn_mk]
  rw [← eChar1_neg, ← eChar1_neg, ← eChar1_add]
  congr 1; ring

/-! ### Section 4: Signed Distance, Cosine Factor, and Jimbo–Maruoka Potential Bound -/

/-- Signed representative of `a : ZMod n` in `(-n/2, n/2]`. -/
def srep {n : ℕ} (a : ZMod n) : ℤ :=
  if 2 * a.val ≤ n then (a.val : ℤ) else (a.val : ℤ) - (n : ℤ)

/-- Distance to `0` on `ZMod n`: `zabs a ∈ [0, n/2]`. -/
def zabs {n : ℕ} (a : ZMod n) : ℕ :=
  (srep a).natAbs

private lemma intCast_srep {n : ℕ} [NeZero n] (a : ZMod n) :
    ((srep a : ℤ) : ZMod n) = a := by
  unfold srep
  split_ifs
  · simp
  · simp

private lemma two_mul_zabs_le {n : ℕ} [NeZero n] (a : ZMod n) :
    2 * zabs a ≤ n := by
  unfold zabs srep
  have hlt : a.val < n := ZMod.val_lt a
  split_ifs with h
  · simp only [Int.natAbs_natCast]; exact h
  · have : ((a.val : ℤ) - (n : ℤ)).natAbs = n - a.val := by omega
    rw [this]; omega

private lemma zabs_eq_zero_iff {n : ℕ} [NeZero n] (a : ZMod n) :
    zabs a = 0 ↔ a = 0 := by
  unfold zabs srep
  have hlt : a.val < n := ZMod.val_lt a
  split_ifs with h
  · simp only [Int.natAbs_natCast, ZMod.val_eq_zero]
  · constructor
    · intro hz; omega
    · intro ha; subst ha; simp at h

private lemma zabs_neg {n : ℕ} [NeZero n] (a : ZMod n) :
    zabs (-a) = zabs a := by
  by_cases ha : a = 0
  · subst ha; simp
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha ((ZMod.val_eq_zero a).mp hv))
  have hlt : a.val < n := ZMod.val_lt a
  have hneg_ne : -a ≠ 0 := neg_ne_zero.mpr ha
  have hneg_pos : 0 < (-a).val := Nat.pos_of_ne_zero (fun hv => hneg_ne ((ZMod.val_eq_zero (-a)).mp hv))
  have hneg_lt : (-a).val < n := ZMod.val_lt (-a)
  have hsum_mod : (a.val + (-a).val) % n = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
  have hq1 : q = 1 := by nlinarith
  subst hq1
  have hneg : (-a).val = n - a.val := by omega
  unfold zabs srep
  rw [hneg]
  split_ifs with h1 h2 h2
  · simp only [Int.natAbs_natCast]; omega
  · simp only [Int.natAbs_natCast]; omega
  · simp only [Int.natAbs_natCast]; omega
  · omega

private lemma zabs_intCast_of_abs_le {n : ℕ} [NeZero n] (k : ℤ) (hk : 2 * k.natAbs ≤ n) :
    zabs (k : ZMod n) = k.natAbs := by
  have hn : 0 < n := NeZero.pos n
  rcases le_total 0 k with hk0 | hk0
  · lift k to ℕ using hk0
    have hlt : k < n := by omega
    have hval : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hlt
    unfold zabs srep
    simp only [Int.cast_natCast, hval]
    split_ifs with h
    · simp only [Int.natAbs_natCast]
    · omega
  · have hpos : 0 ≤ -k := by omega
    rw [← zabs_neg, ← Int.cast_neg]
    lift (-k) to ℕ using hpos with j hj
    have hkabs : k.natAbs = j := by omega
    have hlt : j < n := by omega
    have hval : ((j : ZMod n)).val = j := ZMod.val_natCast_of_lt hlt
    unfold zabs srep
    simp only [Int.cast_natCast, hval, hkabs]
    split_ifs with h
    · simp only [Int.natAbs_natCast]
    · omega

private lemma zabs_gt_of_int {n : ℕ} [NeZero n] (k : ℤ) (d : ℕ)
    (h1 : d < k.natAbs) (h2 : k.natAbs < n - d) :
    d < zabs (k : ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  rcases le_total 0 k with hk0 | hk0
  · lift k to ℕ using hk0
    have hlt : k < n := by omega
    have hval : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hlt
    unfold zabs srep
    simp only [Int.cast_natCast, hval]
    split_ifs with h
    · simp only [Int.natAbs_natCast]; omega
    · omega
  · have hpos : 0 ≤ -k := by omega
    rw [← zabs_neg, ← Int.cast_neg]
    lift (-k) to ℕ using hpos with j hj
    have hlt : j < n := by omega
    have hval : ((j : ZMod n)).val = j := ZMod.val_natCast_of_lt hlt
    unfold zabs srep
    simp only [Int.cast_natCast, hval]
    split_ifs with h
    · simp only [Int.natAbs_natCast]; omega
    · omega

/-- Cosine factor `c(a) = cos(π * zabs a / n)`. -/
def cosFactor (n : ℕ) (a : ZMod n) : ℝ :=
  Real.cos (Real.pi * (zabs a : ℝ) / (n : ℝ))

private lemma cosFactor_nonneg {n : ℕ} [NeZero n] (a : ZMod n) :
    0 ≤ cosFactor n a := by
  unfold cosFactor
  apply Real.cos_nonneg_of_mem_Icc
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hle : 2 * (zabs a : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_mul_zabs_le a
  constructor
  · have : (0 : ℝ) ≤ Real.pi * (zabs a : ℝ) / (n : ℝ) := by positivity
    linarith [Real.pi_pos]
  · rw [div_le_iff₀ hn]
    nlinarith [Real.pi_pos]

private lemma cosFactor_le_one (n : ℕ) (a : ZMod n) :
    cosFactor n a ≤ 1 :=
  Real.cos_le_one _

private lemma cosFactor_le_sqrt2_div_two {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : n ≤ 4 * zabs a) :
    cosFactor n a ≤ Real.sqrt 2 / 2 := by
  unfold cosFactor
  rw [← Real.cos_pi_div_four]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hle : 2 * (zabs a : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_mul_zabs_le a
    rw [div_le_iff₀ hn]
    nlinarith [Real.pi_pos]
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hge : (n : ℝ) ≤ 4 * (zabs a : ℝ) := by exact_mod_cast ha
    rw [div_le_div_iff₀ (by norm_num) hn]
    nlinarith [Real.pi_pos]

private lemma norm_one_add_eChar1 {n : ℕ} [NeZero n] (a : ZMod n) :
    ‖1 + eChar1 n a‖ = 2 * cosFactor n a := by
  set θ : ℝ := 2 * Real.pi * (a.val : ℝ) / (n : ℝ)
  have h1 : 1 + eChar1 n a = ((1 + Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    unfold eChar1
    have harg : 2 * Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    push_cast; ring
  have hsq : ‖1 + eChar1 n a‖ ^ 2 = (2 * Real.cos (θ / 2)) ^ 2 := by
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at this
      exact this
    have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith
  have habs : ‖1 + eChar1 n a‖ = 2 * |Real.cos (θ / 2)| := by
    have h2 : ‖1 + eChar1 n a‖ = |2 * Real.cos (θ / 2)| := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  congr 1
  have hhalf : θ / 2 = Real.pi * (a.val : ℝ) / (n : ℝ) := by simp only [θ]; ring
  rw [hhalf]
  unfold cosFactor zabs srep
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hlt : a.val < n := ZMod.val_lt a
  split_ifs with h
  · simp only [Int.natAbs_natCast]
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_mem_Icc
    have hle : 2 * (a.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    constructor
    · have : (0 : ℝ) ≤ Real.pi * (a.val : ℝ) / (n : ℝ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
  · have habs_eq : ((a.val : ℤ) - (n : ℤ)).natAbs = n - a.val := by omega
    rw [habs_eq, Nat.cast_sub hlt.le]
    have hpi : Real.pi * ((n : ℝ) - (a.val : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (a.val : ℝ) / (n : ℝ) := by
      field_simp [hn.ne']
    rw [hpi, Real.cos_pi_sub]
    apply abs_of_nonpos
    have hgt : (n : ℝ) < 2 * (a.val : ℝ) := by exact_mod_cast (not_le.mp h)
    have hlt' : (a.val : ℝ) < n := Nat.cast_lt.mpr hlt
    have h1 : Real.pi / 2 ≤ Real.pi * (a.val : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hn]; nlinarith [Real.pi_pos]
    have h2 : Real.pi * (a.val : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn]; nlinarith [Real.pi_pos]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)

/-- Fourier quadratic-form bound for the 8-move MGG averaging operator. -/
private lemma abs_uInner_mggAffine_le_fourier (m : ℕ) (v : Torus m → ℝ) :
    |uInner v (avgPermOp (mggAffineMoves m) v)| ≤
      (1 / 2 : ℝ) * ∑ a : Torus m,
        (cosFactor (2 ^ m) a.1 * ‖torusFourier m v a‖ * ‖torusFourier m v (a.1, a.2 - 2 * a.1)‖ +
          cosFactor (2 ^ m) a.2 * ‖torusFourier m v a‖ * ‖torusFourier m v (a.1 - 2 * a.2, a.2)‖) := by
  let f := torusFourier m v
  have hT : ∀ (u₁ u₂ : Torus m → ℝ),
      torusFourier m (u₁ + u₂) = torusFourier m u₁ + torusFourier m u₂ := by
    intro u₁ u₂; ext a; unfold torusFourier
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, mul_add]
  have hS : ∀ (c : ℝ) (u : Torus m → ℝ),
      torusFourier m (c • u) = (c : ℂ) • torusFourier m u := by
    intro c u; ext a; unfold torusFourier
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← mul_sum]
    ring
  -- Express avgPermOp (mggAffineMoves m) v in Fourier coordinates via torus_plancherel.
  have hpl :
      (uInner v (avgPermOp (mggAffineMoves m) v) : ℂ) =
        (8 : ℂ)⁻¹ * ∑ a : Torus m,
          (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.2) * f (a.1 - 2 * a.2, a.2)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.2)) * f (a.1 + 2 * a.2, a.2))) := by
    rw [torus_plancherel m v (avgPermOp (mggAffineMoves m) v)]
    have hfour : ∀ a : Torus m,
        torusFourier m (avgPermOp (mggAffineMoves m) v) a =
          (8 : ℂ)⁻¹ * ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1) +
            (1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1) +
            (1 + eChar1 (2 ^ m) a.2) * f (a.1 - 2 * a.2, a.2) +
            (1 + eChar1 (2 ^ m) (-a.2)) * f (a.1 + 2 * a.2, a.2)) := by
      intro a
      have heq : avgPermOp (mggAffineMoves m) v =
          (8 : ℝ)⁻¹ • (permOp (mggT1Pos m) v + permOp (mggT2Pos m) v +
            permOp (mggT1Neg m) v + permOp (mggT2Neg m) v +
            permOp (mggS1Pos m) v + permOp (mggS2Pos m) v +
            permOp (mggS1Neg m) v + permOp (mggS2Neg m) v) := by
        ext p; exact avgPermOp_mggAffineMoves_apply m v p
      rw [heq, hS]
      simp only [hT, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_inv,
        Complex.ofReal_ofNat]
      rw [torusFourier_T1Pos, torusFourier_T2Pos, torusFourier_T1Neg, torusFourier_T2Neg,
        torusFourier_S1Pos, torusFourier_S2Pos, torusFourier_S1Neg, torusFourier_S2Neg]
      ring
    simp_rw [hfour, map_mul, map_inv₀, Complex.conj_ofNat, map_add, mul_add]
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [f, map_mul, map_add, map_one]
    ring
  have hnorm_le :
      |uInner v (avgPermOp (mggAffineMoves m) v)| =
        ‖(uInner v (avgPermOp (mggAffineMoves m) v) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_le, hpl, norm_mul, norm_inv, Complex.norm_ofNat]
  have htri :
      ‖∑ a : Torus m,
          (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.2) * f (a.1 - 2 * a.2, a.2)) +
           f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.2)) * f (a.1 + 2 * a.2, a.2)))‖ ≤
        ∑ a : Torus m,
          (2 * cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ +
           2 * cosFactor (2 ^ m) (-a.1) * ‖f a‖ * ‖f (a.1, a.2 + 2 * a.1)‖ +
           2 * cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖ +
           2 * cosFactor (2 ^ m) (-a.2) * ‖f a‖ * ‖f (a.1 + 2 * a.2, a.2)‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    have hterm : ∀ (c : ZMod (2 ^ m)) (q : Torus m),
        ‖f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) c) * f q)‖ =
          2 * cosFactor (2 ^ m) c * ‖f a‖ * ‖f q‖ := by
      intro c q
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_one_add_eChar1]
      ring
    have hna1 := norm_add_le
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1)) +
        f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1)) +
        f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.2) * f (a.1 - 2 * a.2, a.2)))
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.2)) * f (a.1 + 2 * a.2, a.2)))
    have hna2 := norm_add_le
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1)) +
        f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1)))
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.2) * f (a.1 - 2 * a.2, a.2)))
    have hna3 := norm_add_le
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) a.1) * f (a.1, a.2 - 2 * a.1)))
      (f a * starRingEnd ℂ ((1 + eChar1 (2 ^ m) (-a.1)) * f (a.1, a.2 + 2 * a.1)))
    linarith [hterm a.1 (a.1, a.2 - 2 * a.1), hterm (-a.1) (a.1, a.2 + 2 * a.1),
      hterm a.2 (a.1 - 2 * a.2, a.2), hterm (-a.2) (a.1 + 2 * a.2, a.2)]
  -- Reindex the `+ 2*a.1` and `+ 2*a.2` sums to match `- 2*a.1` and `- 2*a.2`.
  have hcos_neg : ∀ x : ZMod (2 ^ m), cosFactor (2 ^ m) (-x) = cosFactor (2 ^ m) x := by
    intro x; unfold cosFactor; rw [zabs_neg]
  have hreindexT :
      ∑ a : Torus m, 2 * cosFactor (2 ^ m) (-a.1) * ‖f a‖ * ‖f (a.1, a.2 + 2 * a.1)‖ =
        ∑ a : Torus m, 2 * cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ := by
    rw [← Equiv.sum_comp (mggS1Neg m)]
    refine sum_congr rfl fun a _ => ?_
    unfold mggS1Neg mggS1Pos
    simp only [Equiv.coe_fn_symm_mk, hcos_neg]
    have h2 : a.2 - 2 * a.1 + 2 * a.1 = a.2 := by ring
    rw [h2]
    ring
  have hreindexS :
      ∑ a : Torus m, 2 * cosFactor (2 ^ m) (-a.2) * ‖f a‖ * ‖f (a.1 + 2 * a.2, a.2)‖ =
        ∑ a : Torus m, 2 * cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖ := by
    rw [← Equiv.sum_comp (mggT1Neg m)]
    refine sum_congr rfl fun a _ => ?_
    unfold mggT1Neg mggT1Pos
    simp only [Equiv.coe_fn_symm_mk, hcos_neg]
    have h2 : a.1 - 2 * a.2 + 2 * a.2 = a.1 := by ring
    rw [h2]
    ring
  calc
    (8 : ℝ)⁻¹ * ‖∑ a : Torus m, _‖
        ≤ (8 : ℝ)⁻¹ * ∑ a : Torus m,
            (2 * cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ +
             2 * cosFactor (2 ^ m) (-a.1) * ‖f a‖ * ‖f (a.1, a.2 + 2 * a.1)‖ +
             2 * cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖ +
             2 * cosFactor (2 ^ m) (-a.2) * ‖f a‖ * ‖f (a.1 + 2 * a.2, a.2)‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / 2 : ℝ) * ∑ a : Torus m,
          (cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ +
            cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖) := by
          simp_rw [sum_add_distrib]
          rw [hreindexT, hreindexS]
          have h2T : ∑ a : Torus m, 2 * cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ =
              2 * ∑ a : Torus m, cosFactor (2 ^ m) a.1 * ‖f a‖ * ‖f (a.1, a.2 - 2 * a.1)‖ := by
            rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
          have h2S : ∑ a : Torus m, 2 * cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖ =
              2 * ∑ a : Torus m, cosFactor (2 ^ m) a.2 * ‖f a‖ * ‖f (a.1 - 2 * a.2, a.2)‖ := by
            rw [mul_sum]; refine sum_congr rfl fun a _ => by ring
          rw [h2T, h2S]
          ring

/-- Clamped diamond potential `min (4 * max (zabs a) (zabs b)) (2 ^ m)` on `Torus m`. -/
def mggPot (m : ℕ) (p : Torus m) : ℕ :=
  min (4 * max (zabs p.1) (zabs p.2)) (2 ^ m)

/-- Asymmetric AM-GM edge weight `w(p, q)` with `w(p, q) * w(q, p) = 1`. -/
def mggEdgeWeight (m : ℕ) (p q : Torus m) : ℝ :=
  if mggPot m p < mggPot m q then (Real.sqrt 2)⁻¹
  else if mggPot m q < mggPot m p then Real.sqrt 2
  else 1

private lemma mggEdgeWeight_pos (m : ℕ) (p q : Torus m) :
    0 < mggEdgeWeight m p q := by
  unfold mggEdgeWeight
  split_ifs <;> positivity

private lemma mggEdgeWeight_of_lt (m : ℕ) {p q : Torus m} (h : mggPot m p < mggPot m q) :
    mggEdgeWeight m p q = (Real.sqrt 2)⁻¹ := by
  unfold mggEdgeWeight; simp only [h, ↓reduceIte]

private lemma mggEdgeWeight_of_gt (m : ℕ) {p q : Torus m} (h : mggPot m q < mggPot m p) :
    mggEdgeWeight m p q = Real.sqrt 2 := by
  unfold mggEdgeWeight
  have h1 : ¬ mggPot m p < mggPot m q := by omega
  simp only [h1, h, ↓reduceIte]

private lemma mggEdgeWeight_of_eq (m : ℕ) {p q : Torus m} (h : mggPot m p = mggPot m q) :
    mggEdgeWeight m p q = 1 := by
  unfold mggEdgeWeight
  have h1 : ¬ mggPot m p < mggPot m q := by omega
  have h2 : ¬ mggPot m q < mggPot m p := by omega
  simp only [h1, h2, ↓reduceIte]

private lemma mggEdgeWeight_mul_symm (m : ℕ) (p q : Torus m) :
    mggEdgeWeight m p q * mggEdgeWeight m q p = 1 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rcases lt_trichotomy (mggPot m p) (mggPot m q) with h | h | h
  · rw [mggEdgeWeight_of_lt m h, mggEdgeWeight_of_gt m h]; exact inv_mul_cancel₀ hne
  · rw [mggEdgeWeight_of_eq m h, mggEdgeWeight_of_eq m h.symm]; norm_num
  · rw [mggEdgeWeight_of_gt m h, mggEdgeWeight_of_lt m h]; exact mul_inv_cancel₀ hne

private lemma weighted_am_gm {w x y : ℝ} (hw : 0 < w) :
    x * y ≤ (1 / 2 : ℝ) * (w * x ^ 2 + w⁻¹ * y ^ 2) := by
  have hsq : 0 ≤ (Real.sqrt w * x - (Real.sqrt w)⁻¹ * y) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  have h2 : ((Real.sqrt w)⁻¹) ^ 2 = w⁻¹ := by rw [inv_pow, h1]
  have h3 : Real.sqrt w * (Real.sqrt w)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hw).ne'
  have hexp :
      (Real.sqrt w * x - (Real.sqrt w)⁻¹ * y) ^ 2 = w * x ^ 2 - 2 * (x * y) + w⁻¹ * y ^ 2 := by
    calc
      (Real.sqrt w * x - (Real.sqrt w)⁻¹ * y) ^ 2
          = Real.sqrt w ^ 2 * x ^ 2 - 2 * (Real.sqrt w * (Real.sqrt w)⁻¹) * (x * y) +
              ((Real.sqrt w)⁻¹) ^ 2 * y ^ 2 := by ring
      _ = w * x ^ 2 - 2 * (x * y) + w⁻¹ * y ^ 2 := by rw [h1, h2, h3]; ring
  linarith

/-- Elementary trigonometric identity for Subcase B2:
`2 * cos(3π/4 - 2θ) + 2 * √2 * cos(θ) ≤ 5 * √2 / 2` for all `θ : ℝ`. -/
private lemma trig_subcase_bound (θ : ℝ) :
    2 * Real.cos (3 * Real.pi / 4 - 2 * θ) + 2 * Real.sqrt 2 * Real.cos θ ≤
      5 * Real.sqrt 2 / 2 := by
  have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h1 : Real.cos (3 * Real.pi / 4 - 2 * θ) =
      (Real.sqrt 2 / 2) * (Real.sin (2 * θ) - Real.cos (2 * θ)) := by
    rw [Real.cos_sub, hcos3, hsin3]; ring
  rw [h1, Real.sin_two_mul, Real.cos_two_mul]
  set s := Real.sin θ
  set t := Real.cos θ
  have hst : s ^ 2 + t ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2st : 2 * s * t ≤ 1 := by nlinarith [sq_nonneg (s - t)]
  have hquad : 2 * s * t - (2 * t ^ 2 - 1) + 2 * t ≤ 5 / 2 := by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Key modular arithmetic lemma for `0 < zabs a < zabs b` and `4 * zabs b < n`:
one of `b - 2a, b + 2a` has `zabs < zabs b` and the other has `zabs > zabs b`,
and both `a - 2b, a + 2b` have `zabs > zabs b`. -/
private lemma zabs_neighbors_lt {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha0 : 0 < zabs a) (hab : zabs a < zabs b) (hb : 4 * zabs b < n) :
    ((zabs (b - 2 * a) < zabs b ∧ zabs b < zabs (b + 2 * a)) ∨
      (zabs (b + 2 * a) < zabs b ∧ zabs b < zabs (b - 2 * a))) ∧
    zabs b < zabs (a - 2 * b) ∧ zabs b < zabs (a + 2 * b) := by
  set x : ℤ := srep a
  set y : ℤ := srep b
  have hx_cast : (x : ZMod n) = a := intCast_srep a
  have hy_cast : (y : ZMod n) = b := intCast_srep b
  have hx_abs : x.natAbs = zabs a := rfl
  have hy_abs : y.natAbs = zabs b := rfl
  have hsub : b - 2 * a = ((y - 2 * x : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  have hadd : b + 2 * a = ((y + 2 * x : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  have hSsub : a - 2 * b = ((x - 2 * y : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  have hSadd : a + 2 * b = ((x + 2 * y : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  refine ⟨?_, ?_, ?_⟩
  · -- Compare signs of x and y
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · left
      rw [hsub, hadd]
      constructor
      · rw [zabs_intCast_of_abs_le _ (by omega)]; omega
      · exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)
    · right
      rw [hsub, hadd]
      constructor
      · rw [zabs_intCast_of_abs_le _ (by omega)]; omega
      · exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)
    · right
      rw [hsub, hadd]
      constructor
      · rw [zabs_intCast_of_abs_le _ (by omega)]; omega
      · exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)
    · left
      rw [hsub, hadd]
      constructor
      · rw [zabs_intCast_of_abs_le _ (by omega)]; omega
      · exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)
  · rw [hSsub]; exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)
  · rw [hSadd]; exact zabs_gt_of_int _ (zabs b) (by omega) (by omega)

/-- Key modular arithmetic lemma for `0 < zabs a = zabs b` and `4 * zabs b < n`. -/
private lemma zabs_neighbors_eq {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha0 : 0 < zabs a) (hab : zabs a = zabs b) (hb : 4 * zabs b < n) :
    ((zabs (b - 2 * a) = zabs b ∧ zabs b < zabs (b + 2 * a)) ∨
      (zabs (b + 2 * a) = zabs b ∧ zabs b < zabs (b - 2 * a))) := by
  set x : ℤ := srep a
  set y : ℤ := srep b
  have hx_cast : (x : ZMod n) = a := intCast_srep a
  have hy_cast : (y : ZMod n) = b := intCast_srep b
  have hx_abs : x.natAbs = zabs a := rfl
  have hy_abs : y.natAbs = zabs b := rfl
  have hsub : b - 2 * a = ((y - 2 * x : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  have hadd : b + 2 * a = ((y + 2 * x : ℤ) : ZMod n) := by
    push_cast; rw [hx_cast, hy_cast]
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · left; rw [hsub, hadd]
    exact ⟨by rw [zabs_intCast_of_abs_le _ (by omega)]; omega,
      zabs_gt_of_int _ (zabs b) (by omega) (by omega)⟩
  · right; rw [hsub, hadd]
    exact ⟨by rw [zabs_intCast_of_abs_le _ (by omega)]; omega,
      zabs_gt_of_int _ (zabs b) (by omega) (by omega)⟩
  · right; rw [hsub, hadd]
    exact ⟨by rw [zabs_intCast_of_abs_le _ (by omega)]; omega,
      zabs_gt_of_int _ (zabs b) (by omega) (by omega)⟩
  · left; rw [hsub, hadd]
    exact ⟨by rw [zabs_intCast_of_abs_le _ (by omega)]; omega,
      zabs_gt_of_int _ (zabs b) (by omega) (by omega)⟩

/-- Key modular arithmetic lemma for Subcase B2:
if `4 * zabs b ≥ n`, `4 * zabs a < n`, and BOTH `4 * zabs (b - 2a) < n` and
`4 * zabs (b + 2a) < n`, then `3 * n < 4 * zabs b + 8 * zabs a`. -/
private lemma zabs_both_inside_bound {n : ℕ} [NeZero n] (a b : ZMod n)
    (ha : 4 * zabs a < n) (hb : n ≤ 4 * zabs b)
    (h1 : 4 * zabs (b - 2 * a) < n) (h2 : 4 * zabs (b + 2 * a) < n) :
    3 * n < 4 * zabs b + 8 * zabs a := by
  set x : ℤ := srep a
  set y : ℤ := srep b
  have hx_cast : (x : ZMod n) = a := intCast_srep a
  have hy_cast : (y : ZMod n) = b := intCast_srep b
  have hx_abs : x.natAbs = zabs a := rfl
  have hy_abs : y.natAbs = zabs b := rfl
  have hy_le : 2 * zabs b ≤ n := two_mul_zabs_le b
  -- Choose the sign s ∈ {+1, -1} so that |y + 2*s*x| = zabs b + 2 * zabs a
  have hsum_small : 4 * zabs (((zabs b + 2 * zabs a : ℕ) : ZMod n)) < n := by
    have hsub : b - 2 * a = ((y - 2 * x : ℤ) : ZMod n) := by
      push_cast; rw [hx_cast, hy_cast]
    have hadd : b + 2 * a = ((y + 2 * x : ℤ) : ZMod n) := by
      push_cast; rw [hx_cast, hy_cast]
    rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
    · have hint : ((zabs b + 2 * zabs a : ℕ) : ℤ) = y + 2 * x := by omega
      have : ((zabs b + 2 * zabs a : ℕ) : ZMod n) = b + 2 * a := by
        rw [hadd, ← hint]; push_cast; rfl
      rwa [this]
    · have hint : ((zabs b + 2 * zabs a : ℕ) : ℤ) = -(y - 2 * x) := by omega
      have : ((zabs b + 2 * zabs a : ℕ) : ZMod n) = -(b - 2 * a) := by
        rw [hsub, ← Int.cast_neg, ← hint]; push_cast; rfl
      rw [this, zabs_neg]; exact h1
    · have hint : ((zabs b + 2 * zabs a : ℕ) : ℤ) = y - 2 * x := by omega
      have : ((zabs b + 2 * zabs a : ℕ) : ZMod n) = b - 2 * a := by
        rw [hsub, ← hint]; push_cast; rfl
      rwa [this]
    · have hint : ((zabs b + 2 * zabs a : ℕ) : ℤ) = -(y + 2 * x) := by omega
      have : ((zabs b + 2 * zabs a : ℕ) : ZMod n) = -(b + 2 * a) := by
        rw [hadd, ← Int.cast_neg, ← hint]; push_cast; rfl
      rw [this, zabs_neg]; exact h2
  set k : ℕ := zabs b + 2 * zabs a
  have hk_lt : k < n := by omega
  have hval : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hk_lt
  unfold zabs srep at hsum_small
  rw [hval] at hsum_small
  split_ifs at hsum_small with hle <;> try simp only [Int.natAbs_natCast] at hsum_small
  all_goals omega

/-- Vertex-wise weight bound: for every nonzero frequency `p = (a, b) ≠ (0, 0)`,
the weighted degree is at most `1 + 2 * √2`. -/
private lemma mgg_vertex_bound (m : ℕ) (p : Torus m) (hp : p ≠ (0, 0)) :
    cosFactor (2 ^ m) p.1 *
        (mggEdgeWeight m p (p.1, p.2 - 2 * p.1) + mggEdgeWeight m p (p.1, p.2 + 2 * p.1)) +
      cosFactor (2 ^ m) p.2 *
        (mggEdgeWeight m p (p.1 - 2 * p.2, p.2) + mggEdgeWeight m p (p.1 + 2 * p.2, p.2)) ≤
      1 + 2 * Real.sqrt 2 := by
  set n := 2 ^ m
  set a := p.1
  set b := p.2
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hsq2_pos.ne']; rw [Real.sq_sqrt (by norm_num)]
  have hca_nn : 0 ≤ cosFactor n a := cosFactor_nonneg a
  have hcb_nn : 0 ≤ cosFactor n b := cosFactor_nonneg b
  have hca_le1 : cosFactor n a ≤ 1 := cosFactor_le_one n a
  have hcb_le1 : cosFactor n b ≤ 1 := cosFactor_le_one n b
  -- Helper for evaluating mggEdgeWeight from mggPot comparisons
  have hw_lt : ∀ q : Torus m, mggPot m p < mggPot m q → mggEdgeWeight m p q = (Real.sqrt 2)⁻¹ := by
    intro q h; simp [mggEdgeWeight, h]
  have hw_gt : ∀ q : Torus m, mggPot m q < mggPot m p → mggEdgeWeight m p q = Real.sqrt 2 := by
    intro q h
    have hnot : ¬ mggPot m p < mggPot m q := by omega
    simp [mggEdgeWeight, hnot, h]
  have hw_eq : ∀ q : Torus m, mggPot m p = mggPot m q → mggEdgeWeight m p q = 1 := by
    intro q h
    have h1 : ¬ mggPot m p < mggPot m q := by omega
    have h2 : ¬ mggPot m q < mggPot m p := by omega
    simp [mggEdgeWeight, h1, h2]
  -- Core asymmetric handler when zabs a ≤ zabs b
  have hmain : ∀ (x y : ZMod n), (x, y) ≠ (0, 0) → zabs x ≤ zabs y →
      cosFactor n x *
          (mggEdgeWeight m (x, y) (x, y - 2 * x) + mggEdgeWeight m (x, y) (x, y + 2 * x)) +
        cosFactor n y *
          (mggEdgeWeight m (x, y) (x - 2 * y, y) + mggEdgeWeight m (x, y) (x + 2 * y, y)) ≤
        1 + 2 * Real.sqrt 2 := by
    intro x y hxy hle
    have hcx_nn : 0 ≤ cosFactor n x := cosFactor_nonneg x
    have hcy_nn : 0 ≤ cosFactor n y := cosFactor_nonneg y
    have hcx_le1 : cosFactor n x ≤ 1 := cosFactor_le_one n x
    have hcy_le1 : cosFactor n y ≤ 1 := cosFactor_le_one n y
    have hy0 : 0 < zabs y := by
      by_contra h0
      have hzy : zabs y = 0 := by omega
      have hzx : zabs x = 0 := by omega
      exact hxy (Prod.ext ((zabs_eq_zero_iff x).mp hzx) ((zabs_eq_zero_iff y).mp hzy))
    by_cases hbig : n ≤ 4 * zabs y
    · -- Case B: outside diamond, 4 * zabs y ≥ n, so mggPot (x, y) = n
      have hcy_sq2 : cosFactor n y ≤ Real.sqrt 2 / 2 := cosFactor_le_sqrt2_div_two hbig
      have hpot_xy : mggPot m (x, y) = n := by
        unfold mggPot; simp only; omega
      have hpot_S1 : mggPot m (x - 2 * y, y) = n := by
        unfold mggPot; simp only; omega
      have hpot_S2 : mggPot m (x + 2 * y, y) = n := by
        unfold mggPot; simp only; omega
      have hwS1 : mggEdgeWeight m (x, y) (x - 2 * y, y) = 1 :=
        mggEdgeWeight_of_eq m (by omega)
      have hwS2 : mggEdgeWeight m (x, y) (x + 2 * y, y) = 1 :=
        mggEdgeWeight_of_eq m (by omega)
      rw [hwS1, hwS2]
      by_cases hxbig : n ≤ 4 * zabs x
      · -- Subcase B1: 4 * zabs x ≥ n as well
        have hcx_sq2 : cosFactor n x ≤ Real.sqrt 2 / 2 := cosFactor_le_sqrt2_div_two hxbig
        have hpot_T1 : mggPot m (x, y - 2 * x) = n := by unfold mggPot; simp only; omega
        have hpot_T2 : mggPot m (x, y + 2 * x) = n := by unfold mggPot; simp only; omega
        have hwT1 : mggEdgeWeight m (x, y) (x, y - 2 * x) = 1 :=
          mggEdgeWeight_of_eq m (by omega)
        have hwT2 : mggEdgeWeight m (x, y) (x, y + 2 * x) = 1 :=
          mggEdgeWeight_of_eq m (by omega)
        rw [hwT1, hwT2]
        nlinarith
      · -- Subcase B2: 4 * zabs x < n
        push Not at hxbig
        by_cases hT1 : 4 * zabs (y - 2 * x) < n <;> by_cases hT2 : 4 * zabs (y + 2 * x) < n
        · -- Both T-neighbors are inside D
          have hpot_T1 : mggPot m (x, y - 2 * x) < n := by unfold mggPot; simp only; omega
          have hpot_T2 : mggPot m (x, y + 2 * x) < n := by unfold mggPot; simp only; omega
          have hwT1 : mggEdgeWeight m (x, y) (x, y - 2 * x) = Real.sqrt 2 :=
            mggEdgeWeight_of_gt m (by omega)
          have hwT2 : mggEdgeWeight m (x, y) (x, y + 2 * x) = Real.sqrt 2 :=
            mggEdgeWeight_of_gt m (by omega)
          rw [hwT1, hwT2]
          have h3n := zabs_both_inside_bound x y hxbig hbig hT1 hT2
          -- cos(π * zabs y / n) ≤ cos(3π/4 - 2 * π * zabs x / n)
          set θ : ℝ := Real.pi * (zabs x : ℝ) / (n : ℝ)
          set φ : ℝ := Real.pi * (zabs y : ℝ) / (n : ℝ)
          have hn_pos : (0 : ℝ) < n := by positivity
          have h3n_r : 3 * (n : ℝ) < 4 * (zabs y : ℝ) + 8 * (zabs x : ℝ) := by exact_mod_cast h3n
          have hangle : 3 * Real.pi / 4 - 2 * θ ≤ φ := by
            simp only [θ, φ]
            rw [sub_le_iff_le_add]
            have hdiv : 3 * Real.pi / 4 ≤
                Real.pi * (zabs y : ℝ) / (n : ℝ) + 2 * (Real.pi * (zabs x : ℝ) / (n : ℝ)) := by
              rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
              have hmul : 3 * Real.pi * (n : ℝ) ≤
                  4 * Real.pi * (zabs y : ℝ) + 8 * Real.pi * (zabs x : ℝ) := by
                nlinarith [Real.pi_pos]
              have hfac :
                  (Real.pi * (zabs y : ℝ) / (n : ℝ) + 2 * (Real.pi * (zabs x : ℝ) / (n : ℝ))) * 4 =
                    (4 * Real.pi * (zabs y : ℝ) + 8 * Real.pi * (zabs x : ℝ)) / (n : ℝ) := by
                field_simp [hn_pos.ne']; ring
              rw [hfac, le_div_iff₀ hn_pos]
              exact hmul
            exact hdiv
          have hθ_lt : θ < Real.pi / 4 := by
            simp only [θ]
            rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
            have : 4 * (zabs x : ℝ) < (n : ℝ) := by exact_mod_cast hxbig
            nlinarith [Real.pi_pos]
          have hφ_le : φ ≤ Real.pi := by
            simp only [φ]
            rw [div_le_iff₀ hn_pos]
            have : 2 * (zabs y : ℝ) ≤ (n : ℝ) := by exact_mod_cast two_mul_zabs_le y
            nlinarith [Real.pi_pos]
          have hcos_le : cosFactor n y ≤ Real.cos (3 * Real.pi / 4 - 2 * θ) := by
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hφ_le hangle
          have htrig := trig_subcase_bound θ
          change cosFactor n x * (Real.sqrt 2 + Real.sqrt 2) + cosFactor n y * (1 + 1) ≤ _
          have hcx_eq : cosFactor n x = Real.cos θ := rfl
          nlinarith
        · -- Only y - 2x is inside D
          have hpot_T1 : mggPot m (x, y - 2 * x) < n := by unfold mggPot; simp only; omega
          have hpot_T2 : mggPot m (x, y + 2 * x) = n := by unfold mggPot; simp only; omega
          have hwT1 : mggEdgeWeight m (x, y) (x, y - 2 * x) = Real.sqrt 2 :=
            mggEdgeWeight_of_gt m (by omega)
          have hwT2 : mggEdgeWeight m (x, y) (x, y + 2 * x) = 1 :=
            mggEdgeWeight_of_eq m (by omega)
          rw [hwT1, hwT2]
          nlinarith
        · -- Only y + 2x is inside D
          have hpot_T1 : mggPot m (x, y - 2 * x) = n := by unfold mggPot; simp only; omega
          have hpot_T2 : mggPot m (x, y + 2 * x) < n := by unfold mggPot; simp only; omega
          have hwT1 : mggEdgeWeight m (x, y) (x, y - 2 * x) = 1 :=
            mggEdgeWeight_of_eq m (by omega)
          have hwT2 : mggEdgeWeight m (x, y) (x, y + 2 * x) = Real.sqrt 2 :=
            mggEdgeWeight_of_gt m (by omega)
          rw [hwT1, hwT2]
          nlinarith
        · -- Neither T-neighbor is inside D
          have hpot_T1 : mggPot m (x, y - 2 * x) = n := by unfold mggPot; simp only; omega
          have hpot_T2 : mggPot m (x, y + 2 * x) = n := by unfold mggPot; simp only; omega
          have hwT1 : mggEdgeWeight m (x, y) (x, y - 2 * x) = 1 :=
            mggEdgeWeight_of_eq m (by omega)
          have hwT2 : mggEdgeWeight m (x, y) (x, y + 2 * x) = 1 :=
            mggEdgeWeight_of_eq m (by omega)
          rw [hwT1, hwT2]
          nlinarith
    · -- Case A: inside diamond, 4 * zabs y < n
      push Not at hbig
      have hpot_xy : mggPot m (x, y) = 4 * zabs y := by unfold mggPot; simp only; omega
      by_cases hx0 : zabs x = 0
      · -- Subcase A1: x = 0
        have hx_eq : x = 0 := (zabs_eq_zero_iff x).mp hx0
        subst hx_eq
        have hT1 : (0, y - 2 * 0) = ((0 : ZMod n), y) := by simp
        have hT2 : (0, y + 2 * 0) = ((0 : ZMod n), y) := by simp
        rw [hT1, hT2]
        have hwT : mggEdgeWeight m (0, y) (0, y) = 1 := mggEdgeWeight_of_eq m rfl
        have h2y_gt : zabs y < zabs (2 * y) := by
          have hy_cast : ((srep y : ℤ) : ZMod n) = y := intCast_srep y
          have h2 : 2 * y = ((2 * srep y : ℤ) : ZMod n) := by push_cast; rw [hy_cast]
          have h2abs : (2 * srep y).natAbs = 2 * zabs y := by
            rw [Int.natAbs_mul]; rfl
          rw [h2]
          exact zabs_gt_of_int (2 * srep y) (zabs y) (by omega) (by omega)
        have hS1_gt : mggPot m (0, y) < mggPot m (0 - 2 * y, y) := by
          rw [zero_sub]
          unfold mggPot; simp only [zabs_neg]; omega
        have hS2_gt : mggPot m (0, y) < mggPot m (0 + 2 * y, y) := by
          rw [zero_add]
          unfold mggPot; simp only; omega
        rw [hwT, mggEdgeWeight_of_lt m hS1_gt, mggEdgeWeight_of_lt m hS2_gt, hinv_eq]
        nlinarith
      · -- x ≠ 0
        have hxpos : 0 < zabs x := Nat.pos_of_ne_zero hx0
        by_cases hlt : zabs x < zabs y
        · -- Subcase A2: 0 < zabs x < zabs y < n/4
          obtain ⟨hT, hS1, hS2⟩ := zabs_neighbors_lt x y hxpos hlt hbig
          have hpot_S1 : mggPot m (x, y) < mggPot m (x - 2 * y, y) := by
            unfold mggPot; simp only; omega
          have hpot_S2 : mggPot m (x, y) < mggPot m (x + 2 * y, y) := by
            unfold mggPot; simp only; omega
          rw [mggEdgeWeight_of_lt m hpot_S1, mggEdgeWeight_of_lt m hpot_S2]
          rcases hT with ⟨hT1, hT2⟩ | ⟨hT2, hT1⟩
          · have hpot_T1 : mggPot m (x, y - 2 * x) < mggPot m (x, y) := by
              unfold mggPot; simp only; omega
            have hpot_T2 : mggPot m (x, y) < mggPot m (x, y + 2 * x) := by
              unfold mggPot; simp only; omega
            rw [mggEdgeWeight_of_gt m hpot_T1, mggEdgeWeight_of_lt m hpot_T2, hinv_eq]
            nlinarith
          · have hpot_T2 : mggPot m (x, y + 2 * x) < mggPot m (x, y) := by
              unfold mggPot; simp only; omega
            have hpot_T1 : mggPot m (x, y) < mggPot m (x, y - 2 * x) := by
              unfold mggPot; simp only; omega
            rw [mggEdgeWeight_of_gt m hpot_T2, mggEdgeWeight_of_lt m hpot_T1, hinv_eq]
            nlinarith
        · -- Subcase A3: 0 < zabs x = zabs y < n/4
          have heq : zabs x = zabs y := by omega
          have hT := zabs_neighbors_eq x y hxpos heq hbig
          have hS := zabs_neighbors_eq y x hy0 heq.symm (by omega)
          have hT_sum :
              mggEdgeWeight m (x, y) (x, y - 2 * x) + mggEdgeWeight m (x, y) (x, y + 2 * x) =
                1 + (Real.sqrt 2)⁻¹ := by
            rcases hT with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hp1 : mggPot m (x, y) = mggPot m (x, y - 2 * x) := by
                unfold mggPot; simp only; omega
              have hp2 : mggPot m (x, y) < mggPot m (x, y + 2 * x) := by
                unfold mggPot; simp only; omega
              rw [mggEdgeWeight_of_eq m hp1, mggEdgeWeight_of_lt m hp2]
            · have hp2 : mggPot m (x, y) = mggPot m (x, y + 2 * x) := by
                unfold mggPot; simp only; omega
              have hp1 : mggPot m (x, y) < mggPot m (x, y - 2 * x) := by
                unfold mggPot; simp only; omega
              rw [mggEdgeWeight_of_lt m hp1, mggEdgeWeight_of_eq m hp2]; ring
          have hS_sum :
              mggEdgeWeight m (x, y) (x - 2 * y, y) + mggEdgeWeight m (x, y) (x + 2 * y, y) =
                1 + (Real.sqrt 2)⁻¹ := by
            rcases hS with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hp1 : mggPot m (x, y) = mggPot m (x - 2 * y, y) := by
                unfold mggPot; simp only; omega
              have hp2 : mggPot m (x, y) < mggPot m (x + 2 * y, y) := by
                unfold mggPot; simp only; omega
              rw [mggEdgeWeight_of_eq m hp1, mggEdgeWeight_of_lt m hp2]
            · have hp2 : mggPot m (x, y) = mggPot m (x + 2 * y, y) := by
                unfold mggPot; simp only; omega
              have hp1 : mggPot m (x, y) < mggPot m (x - 2 * y, y) := by
                unfold mggPot; simp only; omega
              rw [mggEdgeWeight_of_lt m hp1, mggEdgeWeight_of_eq m hp2]; ring
          rw [hT_sum, hS_sum, hinv_eq]
          nlinarith
  -- Apply hmain by symmetry between p.1 and p.2
  rcases le_total (zabs a) (zabs b) with hle | hle
  · exact hmain a b hp hle
  · have hswap : (b, a) ≠ (0, 0) := fun h =>
      hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hpot_swap : ∀ u v : ZMod n, mggPot m (u, v) = mggPot m (v, u) := by
      intro u v; unfold mggPot; simp [max_comm]
    have hw_swap : ∀ u₁ v₁ u₂ v₂ : ZMod n,
        mggEdgeWeight m (u₁, v₁) (u₂, v₂) = mggEdgeWeight m (v₁, u₁) (v₂, u₂) := by
      intro u₁ v₁ u₂ v₂; unfold mggEdgeWeight; rw [hpot_swap u₁ v₁, hpot_swap u₂ v₂]
    have h := hmain b a hswap hle
    rw [← hw_swap a b a (b - 2 * a), ← hw_swap a b a (b + 2 * a),
      ← hw_swap a b (a - 2 * b) b, ← hw_swap a b (a + 2 * b) b] at h
    linarith

/-- Quadratic-form spectral bound for the 8-move MGG operator on zero-mean functions. -/
private lemma mggAffine_quad_bound (m : ℕ) (v : Torus m → ℝ) (hmean : mean v = 0) :
    |uInner v (avgPermOp (mggAffineMoves m) v)| ≤
      ((1 + 2 * Real.sqrt 2) / 4) * uInner v v := by
  let g : Torus m → ℝ := fun p => ‖torusFourier m v p‖
  have hg0 : g (0, 0) = 0 := by
    simp only [g, torusFourier_zero, hmean, Complex.ofReal_zero, norm_zero]
  have h1 := abs_uInner_mggAffine_le_fourier m v
  have hT_amgm :
      ∑ p : Torus m, cosFactor (2 ^ m) p.1 * g p * g (p.1, p.2 - 2 * p.1) ≤
        (1 / 2 : ℝ) * ∑ p : Torus m,
          cosFactor (2 ^ m) p.1 *
            (mggEdgeWeight m p (p.1, p.2 - 2 * p.1) + mggEdgeWeight m p (p.1, p.2 + 2 * p.1)) *
            g p ^ 2 := by
    have hstep :
        ∑ p : Torus m, cosFactor (2 ^ m) p.1 * g p * g (p.1, p.2 - 2 * p.1) ≤
          (1 / 2 : ℝ) * ∑ p : Torus m,
            (cosFactor (2 ^ m) p.1 * mggEdgeWeight m p (p.1, p.2 - 2 * p.1) * g p ^ 2 +
             cosFactor (2 ^ m) p.1 * (mggEdgeWeight m p (p.1, p.2 - 2 * p.1))⁻¹ *
               g (p.1, p.2 - 2 * p.1) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have hgm := weighted_am_gm (x := g p) (y := g (p.1, p.2 - 2 * p.1))
        (mggEdgeWeight_pos m p (p.1, p.2 - 2 * p.1))
      have hmul := mul_le_mul_of_nonneg_left hgm (cosFactor_nonneg p.1)
      linarith
    refine hstep.trans (le_of_eq ?_)
    congr 1
    rw [sum_add_distrib]
    have hreidx :
        ∑ p : Torus m, cosFactor (2 ^ m) p.1 * (mggEdgeWeight m p (p.1, p.2 - 2 * p.1))⁻¹ *
            g (p.1, p.2 - 2 * p.1) ^ 2 =
          ∑ p : Torus m, cosFactor (2 ^ m) p.1 * mggEdgeWeight m p (p.1, p.2 + 2 * p.1) *
            g p ^ 2 := by
      rw [← Equiv.sum_comp (mggS1Pos m)]
      refine sum_congr rfl fun p _ => ?_
      unfold mggS1Pos
      simp only [Equiv.coe_fn_mk]
      have hsub : p.2 + 2 * p.1 - 2 * p.1 = p.2 := by ring
      rw [hsub]
      have hinv : (mggEdgeWeight m (p.1, p.2 + 2 * p.1) (p.1, p.2))⁻¹ =
          mggEdgeWeight m p (p.1, p.2 + 2 * p.1) := by
        have hm := mggEdgeWeight_mul_symm m (p.1, p.2 + 2 * p.1) p
        have hpos := mggEdgeWeight_pos m (p.1, p.2 + 2 * p.1) p
        exact inv_eq_of_mul_eq_one_right hm
      rw [hinv]
    rw [hreidx, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => by ring
  have hS_amgm :
      ∑ p : Torus m, cosFactor (2 ^ m) p.2 * g p * g (p.1 - 2 * p.2, p.2) ≤
        (1 / 2 : ℝ) * ∑ p : Torus m,
          cosFactor (2 ^ m) p.2 *
            (mggEdgeWeight m p (p.1 - 2 * p.2, p.2) + mggEdgeWeight m p (p.1 + 2 * p.2, p.2)) *
            g p ^ 2 := by
    have hstep :
        ∑ p : Torus m, cosFactor (2 ^ m) p.2 * g p * g (p.1 - 2 * p.2, p.2) ≤
          (1 / 2 : ℝ) * ∑ p : Torus m,
            (cosFactor (2 ^ m) p.2 * mggEdgeWeight m p (p.1 - 2 * p.2, p.2) * g p ^ 2 +
             cosFactor (2 ^ m) p.2 * (mggEdgeWeight m p (p.1 - 2 * p.2, p.2))⁻¹ *
               g (p.1 - 2 * p.2, p.2) ^ 2) := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have hgm := weighted_am_gm (x := g p) (y := g (p.1 - 2 * p.2, p.2))
        (mggEdgeWeight_pos m p (p.1 - 2 * p.2, p.2))
      have hmul := mul_le_mul_of_nonneg_left hgm (cosFactor_nonneg p.2)
      linarith
    refine hstep.trans (le_of_eq ?_)
    congr 1
    rw [sum_add_distrib]
    have hreidx :
        ∑ p : Torus m, cosFactor (2 ^ m) p.2 * (mggEdgeWeight m p (p.1 - 2 * p.2, p.2))⁻¹ *
            g (p.1 - 2 * p.2, p.2) ^ 2 =
          ∑ p : Torus m, cosFactor (2 ^ m) p.2 * mggEdgeWeight m p (p.1 + 2 * p.2, p.2) *
            g p ^ 2 := by
      rw [← Equiv.sum_comp (mggT1Pos m)]
      refine sum_congr rfl fun p _ => ?_
      unfold mggT1Pos
      simp only [Equiv.coe_fn_mk]
      have hsub : p.1 + 2 * p.2 - 2 * p.2 = p.1 := by ring
      rw [hsub]
      have hinv : (mggEdgeWeight m (p.1 + 2 * p.2, p.2) (p.1, p.2))⁻¹ =
          mggEdgeWeight m p (p.1 + 2 * p.2, p.2) := by
        have hm := mggEdgeWeight_mul_symm m (p.1 + 2 * p.2, p.2) p
        exact inv_eq_of_mul_eq_one_right hm
      rw [hinv]
    rw [hreidx, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => by ring
  have hcomb :
      ∑ p : Torus m,
          (cosFactor (2 ^ m) p.1 * g p * g (p.1, p.2 - 2 * p.1) +
           cosFactor (2 ^ m) p.2 * g p * g (p.1 - 2 * p.2, p.2)) ≤
        ((1 + 2 * Real.sqrt 2) / 2) * ∑ p : Torus m, g p ^ 2 := by
    rw [sum_add_distrib]
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ p : Torus m,
            cosFactor (2 ^ m) p.1 *
              (mggEdgeWeight m p (p.1, p.2 - 2 * p.1) + mggEdgeWeight m p (p.1, p.2 + 2 * p.1)) *
              g p ^ 2 +
          (1 / 2 : ℝ) * ∑ p : Torus m,
            cosFactor (2 ^ m) p.2 *
              (mggEdgeWeight m p (p.1 - 2 * p.2, p.2) + mggEdgeWeight m p (p.1 + 2 * p.2, p.2)) *
              g p ^ 2 := add_le_add hT_amgm hS_amgm
      _ = (1 / 2 : ℝ) * ∑ p : Torus m,
            (cosFactor (2 ^ m) p.1 *
              (mggEdgeWeight m p (p.1, p.2 - 2 * p.1) + mggEdgeWeight m p (p.1, p.2 + 2 * p.1)) +
             cosFactor (2 ^ m) p.2 *
              (mggEdgeWeight m p (p.1 - 2 * p.2, p.2) + mggEdgeWeight m p (p.1 + 2 * p.2, p.2))) *
            g p ^ 2 := by
            rw [← mul_add, ← sum_add_distrib]
            congr 1; refine sum_congr rfl fun p _ => by ring
      _ ≤ (1 / 2 : ℝ) * ∑ p : Torus m, (1 + 2 * Real.sqrt 2) * g p ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine sum_le_sum fun p _ => ?_
            by_cases hp : p = (0, 0)
            · subst hp; simp [hg0]
            · exact mul_le_mul_of_nonneg_right (mgg_vertex_bound m p hp) (sq_nonneg _)
      _ = ((1 + 2 * Real.sqrt 2) / 2) * ∑ p : Torus m, g p ^ 2 := by
            rw [← mul_sum]; ring
  rw [torus_parseval m v]
  calc
    |uInner v (avgPermOp (mggAffineMoves m) v)|
        ≤ (1 / 2 : ℝ) * ∑ p : Torus m,
            (cosFactor (2 ^ m) p.1 * g p * g (p.1, p.2 - 2 * p.1) +
             cosFactor (2 ^ m) p.2 * g p * g (p.1 - 2 * p.2, p.2)) := h1
    _ ≤ (1 / 2 : ℝ) * (((1 + 2 * Real.sqrt 2) / 2) * ∑ p : Torus m, g p ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = ((1 + 2 * Real.sqrt 2) / 4) * ∑ p : Torus m, g p ^ 2 := by ring

/-- **Spectral gap of the 8-move Margulis–Gabber–Galil expander on `Torus m`:**
`OpNormLe (avgPermOp (mggAffineMoves m) - unifOp) ((1 + 2 * √2) / 4)`. -/
theorem opNormLe_mggAffineMoves (m : ℕ) :
    OpNormLe (avgPermOp (mggAffineMoves m) - unifOp) ((1 + 2 * Real.sqrt 2) / 4) := by
  apply opNormLe_of_selfAdjoint_quad
  · positivity
  · intro u v
    rw [LinearMap.sub_apply, LinearMap.sub_apply, uInner_sub_right, uInner_sub_left,
      mggAffineMoves_selfAdjoint, unifOp_selfAdjoint]
  · intro u
    rw [uInner_sub_unifOp_quad (X := Torus m) (mggAffineMoves m) u]
    have hq := mggAffine_quad_bound m (u - unifOp u) (mean_sub_unifOp u)
    have hle : uInner (u - unifOp u) (u - unifOp u) ≤ uInner u u := by
      have h1 := (opNormLe_id_sub_unifOp (X := Torus m)).2 u
      have hsq : uNorm (u - unifOp u) ^ 2 ≤ (1 * uNorm u) ^ 2 :=
        pow_le_pow_left₀ (uNorm_nonneg _) h1 2
      rw [one_mul, uNorm_sq, uNorm_sq] at hsq
      exact hsq
    exact hq.trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- **Spectral gap of the lazy 16-move Margulis–Gabber–Galil expander on `Torus m`:**
`OpNormLe (avgPermOp (mggMoves m) - unifOp) ((5 + 2 * √2) / 8)`. -/
theorem opNormLe_mggMoves (m : ℕ) :
    OpNormLe (avgPermOp (mggMoves m) - unifOp) ((5 + 2 * Real.sqrt 2) / 8) := by
  have hdecomp :
      avgPermOp (mggMoves m) - unifOp =
        (1 / 2 : ℝ) • (LinearMap.id - unifOp) +
          (1 / 2 : ℝ) • (avgPermOp (mggAffineMoves m) - unifOp) := by
    rw [avgPermOp_mggMoves]
    apply LinearMap.ext; intro v; ext p
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  have h1 := (opNormLe_id_sub_unifOp (X := Torus m)).smul (a := (1 / 2 : ℝ))
  have h2 := (opNormLe_mggAffineMoves m).smul (a := (1 / 2 : ℝ))
  refine (h1.add h2).mono (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- **Rational constant spectral gap `< 1` for the lazy 16-move MGG expander:**
`OpNormLe (avgPermOp (mggMoves m) - unifOp) (49 / 50)`. -/
theorem opNormLe_mggMoves_rational (m : ℕ) :
    OpNormLe (avgPermOp (mggMoves m) - unifOp) (49 / 50 : ℝ) := by
  refine (opNormLe_mggMoves m).mono ?_
  have hsq : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ### Section 5: `O(m)` Binary Circuit Gate Cost in `Gates.Cost` -/

section CircuitCost

variable {D : Type}

/-- Bank of `2 * m` binary wires representing a torus vertex `v : D → Torus m`. -/
def torusBank {m : ℕ} (v : D → Torus m) : Bank D :=
  Set.range (fun i : Fin m => fun d => (v d).1.val.testBit i.1) ∪
    Set.range (fun i : Fin m => fun d => (v d).2.val.testBit i.1)

/-- Bank of 4 binary wires representing a single lazy MGG move selector `g : D → (Fin 4 → ZMod 2)`. -/
def moveBank (g : D → (Fin 4 → ZMod 2)) : Bank D :=
  Set.range (fun j : Fin 4 => fun d => decide (g d j = 1))

/-- Bank of `4 * t` binary wires representing `t` move selectors `gs : D → Fin t → (Fin 4 → ZMod 2)`. -/
def movesBank {t : ℕ} (gs : D → Fin t → (Fin 4 → ZMod 2)) : Bank D :=
  ⋃ k : Fin t, moveBank (fun d => gs d k)

/-- Bank of `t * 4` binary wires representing a flattened bit-vector of `t` moves. -/
def movesBitsBank {t : ℕ} (bs : D → Fin (t * 4) → ZMod 2) : Bank D :=
  Set.range (fun j : Fin (t * 4) => fun d => decide (bs d j = 1))

private lemma cost_neg {S : Bank D} {a : Wire D} (ha : a ∈ S) :
    Cost S 1 {fun d => !(a d)} :=
  (Step.neg ha).cost

private lemma cost_and {S : Bank D} {a b : Wire D} (ha : a ∈ S) (hb : b ∈ S) :
    Cost S 1 {fun d => a d && b d} :=
  (Step.conj ha hb).cost

private lemma cost_or {S : Bank D} {a b : Wire D} (ha : a ∈ S) (hb : b ∈ S) :
    Cost S 1 {fun d => a d || b d} :=
  (Step.disj ha hb).cost

private lemma xor_eq_or_and_not_and (x y : Bool) :
    xor x y = ((x || y) && !(x && y)) := by
  cases x <;> cases y <;> rfl

private lemma cost_xor {S : Bank D} {a b : Wire D} (ha : a ∈ S) (hb : b ∈ S) :
    Cost S 4 {fun d => xor (a d) (b d)} := by
  let w1 : Wire D := fun d => a d || b d
  let w2 : Wire D := fun d => a d && b d
  let w3 : Wire D := fun d => !(w2 d)
  let w4 : Wire D := fun d => w1 d && w3 d
  have h1 : Cost S 2 ({w1} ∪ {w2}) := (cost_or ha hb).join (cost_and ha hb)
  have h2 : Cost ({w1} ∪ {w2}) 1 (({w1} ∪ {w2}) ∪ {w3}) :=
    (cost_neg (S := {w1} ∪ {w2}) (a := w2) (by simp)).keep
  have h3 : Cost (({w1} ∪ {w2}) ∪ {w3}) 1 {w4} :=
    cost_and (by simp) (by simp)
  have htot : Cost S (2 + 1 + 1) {w4} := (h1.trans h2).trans h3
  have heq : w4 = fun d => xor (a d) (b d) := by
    funext d; exact (xor_eq_or_and_not_and (a d) (b d)).symm
  rw [heq] at htot
  exact htot.mono Set.Subset.rfl (by omega) Set.Subset.rfl

private lemma mux_eq_or_and (s t f : Bool) :
    (if s then t else f) = ((s && t) || ((!s) && f)) := by
  cases s <;> cases t <;> cases f <;> rfl

private lemma cost_mux {S : Bank D} {sel t f : Wire D}
    (hs : sel ∈ S) (ht : t ∈ S) (hf : f ∈ S) :
    Cost S 4 {fun d => if sel d then t d else f d} := by
  let w1 : Wire D := fun d => !(sel d)
  let w2 : Wire D := fun d => sel d && t d
  let w3 : Wire D := fun d => w1 d && f d
  let w4 : Wire D := fun d => w2 d || w3 d
  have h1 : Cost S 1 (S ∪ {w1}) := (cost_neg hs).keep
  have h2 : Cost (S ∪ {w1}) 2 ({w2} ∪ {w3}) :=
    (cost_and (Set.mem_union_left _ hs) (Set.mem_union_left _ ht)).join
      (cost_and (Set.mem_union_right _ (Set.mem_singleton _)) (Set.mem_union_left _ hf))
  have h3 : Cost ({w2} ∪ {w3}) 1 {w4} :=
    cost_or (by simp) (by simp)
  have htot : Cost S (1 + 2 + 1) {w4} := (h1.trans h2).trans h3
  have heq : w4 = fun d => if sel d then t d else f d := by
    funext d; exact (mux_eq_or_and (sel d) (t d) (f d)).symm
  rw [heq] at htot
  exact htot.mono Set.Subset.rfl (by omega) Set.Subset.rfl

private lemma cost_fullAdder {S : Bank D} {a b cin : Wire D}
    (ha : a ∈ S) (hb : b ∈ S) (hc : cin ∈ S) :
    Cost S 11
      {fun d => xor (xor (a d) (b d)) (cin d),
       fun d => (a d && b d) || (cin d && xor (a d) (b d))} := by
  let x1 : Wire D := fun d => xor (a d) (b d)
  let sum : Wire D := fun d => xor (x1 d) (cin d)
  let ab : Wire D := fun d => a d && b d
  let cx : Wire D := fun d => cin d && x1 d
  let cout : Wire D := fun d => ab d || cx d
  have h1 : Cost S 4 (S ∪ {x1}) := (cost_xor ha hb).keep
  have h2 : Cost (S ∪ {x1}) 4 ((S ∪ {x1}) ∪ {sum}) :=
    (cost_xor (Set.mem_union_right _ (Set.mem_singleton _)) (Set.mem_union_left _ hc)).keep
  have h3 : Cost ((S ∪ {x1}) ∪ {sum}) 2 (((S ∪ {x1}) ∪ {sum}) ∪ ({ab} ∪ {cx})) :=
    ((cost_and (Set.mem_union_left _ (Set.mem_union_left _ ha))
        (Set.mem_union_left _ (Set.mem_union_left _ hb))).join
      (cost_and (Set.mem_union_left _ (Set.mem_union_left _ hc))
        (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _))))).keep
  have h4 : Cost (((S ∪ {x1}) ∪ {sum}) ∪ ({ab} ∪ {cx})) 1
      ((((S ∪ {x1}) ∪ {sum}) ∪ ({ab} ∪ {cx})) ∪ {cout}) :=
    (cost_or (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_singleton _)))
      (Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_singleton _)))).keep
  have htot := ((h1.trans h2).trans h3).trans h4
  refine htot.mono Set.Subset.rfl (by omega) ?_
  intro w hw
  rcases hw with rfl | rfl
  · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _)))
  · exact Set.mem_union_right _ (Set.mem_singleton _)

/-- Ripple-carry bit `k` carry-in. -/
private def rcCarry (a b : ℕ → Bool) (cin : Bool) : ℕ → Bool
  | 0 => cin
  | k + 1 => (a k && b k) || (rcCarry a b cin k && xor (a k) (b k))

/-- Ripple-carry bit `k` sum output. -/
private def rcSum (a b : ℕ → Bool) (cin : Bool) (k : ℕ) : Bool :=
  xor (xor (a k) (b k)) (rcCarry a b cin k)

private lemma nat_mod_two_pow_succ (x k : ℕ) :
    x % 2 ^ (k + 1) = x % 2 ^ k + 2 ^ k * (x.testBit k).toNat := by
  have hdiv : x % (2 ^ k * 2) / 2 ^ k = x / 2 ^ k % 2 :=
    Nat.mod_mul_right_div_self x (2 ^ k) 2
  have hmod : x % (2 ^ k * 2) % 2 ^ k = x % 2 ^ k :=
    Nat.mod_mul_right_mod x (2 ^ k) 2
  have h1 : x % (2 ^ k * 2) = x % 2 ^ k + 2 ^ k * ((x / 2 ^ k) % 2) := by
    rw [← hdiv, ← hmod, add_comm]
    exact (Nat.div_add_mod _ _).symm
  rw [pow_succ, h1]
  congr 2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

private lemma fullAdder_bit_spec (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) % 2 = (xor (xor a b) c).toNat ∧
    (a.toNat + b.toNat + c.toNat) / 2 = ((a && b) || (c && xor a b)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

private lemma rcCarry_spec (x y : ℕ) (cin : Bool) :
    ∀ k : ℕ,
      (rcCarry (fun i => x.testBit i) (fun i => y.testBit i) cin k).toNat =
        (x % 2 ^ k + y % 2 ^ k + cin.toNat) / 2 ^ k
  | 0 => by
    simp [rcCarry, Nat.mod_one]
  | k + 1 => by
    have ih := rcCarry_spec x y cin k
    rw [rcCarry]
    set a := x.testBit k
    set b := y.testBit k
    set c := rcCarry (fun i => x.testBit i) (fun i => y.testBit i) cin k
    have hdiv := (fullAdder_bit_spec a b c).2
    rw [← hdiv]
    rw [nat_mod_two_pow_succ x k, nat_mod_two_pow_succ y k]
    set r := (x % 2 ^ k + y % 2 ^ k + cin.toNat) % 2 ^ k
    have hr : r < 2 ^ k := Nat.mod_lt _ (by positivity)
    have hdm : x % 2 ^ k + y % 2 ^ k + cin.toNat =
        2 ^ k * ((x % 2 ^ k + y % 2 ^ k + cin.toNat) / 2 ^ k) + r :=
      (Nat.div_add_mod _ _).symm
    have hsum :
        x % 2 ^ k + 2 ^ k * a.toNat + (y % 2 ^ k + 2 ^ k * b.toNat) + cin.toNat =
          r + 2 ^ k * (a.toNat + b.toNat + c.toNat) := by
      rw [ih]; linarith
    rw [hsum, pow_succ, ← Nat.div_div_eq_div_mul]
    have h2k : 0 < 2 ^ k := by positivity
    rw [Nat.add_mul_div_left r _ h2k, Nat.div_eq_of_lt hr, zero_add]

private lemma rcSum_spec (x y : ℕ) (cin : Bool) (k : ℕ) :
    rcSum (fun i => x.testBit i) (fun i => y.testBit i) cin k =
      (x + y + cin.toNat).testBit k := by
  rw [rcSum]
  conv_rhs => rw [Nat.testBit_eq_decide_div_mod_eq]
  set a := x.testBit k
  set b := y.testBit k
  set c := rcCarry (fun i => x.testBit i) (fun i => y.testBit i) cin k
  have hc := rcCarry_spec x y cin k
  have hmod := (fullAdder_bit_spec a b c).1
  have h2k : 0 < 2 ^ k := by positivity
  have hx : x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
  have hy : y = 2 ^ k * (y / 2 ^ k) + y % 2 ^ k := (Nat.div_add_mod y (2 ^ k)).symm
  have htot :
      (x + y + cin.toNat) / 2 ^ k =
        x / 2 ^ k + y / 2 ^ k + c.toNat := by
    have h1 : x + y + cin.toNat =
        (x % 2 ^ k + y % 2 ^ k + cin.toNat) + 2 ^ k * (x / 2 ^ k + y / 2 ^ k) := by
      linarith
    rw [h1, Nat.add_mul_div_left _ _ h2k, hc]
    omega
  rw [htot]
  have ha_mod : (x / 2 ^ k) % 2 = a.toNat := by
    simp only [a, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]
  have hb_mod : (y / 2 ^ k) % 2 = b.toNat := by
    simp only [b, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ k) with h | h <;> simp [h]
  have hmod2 : (x / 2 ^ k + y / 2 ^ k + c.toNat) % 2 = (a.toNat + b.toNat + c.toNat) % 2 := by
    omega
  rw [hmod2, hmod]
  cases (xor (xor a b) c) <;> rfl

private lemma testBit_twos_complement :
    ∀ (m u i : ℕ), u < 2 ^ m → i < m →
      (2 ^ m - 1 - u).testBit i = !(u.testBit i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, u, 0, hu, _ => by
    simp only [Nat.testBit_zero]
    have h1 : 2 ^ (m + 1) - 1 - u + u = 2 ^ (m + 1) - 1 := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega
    have h2 : (2 ^ (m + 1) - 1) % 2 = 1 := by
      rw [pow_succ]; omega
    have h3 : (2 ^ (m + 1) - 1 - u) % 2 + u % 2 = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one (2 ^ (m + 1) - 1 - u) with h4 | h4 <;>
      rcases Nat.mod_two_eq_zero_or_one u with h5 | h5 <;> simp_all
  | m + 1, u, i + 1, hu, hi => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (2 ^ (m + 1) - 1 - u) / 2 = 2 ^ m - 1 - u / 2 := by
      rw [pow_succ]; omega
    rw [hdiv]
    exact testBit_twos_complement m (u / 2) i (by rw [pow_succ] at hu; omega) (by omega)

private lemma zmod_addSub_testBit {m : ℕ} (a b : ZMod (2 ^ m)) (sub : Bool) (i : Fin m) :
    (if sub then a - b else a + b).val.testBit i.1 =
      rcSum (fun j => a.val.testBit j) (fun j => xor (b.val.testBit j) sub) sub i.1 := by
  let b' : ℕ := if sub then 2 ^ m - 1 - b.val else b.val
  have hb' : ∀ j < m, b'.testBit j = xor (b.val.testBit j) sub := by
    intro j hj
    cases sub
    · simp [b']
    · simp only [b', ↓reduceIte, Bool.xor_true]
      exact testBit_twos_complement m b.val j (ZMod.val_lt b) hj
  have hrc_congr : ∀ k ≤ m,
      rcCarry (fun j => a.val.testBit j) (fun j => b'.testBit j) sub k =
        rcCarry (fun j => a.val.testBit j) (fun j => xor (b.val.testBit j) sub) sub k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [rcCarry, ih (by omega), hb' k (by omega)]
  have hsum_eq :
      rcSum (fun j => a.val.testBit j) (fun j => xor (b.val.testBit j) sub) sub i.1 =
        (a.val + b' + sub.toNat).testBit i.1 := by
    rw [← rcSum_spec a.val b' sub i.1]
    unfold rcSum
    dsimp only
    rw [← hb' i.1 i.2, hrc_congr i.1 i.2.le]
  rw [hsum_eq]
  have hzmod : (if sub then a - b else a + b) = ((a.val + b' + sub.toNat : ℕ) : ZMod (2 ^ m)) := by
    cases sub
    · simp [b']
    · simp only [↓reduceIte, b', Bool.toNat_true]
      have hlt : b.val < 2 ^ m := ZMod.val_lt b
      have h2 : a.val + (2 ^ m - 1 - b.val) + 1 = a.val + (2 ^ m - b.val) := by omega
      rw [h2, Nat.cast_add, ZMod.natCast_zmod_val]
      have hneg : ((2 ^ m - b.val : ℕ) : ZMod (2 ^ m)) = -b := by
        have hzero : ((2 ^ m - b.val : ℕ) : ZMod (2 ^ m)) + ((b.val : ℕ) : ZMod (2 ^ m)) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hlt.le, ZMod.natCast_self]
        rw [ZMod.natCast_zmod_val] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      rw [hneg, sub_eq_add_neg]
  rw [hzmod, ZMod.val_natCast, Nat.testBit_mod_two_pow]
  simp [i.2]

private lemma zmod_two_mul_add_testBit {m : ℕ} (x : ZMod (2 ^ m)) (off : Bool) (i : Fin m) :
    (2 * x + if off then (1 : ZMod (2 ^ m)) else 0).val.testBit i.1 =
      match i.1 with
      | 0 => off
      | j + 1 => x.val.testBit j := by
  have hz : (2 * x + if off then (1 : ZMod (2 ^ m)) else 0) =
      ((2 * x.val + off.toNat : ℕ) : ZMod (2 ^ m)) := by
    cases off <;> simp
  rw [hz, ZMod.val_natCast, Nat.testBit_mod_two_pow]
  simp only [i.2, decide_true, Bool.true_and]
  cases hi : i.1 with
  | zero =>
    rw [Nat.testBit_zero]
    cases off <;> simp
  | succ j =>
    rw [Nat.testBit_succ]
    have hdiv : (2 * x.val + off.toNat) / 2 = x.val := by
      cases off
      · simp
      · simp; omega
    rw [hdiv]

/-- Ripple-carry adder gate cost: `11 * k` gates to compute `k` sum bits and final carry. -/
private lemma cost_rippleCarry (S : Bank D) (a b : ℕ → Wire D) (cin : Wire D)
    (hcin : cin ∈ S) :
    ∀ k : ℕ, (∀ i < k, a i ∈ S ∧ b i ∈ S) →
      Cost S (11 * k)
        (insert (fun d => rcCarry (fun i => a i d) (fun i => b i d) (cin d) k)
          {w | ∃ i < k, w = fun d => rcSum (fun j => a j d) (fun j => b j d) (cin d) i})
  | 0, _ => by
    refine Cost.free ?_
    intro w hw
    rcases hw with rfl | ⟨i, hi, _⟩
    · exact hcin
    · exact absurd hi (Nat.not_lt_zero _)
  | k + 1, hab => by
    have ih := cost_rippleCarry S a b cin hcin k (fun i hi => hab i (by omega))
    let T_k : Bank D :=
      insert (fun d => rcCarry (fun i => a i d) (fun i => b i d) (cin d) k)
        {w | ∃ i < k, w = fun d => rcSum (fun j => a j d) (fun j => b j d) (cin d) i}
    have hstep :
        Cost (S ∪ T_k) 11
          {fun d => rcSum (fun j => a j d) (fun j => b j d) (cin d) k,
           fun d => rcCarry (fun j => a j d) (fun j => b j d) (cin d) (k + 1)} :=
      cost_fullAdder
        (Set.mem_union_left _ (hab k (by omega)).1)
        (Set.mem_union_left _ (hab k (by omega)).2)
        (Set.mem_union_right _ (Set.mem_insert _ _))
    have hcomb := ih.keep.trans hstep.keep
    refine hcomb.mono Set.Subset.rfl (by omega) ?_
    intro w hw
    rcases hw with rfl | ⟨i, hi, rfl⟩
    · exact Set.mem_union_right _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · by_cases hik : i < k
      · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨i, hik, rfl⟩))
      · have hieq : i = k := by omega
        subst hieq
        exact Set.mem_union_right _ (Set.mem_insert _ _)

/-- **Single-step lazy MGG circuit gate bound:**
Computing one lazy MGG step on `Torus m = ZMod (2 ^ m) × ZMod (2 ^ m)` from its `2m` vertex
bits and `4` move-selector bits costs at most `34 * m` gates in `Gates.Cost`. -/
theorem mggStep_cost (m : ℕ) (v : D → Torus m) (g : D → (Fin 4 → ZMod 2)) :
    Cost (torusBank v ∪ moveBank g) (34 * m)
      (torusBank (fun d => mggMoves m (g d) (v d))) := by
  by_cases hm : m = 0
  · subst hm
    refine Cost.free ?_
    intro w hw
    rcases hw with ⟨i, _⟩ | ⟨i, _⟩ <;> exact Fin.elim0 i
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  let S0 : Bank D := torusBank v ∪ moveBank g
  let b0 : Wire D := fun d => decide (g d 0 = 1)
  let b1 : Wire D := fun d => decide (g d 1 = 1)
  let b2 : Wire D := fun d => decide (g d 2 = 1)
  let b3 : Wire D := fun d => decide (g d 3 = 1)
  let xBit : Fin m → Wire D := fun i d => (v d).1.val.testBit i.1
  let yBit : Fin m → Wire D := fun i d => (v d).2.val.testBit i.1
  have hb0 : b0 ∈ S0 := Set.mem_union_right _ ⟨0, rfl⟩
  have hb1 : b1 ∈ S0 := Set.mem_union_right _ ⟨1, rfl⟩
  have hb2 : b2 ∈ S0 := Set.mem_union_right _ ⟨2, rfl⟩
  have hb3 : b3 ∈ S0 := Set.mem_union_right _ ⟨3, rfl⟩
  have hxBit : ∀ i : Fin m, xBit i ∈ S0 := fun i => Set.mem_union_left _ (Set.mem_union_left _ ⟨i, rfl⟩)
  have hyBit : ∀ i : Fin m, yBit i ∈ S0 := fun i => Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩)
  -- Step 1: Select A = if b1 then y else x and B = if b1 then x else y (4m + 4m = 8m gates)
  let aBit : Fin m → Wire D := fun i d => if b1 d then yBit i d else xBit i d
  let oBit : Fin m → Wire D := fun i d => if b1 d then xBit i d else yBit i d
  have hcA : Cost S0 (m * 4) (Set.range aBit) := by
    simpa [Fintype.card_fin] using Cost.all aBit fun i => cost_mux hb1 (hyBit i) (hxBit i)
  have hcB : Cost S0 (m * 4) (Set.range oBit) := by
    simpa [Fintype.card_fin] using Cost.all oBit fun i => cost_mux hb1 (hxBit i) (hyBit i)
  let S1 : Bank D := S0 ∪ (Set.range aBit ∪ Set.range oBit)
  have hS1 : Cost S0 (m * 4 + m * 4) S1 := (hcA.join hcB).keep
  -- Step 2: Form U = 2 * B + b3 (0 gates) and U' = U XOR b2 (4m gates)
  let uBit : Fin m → Wire D := fun i =>
    if _ : i.1 = 0 then b3 else oBit ⟨i.1 - 1, by have := i.2; omega⟩
  have huBit : ∀ i : Fin m, uBit i ∈ S1 := by
    intro i
    dsimp only [uBit]
    split_ifs with h0
    · exact Set.mem_union_left _ hb3
    · exact Set.mem_union_right _ (Set.mem_union_right _ ⟨⟨i.1 - 1, by have := i.2; omega⟩, rfl⟩)
  let uXor : Fin m → Wire D := fun i d => xor (uBit i d) (b2 d)
  have hcUX : Cost S1 (m * 4) (Set.range uXor) := by
    simpa [Fintype.card_fin] using Cost.all uXor fun i => cost_xor (huBit i) (Set.mem_union_left _ hb2)
  let S2 : Bank D := S1 ∪ Set.range uXor
  have hS2 : Cost S1 (m * 4) S2 := hcUX.keep
  -- Step 3: Ripple-carry modular add/sub R = A + U' + b2 (11m gates)
  let aNat : ℕ → Wire D := fun k => if h : k < m then aBit ⟨k, h⟩ else b0
  let uNat : ℕ → Wire D := fun k => if h : k < m then uXor ⟨k, h⟩ else b0
  let rBit : Fin m → Wire D := fun i d =>
    rcSum (fun j => aNat j d) (fun j => uNat j d) (b2 d) i.1
  have hcRC : Cost S2 (11 * m) (Set.range rBit) := by
    have hrc := cost_rippleCarry S2 aNat uNat b2
      (Set.mem_union_left _ (Set.mem_union_left _ hb2)) m fun i hi => by
        refine ⟨?_, ?_⟩
        · simp only [aNat, hi, ↓reduceDIte]
          exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _ ⟨⟨i, hi⟩, rfl⟩))
        · simp only [uNat, hi, ↓reduceDIte]
          exact Set.mem_union_right _ ⟨⟨i, hi⟩, rfl⟩
    refine hrc.mono Set.Subset.rfl le_rfl ?_
    rintro w ⟨i, rfl⟩
    exact Set.mem_insert_of_mem _ ⟨i.1, i.2, rfl⟩
  let S3 : Bank D := S2 ∪ Set.range rBit
  have hS3 : Cost S2 (11 * m) S3 := hcRC.keep
  -- Step 4: Output selectors selX = b0 && !b1, selY = b0 && b1 (3 gates)
  let nb1 : Wire D := fun d => !(b1 d)
  let selX : Wire D := fun d => b0 d && nb1 d
  let selY : Wire D := fun d => b0 d && b1 d
  have hcNb1 : Cost S3 1 (S3 ∪ {nb1}) :=
    (cost_neg (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hb1)))).keep
  have hcSel : Cost (S3 ∪ {nb1}) 2 ((S3 ∪ {nb1}) ∪ ({selX} ∪ {selY})) :=
    ((cost_and (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hb0))))
        (Set.mem_union_right _ (Set.mem_singleton _))).join
      (cost_and (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hb0))))
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hb1)))))).keep
  let S4 : Bank D := (S3 ∪ {nb1}) ∪ ({selX} ∪ {selY})
  have hS4 : Cost S3 (1 + 2) S4 := hcNb1.trans hcSel
  -- Step 5: Final muxes x' = if selX then R else x, y' = if selY then R else y (4m + 4m = 8m gates)
  let xOut : Fin m → Wire D := fun i d => if selX d then rBit i d else xBit i d
  let yOut : Fin m → Wire D := fun i d => if selY d then rBit i d else yBit i d
  have hselX_S4 : selX ∈ S4 := Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_singleton _))
  have hselY_S4 : selY ∈ S4 := Set.mem_union_right _ (Set.mem_union_right _ (Set.mem_singleton _))
  have hrBit_S4 : ∀ i : Fin m, rBit i ∈ S4 := fun i =>
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hxBit_S4 : ∀ i : Fin m, xBit i ∈ S4 := fun i =>
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_union_left _ (hxBit i)))))
  have hyBit_S4 : ∀ i : Fin m, yBit i ∈ S4 := fun i =>
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_union_left _ (hyBit i)))))
  have hcXOut : Cost S4 (m * 4) (Set.range xOut) := by
    simpa [Fintype.card_fin] using Cost.all xOut fun i =>
      cost_mux hselX_S4 (hrBit_S4 i) (hxBit_S4 i)
  have hcYOut : Cost S4 (m * 4) (Set.range yOut) := by
    simpa [Fintype.card_fin] using Cost.all yOut fun i =>
      cost_mux hselY_S4 (hrBit_S4 i) (hyBit_S4 i)
  have htot : Cost S0 ((m * 4 + m * 4) + m * 4 + 11 * m + (1 + 2) + (m * 4 + m * 4))
      (Set.range xOut ∪ Set.range yOut) :=
    (((hS1.trans hS2).trans hS3).trans hS4).trans (hcXOut.join hcYOut)
  -- Prove semantic equality: xOut i d = (mggMoves m (g d) (v d)).1.val.testBit i.1, and same for yOut
  have hR_sem : ∀ (d : D) (i : Fin m),
      rBit i d =
        (if b2 d then
          (if b1 d then (v d).2 else (v d).1) -
            (2 * (if b1 d then (v d).1 else (v d).2) + if b3 d then 1 else 0)
        else
          (if b1 d then (v d).2 else (v d).1) +
            (2 * (if b1 d then (v d).1 else (v d).2) + if b3 d then 1 else 0)).val.testBit i.1 := by
    intro d i
    set A : ZMod (2 ^ m) := if b1 d then (v d).2 else (v d).1
    set B : ZMod (2 ^ m) := if b1 d then (v d).1 else (v d).2
    set U : ZMod (2 ^ m) := 2 * B + if b3 d then 1 else 0
    rw [zmod_addSub_testBit A U (b2 d) i]
    have hA_eq : ∀ j < m, aNat j d = A.val.testBit j := by
      intro j hj
      simp only [aNat, hj, ↓reduceDIte, aBit, xBit, yBit, A]
      cases b1 d <;> rfl
    have hU_eq : ∀ j < m, uNat j d = xor (U.val.testBit j) (b2 d) := by
      intro j hj
      simp only [uNat, hj, ↓reduceDIte, uXor, uBit, oBit, xBit, yBit]
      rw [zmod_two_mul_add_testBit B (b3 d) ⟨j, hj⟩]
      cases j with
      | zero => rfl
      | succ k =>
        simp only [B, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        cases b1 d <;> rfl
    have hcarry_eq : ∀ k ≤ m,
        rcCarry (fun j => aNat j d) (fun j => uNat j d) (b2 d) k =
          rcCarry (fun j => A.val.testBit j) (fun j => xor (U.val.testBit j) (b2 d)) (b2 d) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [rcCarry, ih (by omega), hA_eq k (by omega), hU_eq k (by omega)]
    unfold rBit rcSum
    dsimp only
    rw [hA_eq i.1 i.2, hU_eq i.1 i.2, hcarry_eq i.1 i.2.le]
  have hxOut_eq : ∀ i : Fin m, xOut i = fun d => (mggMoves m (g d) (v d)).1.val.testBit i.1 := by
    intro i; funext d
    simp only [xOut, selX, nb1, hR_sem d i, mggMoves, mggAffineMoves]
    have h0 : g d 0 = 1 ↔ b0 d = true := by simp [b0]
    have h1 : g d 1 = 1 ↔ b1 d = true := by simp [b1]
    have h2 : g d 2 = 1 ↔ b2 d = true := by simp [b2]
    have h3 : g d 3 = 1 ↔ b3 d = true := by simp [b3]
    cases hb0d : b0 d <;> cases hb1d : b1 d <;> cases hb2d : b2 d <;> cases hb3d : b3 d <;>
      simp [h0, h1, h2, h3, hb0d, hb1d, hb2d, hb3d, mggT1Pos, mggT1Neg, mggT2Pos, mggT2Neg,
        mggS1Pos, mggS1Neg, mggS2Pos, mggS2Neg, xBit]
  have hyOut_eq : ∀ i : Fin m, yOut i = fun d => (mggMoves m (g d) (v d)).2.val.testBit i.1 := by
    intro i; funext d
    simp only [yOut, selY, hR_sem d i, mggMoves, mggAffineMoves]
    have h0 : g d 0 = 1 ↔ b0 d = true := by simp [b0]
    have h1 : g d 1 = 1 ↔ b1 d = true := by simp [b1]
    have h2 : g d 2 = 1 ↔ b2 d = true := by simp [b2]
    have h3 : g d 3 = 1 ↔ b3 d = true := by simp [b3]
    cases hb0d : b0 d <;> cases hb1d : b1 d <;> cases hb2d : b2 d <;> cases hb3d : b3 d <;>
      simp [h0, h1, h2, h3, hb0d, hb1d, hb2d, hb3d, mggT1Pos, mggT1Neg, mggT2Pos, mggT2Neg,
        mggS1Pos, mggS1Neg, mggS2Pos, mggS2Neg, yBit]
  refine htot.mono Set.Subset.rfl (by omega) ?_
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Set.mem_union_left _ ⟨i, hxOut_eq i⟩
  · exact Set.mem_union_right _ ⟨i, hyOut_eq i⟩

/-- **Multi-step (`t`-step) lazy MGG walk gate bound:**
Computing `permPow (mggMoves m) t` on `Torus m` costs at most `t * (34 * m)` gates in `Gates.Cost`. -/
theorem mggWalk_cost (m : ℕ) :
    ∀ (t : ℕ) (v : D → Torus m) (gs : D → Fin t → (Fin 4 → ZMod 2)),
      Cost (torusBank v ∪ movesBank gs) (t * (34 * m))
        (torusBank (fun d => permPow (mggMoves m) t (gs d) (v d)))
  | 0, v, _ => by
    simp only [zero_mul, permPow, Equiv.Perm.one_apply]
    exact Cost.free Set.subset_union_left
  | t + 1, v, gs => by
    let v1 : D → Torus m := fun d => mggMoves m (gs d 0) (v d)
    let gs' : D → Fin t → (Fin 4 → ZMod 2) := fun d i => gs d i.succ
    have hstep : Cost (torusBank v ∪ movesBank gs) (34 * m) (torusBank v1) :=
      (mggStep_cost m v (fun d => gs d 0)).mono
        (Set.union_subset_union_right _ (Set.subset_iUnion (fun k : Fin (t + 1) => moveBank (fun d => gs d k)) 0))
        le_rfl Set.Subset.rfl
    have hrest : Cost (torusBank v1 ∪ movesBank gs') (t * (34 * m))
        (torusBank (fun d => permPow (mggMoves m) t (gs' d) (v1 d))) :=
      mggWalk_cost m t v1 gs'
    have hsub : torusBank v1 ∪ movesBank gs' ⊆ (torusBank v ∪ movesBank gs) ∪ torusBank v1 := by
      refine Set.union_subset Set.subset_union_right ?_
      refine Set.Subset.trans ?_ (Set.subset_union_right.trans Set.subset_union_left)
      exact Set.iUnion_subset fun i =>
        Set.subset_iUnion (fun k : Fin (t + 1) => moveBank (fun d => gs d k)) i.succ
    have hcomb := hstep.keep.trans (hrest.mono hsub le_rfl Set.Subset.rfl)
    refine hcomb.mono Set.Subset.rfl (by ring_nf; omega) ?_
    rfl

/-- **Flattened bit-vector `t`-step lazy MGG walk gate bound (`permPowBits`):**
Computing `permPowBits (mggMoves m) t` on `Torus m` from `2m` vertex bits and `t * 4` move bits
costs at most `t * (34 * m)` gates in `Gates.Cost`. -/
theorem mggWalkBits_cost (m t : ℕ) (v : D → Torus m) (bs : D → Fin (t * 4) → ZMod 2) :
    Cost (torusBank v ∪ movesBitsBank bs) (t * (34 * m))
      (torusBank (fun d => permPowBits (mggMoves m) t (bs d) (v d))) := by
  let gs : D → Fin t → (Fin 4 → ZMod 2) := fun d i j => bs d (finProdFinEquiv (i, j))
  have h := mggWalk_cost m t v gs
  refine h.mono (Set.union_subset_union_right _ ?_) le_rfl Set.Subset.rfl
  refine Set.iUnion_subset fun i => ?_
  rintro w ⟨j, rfl⟩
  exact ⟨finProdFinEquiv (i, j), rfl⟩

end CircuitCost

end
end AdaptiveMCSP

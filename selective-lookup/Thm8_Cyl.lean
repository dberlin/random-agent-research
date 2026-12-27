module

public import Thm8_Weight

/-!
# Theorem 8: masks, cylinders and the cylinder bound

A mask is `ω = (G, F)`: the rows `G` and, in each row `i ∈ G`, the free bits `F i`
(exactly `ℓ` of them). Fixing all other bits of `x` gives the cylinder `cyl ω x`.
Under the uniform law on a cylinder the free rows are independent and uniform on
their subcubes (`cylLaw`). With the common weight `W₀`, every cylinder satisfies the
atom bound `E[1[S_G = T]/W₀ | cylinder] ≤ e^m b^(-m)`, `m = |G|`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

/-- Masks: rows and free bits per row. -/
abbrev Mask (b B : ℕ) := Finset (Fin B) × (Fin B → Finset (Fin b))

/-- The bit `(i, j)` is free in the mask. -/
def Mask.free (ω : Mask b B) (p : Pos b B) : Prop := p.1 ∈ ω.1 ∧ p.2 ∈ ω.2 p.1

/-- Exactly `ℓ` free bits in each mask row. -/
def Mask.Exact (ℓ : ℕ) (ω : Mask b B) : Prop := ∀ i ∈ ω.1, (ω.2 i).card = ℓ

/-- The cylinder of `x`: all non-free bits fixed. -/
def cyl (ω : Mask b B) (x : Tuple b B) : Finset (Tuple b B) :=
  univ.filter fun y => ∀ i j, ¬ ω.free (i, j) → y i j = x i j

theorem mem_cyl {ω : Mask b B} {x y : Tuple b B} :
    y ∈ cyl ω x ↔ ∀ i j, ¬ ω.free (i, j) → y i j = x i j := by simp [cyl]

theorem mem_cyl_self (ω : Mask b B) (x : Tuple b B) : x ∈ cyl ω x := by simp [cyl]

theorem cyl_eq_of_mem {ω : Mask b B} {x y : Tuple b B} (h : y ∈ cyl ω x) : cyl ω y = cyl ω x := by
  simp only [cyl, mem_filter, mem_univ, true_and] at h
  ext z
  simp only [cyl, mem_filter, mem_univ, true_and]
  constructor
  · intro hz i j hf; rw [hz i j hf, h i j hf]
  · intro hz i j hf; rw [hz i j hf, h i j hf]

/-- The subcube of a row with free bits `F`. -/
def cubeOf (F : Finset (Fin b)) (w : Word b) : Cube b := fun j => if j ∈ F then none else some (w j)

theorem freeCount_cubeOf (F : Finset (Fin b)) (w : Word b) : freeCount (cubeOf F w) = F.card := by
  unfold freeCount cubeOf
  congr 1
  ext j
  by_cases hj : j ∈ F <;> simp [hj]

theorem inCube_cubeOf (F : Finset (Fin b)) (w z : Word b) :
    inCube (cubeOf F w) z ↔ ∀ j, j ∉ F → z j = w j := by
  unfold inCube cubeOf
  constructor
  · intro h j hj
    have := h j
    simp only [hj, ite_false, reduceCtorEq, false_or, Option.some.injEq] at this
    exact this.symm
  · intro h j
    by_cases hj : j ∈ F
    · simp [hj]
    · simp [hj, h j hj]

theorem card_cube (F : Finset (Fin b)) (w : Word b) :
    (univ.filter fun z : Word b => ∀ j, j ∉ F → z j = w j).card = 2 ^ F.card := by
  let e : {z : Word b // ∀ j, j ∉ F → z j = w j} ≃ (F → Bool) :=
    { toFun := fun z j => z.1 j
      invFun := fun f => ⟨fun j => if h : j ∈ F then f ⟨j, h⟩ else w j, fun j hj => by simp [hj]⟩
      left_inv := fun z => by
        ext j
        by_cases hj : j ∈ F
        · simp [hj]
        · simp [hj, z.2 j hj]
      right_inv := fun f => by ext j; simp [j.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp

theorem sum_cubeMass_cubeOf (ℓ : ℕ) (F : Finset (Fin b)) (hF : F.card = ℓ) (w : Word b) :
    ∑ z, cubeMass ℓ (cubeOf F w) z = 1 := by
  unfold cubeMass
  simp only [freeCount_cubeOf, hF, true_and, inCube_cubeOf]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_cube, hF]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The row laws on a cylinder. -/
def cylLaw (ℓ : ℕ) (ω : Mask b B) (x : Tuple b B) (i : Fin B) (z : Word b) : ℝ :=
  if i ∈ ω.1 then cubeMass ℓ (cubeOf (ω.2 i) (x i)) z else if z = x i then 1 else 0

theorem cylLaw_nonneg (ℓ : ℕ) (ω : Mask b B) (x : Tuple b B) (i : Fin B) (z : Word b) :
    0 ≤ cylLaw ℓ ω x i z := by
  unfold cylLaw; split_ifs <;> simp [cubeMass_nonneg]

theorem cylLaw_sum {ℓ : ℕ} {ω : Mask b B} (hω : ω.Exact ℓ) (x : Tuple b B) (i : Fin B) :
    ∑ z, cylLaw ℓ ω x i z = 1 := by
  unfold cylLaw
  by_cases hi : i ∈ ω.1
  · simp only [hi, ite_true]
    exact sum_cubeMass_cubeOf ℓ _ (hω i hi) _
  · simp [hi]

theorem drawMass_cylLaw {ℓ : ℕ} {ω : Mask b B} (hω : ω.Exact ℓ) (x y : Tuple b B) :
    drawMass (cylLaw ℓ ω x) y = if y ∈ cyl ω x then ((2 : ℝ) ^ ℓ)⁻¹ ^ ω.1.card else 0 := by
  unfold drawMass
  split_ifs with hy
  · rw [mem_cyl] at hy
    rw [← prod_mul_prod_compl ω.1]
    have h1 : ∏ i ∈ ω.1, cylLaw ℓ ω x i (y i) = ((2 : ℝ) ^ ℓ)⁻¹ ^ ω.1.card := by
      rw [← prod_const]
      refine prod_congr rfl fun i hi => ?_
      have hin : inCube (cubeOf (ω.2 i) (x i)) (y i) :=
        (inCube_cubeOf _ _ _).mpr fun j hj => hy i j (fun h => hj h.2)
      simp [cylLaw, hi, cubeMass, freeCount_cubeOf, hω i hi, hin]
    have h2 : ∏ i ∈ ω.1ᶜ, cylLaw ℓ ω x i (y i) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hi' : i ∉ ω.1 := mem_compl.mp hi
      have : y i = x i := funext fun j => hy i j (fun h => hi' h.1)
      simp [cylLaw, hi', this]
    rw [h1, h2, mul_one]
  · rw [mem_cyl] at hy
    simp only [not_forall] at hy
    obtain ⟨i, j, hf, hne⟩ := hy
    refine prod_eq_zero (mem_univ i) ?_
    by_cases hi : i ∈ ω.1
    · have hj : j ∉ ω.2 i := fun h => hf ⟨hi, h⟩
      have hnin : ¬ inCube (cubeOf (ω.2 i) (x i)) (y i) := by
        rw [inCube_cubeOf]; intro h; exact hne (h j hj)
      simp [cylLaw, hi, cubeMass, hnin]
    · have : y i ≠ x i := fun h => hne (by rw [h])
      simp [cylLaw, hi, this]

/-- Cylinder averages are averages against the row laws. -/
theorem expect_cyl {ℓ : ℕ} {ω : Mask b B} (hω : ω.Exact ℓ) (x : Tuple b B) (f : Tuple b B → ℝ) :
    (𝔼 y ∈ cyl ω x, f y) = ∑ y, drawMass (cylLaw ℓ ω x) y * f y := by
  have hsum : ∑ y, drawMass (cylLaw ℓ ω x) y = 1 := by
    convert drawMass_sum (cylLaw ℓ ω x) (cylLaw_sum hω x)
  simp only [drawMass_cylLaw hω, ite_mul, zero_mul] at hsum ⊢
  rw [sum_ite, sum_const_zero, add_zero] at hsum ⊢
  rw [sum_const, nsmul_eq_mul] at hsum
  have hc : ((univ.filter fun y => y ∈ cyl ω x).card : ℝ) = (cyl ω x).card := by
    congr 2; ext; simp
  rw [hc] at hsum
  have hfilt : (univ.filter fun y => y ∈ cyl ω x) = cyl ω x := by ext; simp
  rw [hfilt, expect_eq_sum_div_card, ← mul_sum, div_eq_inv_mul]
  congr 1
  have hne : ((cyl ω x).card : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hsum; exact zero_ne_one hsum
  exact (eq_inv_of_mul_eq_one_right hsum).symm

/-- The parameters of the weight: `ℓ = 4 clog₂ b` and `n = 8B/b² + 1`. -/
def ellOf (b : ℕ) : ℕ := 4 * Nat.clog 2 b

def nOf (b B : ℕ) : ℕ := 8 * B / b ^ 2 + 1

theorem pow_ellOf (b : ℕ) : b ^ 4 ≤ 2 ^ ellOf b := by
  unfold ellOf
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) b) 4

theorem one_le_ellOf {b : ℕ} (hb : 2 ≤ b) : 1 ≤ ellOf b := by
  unfold ellOf
  have : 0 < Nat.clog 2 b := Nat.clog_pos (by norm_num) hb
  omega

theorem nOf_spec (b B : ℕ) (hb : 1 ≤ b) : 8 * B ≤ nOf b B * b ^ 2 := by
  unfold nOf
  have h := Nat.lt_div_mul_add (a := 8 * B) (b := b ^ 2) (by positivity)
  nlinarith

/-- **Cylinder atom bound**: `E[1[S_G = T]/W₀ | cyl] ≤ e^m b^(-m)`. -/
theorem cyl_atom_le (hb : 2 ≤ b) (hB : 1 ≤ B) {ω : Mask b B} (hω : ω.Exact (ellOf b))
    (x : Tuple b B) (T : Finset (Word b)) :
    fiberAtom (cyl ω x) ω.1 (weight0 b B (ellOf b) (nOf b B)) T ≤
      exp ω.1.card / (b : ℝ) ^ ω.1.card := by
  set ℓ := ellOf b
  rw [fiberAtom, expect_cyl hω]
  obtain ⟨κ, hκ⟩ := exists_hfun_cover b B ℓ (nOf b B) (by omega) hB (one_le_ellOf hb)
    (pow_ellOf b) (nOf_spec b B (by omega)) ω.1 (fun i => cubeOf (ω.2 i) (x i))
  have hWb : ∀ y : Tuple b B, 0 < drawMass (cylLaw ℓ ω x) y →
      (b : ℝ) ^ (ω.1.card - (ω.1.image y).card) *
        ∏ z ∈ ω.1.image y, max 1 ((b : ℝ) * load (cylLaw ℓ ω x) ω.1 z) ≤
        weight0 b B ℓ (nOf b B) y := by
    intro y _
    have hload : ∀ z, load (cylLaw ℓ ω x) ω.1 z = ∑ i ∈ ω.1, cubeMass ℓ (cubeOf (ω.2 i) (x i)) z :=
      fun z => sum_congr rfl fun i hi => by simp [cylLaw, hi]
    have hh : ∀ z, max 1 ((b : ℝ) * load (cylLaw ℓ ω x) ω.1 z) ≤ hfun b B ℓ (nOf b B) κ z := by
      intro z
      rw [hload]
      exact max_le (one_le_hfun _ _ _ _ _ _) (hκ z)
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have hphi := phiW_ge (β := (b : ℝ)) (h := hfun b B ℓ (nOf b B) κ) hb1
      (fun z => one_le_hfun _ _ _ _ _ z) ω.1 y
    have key : (b : ℝ) ^ (ω.1.card - (ω.1.image y).card) *
        ∏ z ∈ ω.1.image y, max 1 ((b : ℝ) * load (cylLaw ℓ ω x) ω.1 z) ≤
        weight0 b B ℓ (nOf b B) y := by
      calc (b : ℝ) ^ (ω.1.card - (ω.1.image y).card) *
            ∏ z ∈ ω.1.image y, max 1 ((b : ℝ) * load (cylLaw ℓ ω x) ω.1 z)
          ≤ (b : ℝ) ^ (ω.1.card - (ω.1.image y).card) *
            ∏ z ∈ ω.1.image y, hfun b B ℓ (nOf b B) κ z :=
            mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun z _ => zero_le_one.trans (le_max_left _ _))
              fun z _ => hh z) (by positivity)
        _ ≤ phiW (b : ℝ) (hfun b B ℓ (nOf b B) κ) y :=
            hphi
        _ ≤ weight0 b B ℓ (nOf b B) y := by
            unfold weight0
            exact single_le_sum (f := fun κ => phiW (b : ℝ) (hfun b B ℓ (nOf b B) κ) y)
              (fun κ _ => phiW_nonneg (Nat.cast_nonneg b)
                (fun z => zero_le_one.trans (one_le_hfun _ _ _ _ _ z)) y) (mem_univ κ)
    exact key
  have h := atom_le (cylLaw ℓ ω x) (cylLaw_nonneg ℓ ω x) (cylLaw_sum hω x) ω.1
    (weight0 b B ℓ (nOf b B)) b (by exact_mod_cast (by omega : 1 ≤ b)) hWb T
  convert h

/-- The normalized cylinder polynomial: degree at most `|G|` and squared norm at most
`e^m b^(-m)`. -/
theorem cyl_zCoeff (hb : 2 ≤ b) (hB : 1 ≤ B) {ω : Mask b B} (hω : ω.Exact (ellOf b))
    (x : Tuple b B) {U : Type*} (U₀ : Tuple b B → U) (u : U) :
    (∀ T : Finset (Word b), ω.1.card < T.card →
      zCoeff (cyl ω x) ω.1 (weight0 b B (ellOf b) (nOf b B)) U₀ u T = 0) ∧
    ∑ T, zCoeff (cyl ω x) ω.1 (weight0 b B (ellOf b) (nOf b B)) U₀ u T ^ 2 ≤
      exp ω.1.card / (b : ℝ) ^ ω.1.card :=
  ⟨fun T hT => zCoeff_degree _ _ _ _ _ T hT,
    zCoeff_sq_sum_le _ _ _ (weight0_pos b B _ _ (by omega)) U₀ u
      (fun T => cyl_atom_le hb hB hω x T)⟩

end

end ReadPrice

end SelectiveLookup

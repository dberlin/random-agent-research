module

public import DenseHCAdvance

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

/-- A fixed number of finite growth steps; chosen before the separation ratio. -/
noncomputable def coeff (B : ℝ) (s R : ℕ) : ℕ → ℝ
  | 0 => B
  | t + 1 => coeff B s R t + R * (s + coeff B s R t)

variable {B A C κ H η σ n L u v : ℝ} {s K R : ℕ}

theorem coeff_nonneg (hb : 0 ≤ B) (s R t : ℕ) : 0 ≤ coeff B s R t := by
  induction t with
  | zero => exact hb
  | succ t ih =>
    rw [coeff]
    exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) ih))

theorem coeff_mono (hb : 0 ≤ B) (s R : ℕ) : Monotone (coeff B s R) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [coeff]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) (coeff_nonneg hb s R t)))

theorem coeff_step (hb : 0 ≤ B) (h : A ≤ coeff B s R t * v) (le : v ≤ u) :
    A + R * (s * u + A) ≤ coeff B s R (t + 1) * u := by
  have maxA := h.trans (mul_le_mul_of_nonneg_left le (coeff_nonneg hb s R t))
  rw [coeff]
  linarith only [maxA,mul_le_mul_of_nonneg_left maxA (Nat.cast_nonneg R)]

noncomputable def linearLoss (A C : ℝ) (s K R : ℕ) :=
  2 * (3 * A + K * (2 * (R : ℝ))) + s + C * (3 * A + 2 * R)

noncomputable def squareLoss (A C : ℝ) := C * (2 * A) * (2 * A)

structure Separation (A C κ H σ : ℝ) (s K R : ℕ) : Prop where
  coeffPos : 0 < A
  cap : 0 ≤ C
  reserve : 0 < κ
  big : 1 < H
  sparse : 0 < σ
  left : 4 * linearLoss A C s K R ≤ κ * H
  right : 4 * squareLoss A C * H ^ s * σ ≤ κ

theorem Separation.fits (sep : Separation A C κ H σ s K R) (hn : 0 < n)
    (hv : 1 ≤ v) (gap : H * v ≤ L) (span : u ≤ L * H ^ s) (hu : 0 ≤ u) (small : u ≤ σ * n) :
    Fits C κ L (3 * A * v) (A * u) (s * v) n K R := by
  have nnv : 0 ≤ v := by linarith
  have posL : 0 ≤ L := (mul_nonneg (by linarith [sep.big] : 0 ≤ H) nnv).trans gap
  have sq : 0 ≤ squareLoss A C := mul_nonneg (mul_nonneg sep.cap
    (mul_nonneg (by norm_num) sep.coeffPos.le)) (mul_nonneg (by norm_num) sep.coeffPos.le)
  have linear : 2 * (3 * A * v + K * (2 * (R : ℝ))) + s * v +
      C * (3 * A * v + 2 * R) ≤ κ * L / 4 := by
    have e := mul_le_mul_of_nonneg_right sep.left nnv
    unfold linearLoss at e
    linarith only [e,mul_le_mul_of_nonneg_left gap sep.reserve.le,
      mul_le_mul_of_nonneg_left hv (mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg R) :
        (0 : ℝ) ≤ K * R),mul_le_mul_of_nonneg_left hv (mul_nonneg sep.cap (Nat.cast_nonneg R))]
  have box : C * (2 * (A * u)) * (2 * (A * u)) / n ≤ κ * L / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn).mpr
    have pair := mul_le_mul span small hu (hu.trans span)
    have h1 := mul_le_mul_of_nonneg_left pair sq
    have h2 := mul_le_mul_of_nonneg_right sep.right (mul_nonneg posL hn.le)
    unfold squareLoss at h1 h2
    linarith only [h1,h2]
  unfold Fits
  linarith only [linear,box]

/-- The choice of H depends on the expansion reserve and combinatorial
constants only. In particular it does not use η, the later robustness scale. -/
theorem choose_separation (ha : 0 < A) (hc : 0 ≤ C) (hk : 0 < κ)
    (s K R : ℕ) (minH : ℝ) : ∃ H : ℕ, minH < (H : ℝ) ∧ 1 < H ∧
    ∀ η : ℝ, 0 < η → ∃ σ, Separation A C κ H σ s K R ∧ A * σ ≤ η := by
  obtain ⟨H,hH⟩ := exists_nat_gt (max minH (max 1 (4 * linearLoss A C s K R / κ)))
  obtain ⟨hmin,hm⟩ := max_lt_iff.mp hH
  obtain ⟨one,hl⟩ := max_lt_iff.mp hm
  have left := (div_lt_iff₀ hk).mp hl
  refine ⟨H,hmin,by exact_mod_cast one,?_⟩
  intro η he
  let D := 4 * squareLoss A C * (H : ℝ) ^ s
  have dr : 0 < max D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let σ := min (η / A) (κ / max D 1)
  have sp : 0 < σ := lt_min (div_pos he ha) (div_pos hk dr)
  have right : D * σ ≤ κ := by
    apply le_trans (mul_le_mul_of_nonneg_right (le_max_left D 1) sp.le)
    rw [mul_comm]
    exact (le_div_iff₀ dr).mp (min_le_right _ _)
  refine ⟨σ,⟨ha,hc,hk,one,sp,by linarith,right⟩,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ ha).mp (min_le_left _ _)

end DenseHC.Factor

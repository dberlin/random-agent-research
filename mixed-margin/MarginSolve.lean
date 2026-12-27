module

public import MarginGram
public import MarginTransfer
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace MixedMargin.Solve

open Finset Gram

variable {I J D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
variable {P : I → D → ℝ} {H G A : I → J → ℝ} {g α τ δ : ℝ} {j : J}

/-- Cauchy on each row of the perturbation, then on its pairing with the solution. -/
theorem gap_bound {c b : D → ℝ} (hc : ∀ u, ∑ v, C P G j u v * c v = b u) (g : ℝ) :
    (g - √(gramSq P G g j)) * √(∑ u, c u ^ 2) ≤ √(∑ u, b u ^ 2) := by
  let r := fun u => g * c u - b u
  have hr : ∑ u, r u ^ 2 ≤ gramSq P G g j * ∑ v, c v ^ 2 := by
    unfold gramSq
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    have he : -r u = ∑ v, (C P G j u v - (if u = v then g else 0)) * c v := by
      simp [r, sub_mul, sum_sub_distrib, hc, ite_mul]
    rw [← neg_sq (r u), he]
    exact sum_mul_sq_le_sq_mul_sq univ _ _
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_mul (show 0 ≤ gramSq P G g j from
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)] at hs
  have ht : g * (∑ u, c u ^ 2) ≤
      (√(∑ u, b u ^ 2) + √(gramSq P G g j) * √(∑ u, c u ^ 2)) * √(∑ u, c u ^ 2) := by
    rw [add_mul]
    calc
      _ = (∑ u, b u * c u) + ∑ u, r u * c u := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by unfold r; ring
      _ ≤ _ := add_le_add (Real.sum_mul_le_sqrt_mul_sqrt univ b c)
        ((Real.sum_mul_le_sqrt_mul_sqrt univ r c).trans
          (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)))
  rcases (Real.sqrt_nonneg (∑ u, c u ^ 2)).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]; exact Real.sqrt_nonneg _
  have he := Real.sq_sqrt (show 0 ≤ ∑ u, c u ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [ht, congrArg (g * ·) he]

/-- A strict Frobenius gap makes the column Gram operator bijective. -/
theorem gram_bijective (gap : √(gramSq P G g j) < g) :
    Function.Bijective (fun c : D → ℝ => fun u => ∑ v, C P G j u v * c v) := by
  let L : (D → ℝ) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun c u => ∑ v, C P G j u v * c v
      map_add' := by intro x y; funext u; simp [mul_add, sum_add_distrib]
      map_smul' := by intro a x; funext u; simp [mul_sum, mul_left_comm] }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro c hc
    have hb := gap_bound (P := P) (G := G) (j := j) (c := c) (b := 0)
      (fun u => congrFun hc u) g
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, Real.sqrt_zero] at hb
    funext u
    change c u = 0
    by_contra hu
    have hp : 0 < ∑ v, c v ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
      ⟨u, mem_univ _, sq_pos_of_ne_zero hu⟩
    exact (mul_pos (sub_pos.mpr gap) (Real.sqrt_pos_of_pos hp)).not_ge hb
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- The strict complement of `Gram.bad_card` gives a uniformly small correction. -/
theorem good_solution (cap : ∀ i, ∑ u, P i u ^ 2 ≤ τ) (hd : 0 < δ)
    (good : √(gramSq P G g j) + √τ * √(∑ u, a P H G α j u ^ 2) / δ < g) :
    ∃ c : D → ℝ, (∀ u, ∑ v, C P G j u v * c v = a P H G α j u) ∧
      ∀ i, |∑ v, P i v * c v| < δ := by
  have hlt : √τ * √(∑ u, a P H G α j u ^ 2) / δ < g - √(gramSq P G g j) := by
    linarith only [good]
  have hp := lt_of_le_of_lt (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)) hd.le) hlt
  obtain ⟨c, hc⟩ := (gram_bijective (sub_pos.mp hp)).2 (a P H G α j)
  have he : ∀ u, ∑ v, C P G j u v * c v = a P H G α j u := fun u => congrFun hc u
  refine ⟨c, he, fun i => ?_⟩
  have hs := Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ (P i) c)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at hs
  refine lt_of_le_of_lt (hs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (cap i))
    (Real.sqrt_nonneg _))) ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_left_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (gap_bound he g) (Real.sqrt_nonneg τ))
    ((div_lt_iff₀ hd).mp hlt)

variable [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
variable {W : I → ℝ} {E : Finset I} {s : Finset J}

/-- Signed transfer with only the exclusion test on retained columns. -/
theorem corrected_mean_le (hH : ∀ i j, H i j = 0 ∨ H i j = 1)
    (hG : ∀ i j, G i j = 0 ∨ G i j = 1) (hA : ∀ i j, H i j = 1 → A i j ≤ 1)
    (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1) (hfix : ∀ i ∈ Eᶜ, W i = 1)
    (cap : ∀ i, ∑ u, P i u ^ 2 ≤ τ) (hd : 0 < δ) (ha : δ ≤ α)
    (hspan : ∀ j ∈ sᶜ, ∃ x : D → ℝ, ∀ i, W i * A i j = ∑ u, P i u * x u)
    (good : ∀ j ∈ sᶜ, √(gramSq P G g j) + √τ * √(∑ u, a P H G α j u ^ 2) / δ < g) :
    (∑ i, ∑ j, H i j * A i j) / ((Fintype.card I : ℝ) * Fintype.card J) ≤
      (E.card : ℝ) / Fintype.card I + (s.card : ℝ) / Fintype.card J +
      (α + δ) * ((∑ i, ∑ j, G i j * max (A i j) 0) / ((Fintype.card I : ℝ) * Fintype.card J)) := by
  refine Transfer.corrected_mean_le hH hG hA hW hfix P α δ
    (add_nonneg (hd.le.trans ha) hd.le) hspan fun j hj => ?_
  obtain ⟨c, hc, hw⟩ := good_solution cap hd (good j hj)
  refine ⟨c, hc, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := abs_lt.mp (hw i)
  constructor <;> linarith only [hl, hu, ha]

end MixedMargin.Solve

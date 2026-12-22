import Endpoint
import Neumann

/-!
# The dual bound

For `0 < λ < 1/2` put `φ(λ) = (1 - 2λ)^(1 - 2λ) (2λ)^(2λ)`.

* `holder_two`: `∑ x_i^θ y_i^(1-θ) ≤ (∑ x_i)^θ (∑ y_i)^(1-θ)` for `0 < θ < 1`.
* `two_point_max`: `a^θ (1 - a)^(1-θ) ≤ θ^θ (1 - θ)^(1-θ)` on `[0, 1]`.
* `rpow_split`: the termwise identity used in the Hölder step.
* `dual_abstract` (abstract form): if `S` is symmetric positive semidefinite with absolute column
  sums at most one and `δ v + (1 - δ) S v = e_{i₀}`, then
  `‖v‖₁ ≤ |ι|^λ / (δ - (1 - δ) φ(λ))` whenever the denominator is positive.
* `wnorm_inv_dual`: for real `g ≥ δ` on `𝔽₂^d` with `A(g) ≤ 1`,
  `A(1/g) ≤ 2^(λd) / (δ - (1 - δ) φ(λ))`.
* `dual_half_arith`, `wnorm_inv_le_half_floor`: with `λ = 1/d`, `d ≥ 16` and `δ ≥ 1/2`,
  `A(1/g) ≤ 8d / (3 ln(d/2))`.
* `wnorm_inv_quarter`: with `λ = 1/4`, `A(1/g) ≤ 2^(d/4) / ((3δ - 1)/2)` for `1/3 < δ < 1`.
* `charge_budget`, `sigma_lower_phi`, `dual_of_sigma`: the proof of `dual_abstract` split into the
  budget, the Hölder step, and the pairing with the comparison of norms.
* `psi_pointwise`: for `p, q ≥ 0`, `p^λ q^(1-λ) + q^λ p^(1-λ) - 2√(pq) ≤ Ψ (p + q + 2√(pq))`
  whenever `Ψ ≥ 0` and `(t^(1-λ) - t^λ)^2 ≤ Ψ (1 + t)^2` for all `t ≥ 1`.
* `sigma_lower_psi`, `dual_abstract_psi`, `wnorm_inv_dual_psi`: the improved dual bound with `Ψ`
  in place of `φ(λ)` (abstract form and on the cube).
* `sixth_identity`, `psi_sixth`, `psi_sixth_attained`, `wnorm_inv_sixth`: `Ψ(1/6) = 1/4` and the
  bound `A(1/g) ≤ 2^(d/6) / (δ - (1 - δ)/4)` for `δ > 1/5`.
* `quarter_identity`, `psi_quarter`, `wnorm_inv_quarter_psi`: `Ψ(1/4) ≤ 1/8` and the bound
  `A(1/g) ≤ 2^(d/4) / (δ - (1 - δ)/8)` for `δ > 1/9`.
-/

namespace WalshInverseNorm

open Finset

/-- **Two-term Hölder inequality.** -/
theorem holder_two {κ : Type*} (s : Finset κ) (x y : κ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 1) :
    ∑ i ∈ s, x i ^ θ * y i ^ (1 - θ) ≤ (∑ i ∈ s, x i) ^ θ * (∑ i ∈ s, y i) ^ (1 - θ) := by
  set X := ∑ i ∈ s, x i with hXdef
  set Y := ∑ i ∈ s, y i with hYdef
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i _ => hx i)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun i _ => hy i)
  have hθ' : 0 < 1 - θ := by linarith
  rcases hX0.eq_or_lt with hX | hX
  · have hxi : ∀ i ∈ s, x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hX.symm
    rw [Finset.sum_eq_zero (fun i hi => by rw [hxi i hi, Real.zero_rpow h0.ne', zero_mul])]
    positivity
  rcases hY0.eq_or_lt with hY | hY
  · have hyi : ∀ i ∈ s, y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp hY.symm
    rw [Finset.sum_eq_zero (fun i hi => by rw [hyi i hi, Real.zero_rpow hθ'.ne', mul_zero])]
    positivity
  have pX : 0 < X ^ θ := Real.rpow_pos_of_pos hX _
  have pY : 0 < Y ^ (1 - θ) := Real.rpow_pos_of_pos hY _
  have key : ∀ i ∈ s, x i ^ θ * y i ^ (1 - θ) ≤
      X ^ θ * Y ^ (1 - θ) * (θ * (x i / X) + (1 - θ) * (y i / Y)) := by
    intro i _
    have amgm := Real.geom_mean_le_arith_mean2_weighted h0.le hθ'.le
      (div_nonneg (hx i) hX.le) (div_nonneg (hy i) hY.le) (by ring)
    have e : x i ^ θ * y i ^ (1 - θ) =
        X ^ θ * Y ^ (1 - θ) * ((x i / X) ^ θ * (y i / Y) ^ (1 - θ)) := by
      rw [Real.div_rpow (hx i) hX.le, Real.div_rpow (hy i) hY.le]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left amgm (by positivity)
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_div, ← Finset.sum_div, ← hXdef, ← hYdef, div_self hX.ne', div_self hY.ne']
  ring

/-- **The two-point maximum.** -/
theorem two_point_max (a θ : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h0 : 0 < θ) (h1 : θ < 1) :
    a ^ θ * (1 - a) ^ (1 - θ) ≤ θ ^ θ * (1 - θ) ^ (1 - θ) := by
  have hθ' : 0 < 1 - θ := by linarith
  have amgm := Real.geom_mean_le_arith_mean2_weighted h0.le hθ'.le
    (div_nonneg ha0 h0.le) (div_nonneg (by linarith : 0 ≤ 1 - a) hθ'.le) (by ring)
  rw [Real.div_rpow ha0 h0.le, Real.div_rpow (by linarith) hθ'.le] at amgm
  have e : θ * (a / θ) + (1 - θ) * ((1 - a) / (1 - θ)) = 1 := by field_simp; ring
  rw [e] at amgm
  have p1 : 0 < θ ^ θ := Real.rpow_pos_of_pos h0 _
  have p2 : 0 < (1 - θ) ^ (1 - θ) := Real.rpow_pos_of_pos hθ' _
  rw [div_mul_div_comm, div_le_one (by positivity)] at amgm
  exact amgm

/-- `φ(λ) = (1 - 2λ)^(1 - 2λ) (2λ)^(2λ)`. -/
noncomputable def phiL (lam : ℝ) : ℝ := (1 - 2 * lam) ^ (1 - 2 * lam) * (2 * lam) ^ (2 * lam)

lemma phiL_nonneg (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1 / 2) : 0 ≤ phiL lam := by
  unfold phiL
  have : 0 ≤ 1 - 2 * lam := by linarith
  positivity

/-- The termwise identity behind the Hölder step. -/
lemma rpow_split (T Pi Pj lam : ℝ) (hT : 0 ≤ T) (hi : 0 ≤ Pi) (hj : 0 ≤ Pj) (hl0 : 0 < lam)
    (hl1 : lam < 1 / 2) :
    (T * Pj) ^ (1 - 2 * lam) * (T * (Real.sqrt Pi * Real.sqrt Pj)) ^ (2 * lam) =
      T * (Pi ^ lam * Pj ^ (1 - lam)) := by
  have a1 : Real.sqrt Pi ^ (2 * lam) = Pi ^ lam := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hi]; congr 1; ring
  have a2 : Real.sqrt Pj ^ (2 * lam) = Pj ^ lam := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hj]; congr 1; ring
  have a3 : T ^ (1 - 2 * lam) * T ^ (2 * lam) = T := by
    rw [← Real.rpow_add' hT (by norm_num), show 1 - 2 * lam + 2 * lam = 1 by ring, Real.rpow_one]
  have a4 : Pj ^ (1 - 2 * lam) * Pj ^ lam = Pj ^ (1 - lam) := by
    have hne : 1 - 2 * lam + lam ≠ 0 := by
      have : (0:ℝ) < 1 - 2 * lam + lam := by linarith
      exact this.ne'
    rw [← Real.rpow_add' hj hne]; congr 1; ring
  rw [Real.mul_rpow hT hj, Real.mul_rpow hT (by positivity),
    Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), a1, a2]
  calc T ^ (1 - 2 * lam) * Pj ^ (1 - 2 * lam) * (T ^ (2 * lam) * (Pi ^ lam * Pj ^ lam))
      = (T ^ (1 - 2 * lam) * T ^ (2 * lam)) * (Pi ^ lam * (Pj ^ (1 - 2 * lam) * Pj ^ lam)) := by
        ring
    _ = T * (Pi ^ lam * Pj ^ (1 - lam)) := by rw [a3, a4]

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- Positive part of a matrix entry. -/
noncomputable def tPos (T : ι → ι → ℝ) (i j : ι) : ℝ := max (T i j) 0

/-- Negative part of a matrix entry. -/
noncomputable def tNeg (T : ι → ι → ℝ) (i j : ι) : ℝ := max (-T i j) 0

lemma tPos_nonneg (T : ι → ι → ℝ) (i j : ι) : 0 ≤ tPos T i j := le_max_right _ _

lemma tNeg_nonneg (T : ι → ι → ℝ) (i j : ι) : 0 ≤ tNeg T i j := le_max_right _ _

lemma tPos_sub_tNeg (T : ι → ι → ℝ) (i j : ι) : T i j = tPos T i j - tNeg T i j := by
  unfold tPos tNeg
  rcases le_total 0 (T i j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma abs_eq_tPos_add_tNeg (T : ι → ι → ℝ) (i j : ι) : |T i j| = tPos T i j + tNeg T i j := by
  unfold tPos tNeg
  rcases le_total 0 (T i j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

lemma rpow_comp (p lam : ℝ) (hp : 0 ≤ p) : p ^ lam * p ^ (1 - lam) = p := by
  rw [← Real.rpow_add' hp (by rw [show lam + (1 - lam) = (1:ℝ) by ring]; exact one_ne_zero),
    show lam + (1 - lam) = (1:ℝ) by ring, Real.rpow_one]

/-- **The charge budget.** For `T` symmetric positive semidefinite with absolute column sums at
most one and a probability vector `P`: `∑ T_ij √(P_i P_j) ≥ 0` and `b + a ≤ 1`, where
`a = ∑ T⁻_ij P_j` and `b = ∑ T⁻_ij √(P_i P_j)`. -/
lemma charge_budget (T : ι → ι → ℝ) (P : ι → ℝ) (hTsymm : ∀ i j, T i j = T j i)
    (hTpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * T i j)
    (hcol : ∀ j, ∑ i, |T i j| ≤ 1) (hP0 : ∀ i, 0 ≤ P i) (hPsum : ∑ i, P i = 1) :
    0 ≤ ∑ i, ∑ j, T i j * (Real.sqrt (P i) * Real.sqrt (P j)) ∧
    ∑ i, ∑ j, tNeg T i j * (Real.sqrt (P i) * Real.sqrt (P j)) +
      ∑ i, ∑ j, tNeg T i j * P j ≤ 1 := by
  set u : ι → ℝ := fun i => Real.sqrt (P i) with hu
  have hu2 : ∀ i, u i * u i = P i := fun i => Real.mul_self_sqrt (hP0 i)
  have hq : 0 ≤ ∑ i, ∑ j, T i j * (u i * u j) := by
    refine (hTpsd u).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  refine ⟨hq, ?_⟩
  have e1 : ∑ i, ∑ j, T i j * (u i * u j) =
      ∑ i, ∑ j, tPos T i j * (u i * u j) - ∑ i, ∑ j, tNeg T i j * (u i * u j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [tPos_sub_tNeg T i j]; ring)
  have hTpsymm : ∀ i j, tPos T i j = tPos T j i := by intro i j; unfold tPos; rw [hTsymm]
  have e2 : ∑ i, ∑ j, tPos T i j * (u i * u j) ≤ ∑ i, ∑ j, tPos T i j * P j := by
    have h1 : ∑ i, ∑ j, tPos T i j * (u i * u j) ≤
        ∑ i, ∑ j, tPos T i j * ((P i + P j) / 2) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      refine mul_le_mul_of_nonneg_left ?_ (tPos_nonneg T i j)
      rw [← hu2 i, ← hu2 j]; nlinarith [sq_nonneg (u i - u j)]
    have h2 : ∑ i, ∑ j, tPos T i j * P i = ∑ i, ∑ j, tPos T i j * P j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
        rw [hTpsymm]))
    have h3 : ∑ i, ∑ j, tPos T i j * ((P i + P j) / 2) =
        (∑ i, ∑ j, tPos T i j * P i + ∑ i, ∑ j, tPos T i j * P j) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h3, h2] at h1; linarith
  have e3 : ∑ i, ∑ j, tPos T i j * P j + ∑ i, ∑ j, tNeg T i j * P j ≤ 1 := by
    have : ∑ i, ∑ j, tPos T i j * P j + ∑ i, ∑ j, tNeg T i j * P j =
        ∑ j, P j * ∑ i, |T i j| := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [abs_eq_tPos_add_tNeg]; ring)
    rw [this]
    calc ∑ j, P j * ∑ i, |T i j| ≤ ∑ j, P j * 1 :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcol j) (hP0 j))
      _ = 1 := by simp [hPsum]
  linarith

/-- **The lower bound by `φ(λ)`** (the Hölder step of Theorem 1, abstract form). -/
theorem sigma_lower_phi (T : ι → ι → ℝ) (P : ι → ℝ) (lam : ℝ) (hl0 : 0 < lam)
    (hl1 : lam < 1 / 2) (hTsymm : ∀ i j, T i j = T j i)
    (hTpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * T i j)
    (hcol : ∀ j, ∑ i, |T i j| ≤ 1) (hP0 : ∀ i, 0 ≤ P i) (hPsum : ∑ i, P i = 1) :
    -phiL lam ≤ ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)) := by
  obtain ⟨-, hab⟩ := charge_budget T P hTsymm hTpsd hcol hP0 hPsum
  have hu0 : ∀ i, 0 ≤ Real.sqrt (P i) := fun i => Real.sqrt_nonneg _
  set a := ∑ i, ∑ j, tNeg T i j * P j with ha
  set bb := ∑ i, ∑ j, tNeg T i j * (Real.sqrt (P i) * Real.sqrt (P j)) with hbb
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (tNeg_nonneg T i j) (hP0 j)))
  have hb0 : 0 ≤ bb := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (tNeg_nonneg T i j) (mul_nonneg (hu0 i) (hu0 j))))
  have hb1 : bb ≤ 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hhold : ∑ i, ∑ j, tNeg T i j * (P i ^ lam * P j ^ (1 - lam)) ≤ phiL lam := by
    have e : ∀ i j, tNeg T i j * (P i ^ lam * P j ^ (1 - lam)) =
        (tNeg T i j * P j) ^ (1 - 2 * lam) *
          (tNeg T i j * (Real.sqrt (P i) * Real.sqrt (P j))) ^ (1 - (1 - 2 * lam)) := by
      intro i j
      rw [show 1 - (1 - 2 * lam) = 2 * lam by ring]
      exact (rpow_split (tNeg T i j) (P i) (P j) lam (tNeg_nonneg T i j) (hP0 i) (hP0 j)
        hl0 hl1).symm
    have hH := holder_two (Finset.univ ×ˢ Finset.univ : Finset (ι × ι))
      (fun p => tNeg T p.1 p.2 * P p.2)
      (fun p => tNeg T p.1 p.2 * (Real.sqrt (P p.1) * Real.sqrt (P p.2)))
      (fun p => mul_nonneg (tNeg_nonneg T _ _) (hP0 _))
      (fun p => mul_nonneg (tNeg_nonneg T _ _) (mul_nonneg (hu0 _) (hu0 _))) (1 - 2 * lam)
      (by linarith) (by linarith)
    simp only [Finset.sum_product] at hH
    simp_rw [e]
    refine hH.trans ?_
    rw [← ha, ← hbb, show 1 - (1 - 2 * lam) = 2 * lam by ring]
    calc a ^ (1 - 2 * lam) * bb ^ (2 * lam) ≤ a ^ (1 - 2 * lam) * (1 - a) ^ (2 * lam) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha0 _)
          exact Real.rpow_le_rpow hb0 hb1 (by linarith)
      _ ≤ phiL lam := by
          have := two_point_max a (1 - 2 * lam) ha0 ha1 (by linarith) (by linarith)
          rw [show 1 - (1 - 2 * lam) = 2 * lam by ring] at this
          exact this
  have e : ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)) =
      ∑ i, ∑ j, tPos T i j * (P i ^ lam * P j ^ (1 - lam)) -
        ∑ i, ∑ j, tNeg T i j * (P i ^ lam * P j ^ (1 - lam)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [tPos_sub_tNeg T i j]; ring)
  have hpos : 0 ≤ ∑ i, ∑ j, tPos T i j * (P i ^ lam * P j ^ (1 - lam)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (tPos_nonneg T i j)
      (mul_nonneg (Real.rpow_nonneg (hP0 i) _) (Real.rpow_nonneg (hP0 j) _))))
  linarith

/-- The pointwise inequality in the case `0 < q ≤ p`. -/
lemma psi_pointwise_aux (p q lam Ψ : ℝ) (hq : 0 < q) (hqp : q ≤ p)
    (hPsi : ∀ t : ℝ, 1 ≤ t → (t ^ (1 - lam) - t ^ lam) ^ 2 ≤ Ψ * (1 + t) ^ 2) :
    p ^ lam * q ^ (1 - lam) + q ^ lam * p ^ (1 - lam) - 2 * Real.sqrt (p * q) ≤
      Ψ * (p + q + 2 * Real.sqrt (p * q)) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt q := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.mpr hp
  have hy0 : 0 < y := by rw [hy]; exact Real.sqrt_pos.mpr hq
  have hpx : p = x * x := by rw [hx, Real.mul_self_sqrt hp.le]
  have hqy : q = y * y := by rw [hy, Real.mul_self_sqrt hq.le]
  have hyx : y ≤ x := by rw [hx, hy]; exact Real.sqrt_le_sqrt hqp
  have hsq : Real.sqrt (p * q) = x * y := by rw [Real.sqrt_mul hp.le, hx, hy]
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = x ^ (1 - lam) := ⟨_, rfl⟩
  obtain ⟨Xl, hXl⟩ : ∃ Xl, Xl = x ^ lam := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1, Y1 = y ^ (1 - lam) := ⟨_, rfl⟩
  obtain ⟨Yl, hYl⟩ : ∃ Yl, Yl = y ^ lam := ⟨_, rfl⟩
  have hY1p : 0 < Y1 := by rw [hY1]; exact Real.rpow_pos_of_pos hy0 _
  have hYlp : 0 < Yl := by rw [hYl]; exact Real.rpow_pos_of_pos hy0 _
  have hX : Xl * X1 = x := by rw [hXl, hX1]; exact rpow_comp x lam hx0.le
  have hY : Yl * Y1 = y := by rw [hYl, hY1]; exact rpow_comp y lam hy0.le
  have hpl : p ^ lam = Xl * Xl := by rw [hpx, Real.mul_rpow hx0.le hx0.le, hXl]
  have hp1 : p ^ (1 - lam) = X1 * X1 := by rw [hpx, Real.mul_rpow hx0.le hx0.le, hX1]
  have hql : q ^ lam = Yl * Yl := by rw [hqy, Real.mul_rpow hy0.le hy0.le, hYl]
  have hq1 : q ^ (1 - lam) = Y1 * Y1 := by rw [hqy, Real.mul_rpow hy0.le hy0.le, hY1]
  have ht : 1 ≤ x / y := by rw [le_div_iff₀ hy0]; linarith
  have h := hPsi (x / y) ht
  rw [Real.div_rpow hx0.le hy0.le, Real.div_rpow hx0.le hy0.le, ← hX1, ← hY1, ← hXl,
    ← hYl] at h
  have e1 : (X1 / Y1 - Xl / Yl) * y = X1 * Yl - Xl * Y1 := by
    rw [← hY]; field_simp
  have e2 : (1 + x / y) * y = y + x := by field_simp
  have key : (X1 * Yl - Xl * Y1) ^ 2 ≤ Ψ * (y + x) ^ 2 := by
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    have := mul_le_mul_of_nonneg_right h hy2
    calc (X1 * Yl - Xl * Y1) ^ 2 = (X1 / Y1 - Xl / Yl) ^ 2 * y ^ 2 := by rw [← e1]; ring
      _ ≤ Ψ * (1 + x / y) ^ 2 * y ^ 2 := this
      _ = Ψ * (y + x) ^ 2 := by rw [← e2]; ring
  rw [hpl, hp1, hql, hq1, hsq, hpx, hqy]
  calc Xl * Xl * (Y1 * Y1) + Yl * Yl * (X1 * X1) - 2 * (x * y) =
      (X1 * Yl - Xl * Y1) ^ 2 := by rw [← hX, ← hY]; ring
    _ ≤ Ψ * (y + x) ^ 2 := key
    _ = Ψ * (x * x + y * y + 2 * (x * y)) := by ring

/-- **The pointwise inequality behind `Ψ`.** If `0 ≤ Ψ` and
`(t^(1-λ) - t^λ)^2 ≤ Ψ (1 + t)^2` for all `t ≥ 1`, then for `p, q ≥ 0`
`p^λ q^(1-λ) + q^λ p^(1-λ) - 2 √(pq) ≤ Ψ (p + q + 2 √(pq))`. -/
theorem psi_pointwise (p q lam Ψ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hl0 : 0 < lam)
    (hl1 : lam < 1 / 2) (hΨ0 : 0 ≤ Ψ)
    (hPsi : ∀ t : ℝ, 1 ≤ t → (t ^ (1 - lam) - t ^ lam) ^ 2 ≤ Ψ * (1 + t) ^ 2) :
    p ^ lam * q ^ (1 - lam) + q ^ lam * p ^ (1 - lam) - 2 * Real.sqrt (p * q) ≤
      Ψ * (p + q + 2 * Real.sqrt (p * q)) := by
  have hl1' : (1 - lam) ≠ 0 := by
    have : 0 < 1 - lam := by linarith
    exact this.ne'
  have hrhs : 0 ≤ Ψ * (p + q + 2 * Real.sqrt (p * q)) := by positivity
  rcases hp.eq_or_lt with hp0 | hp0
  · subst hp0
    simp only [Real.zero_rpow hl0.ne', Real.zero_rpow hl1', zero_mul, mul_zero, Real.sqrt_zero]
    have := mul_nonneg hΨ0 hq
    linarith
  rcases hq.eq_or_lt with hq0 | hq0
  · subst hq0
    simp only [Real.zero_rpow hl0.ne', Real.zero_rpow hl1', zero_mul, mul_zero, Real.sqrt_zero]
    have := mul_nonneg hΨ0 hp
    linarith
  rcases le_total q p with h | h
  · exact psi_pointwise_aux p q lam Ψ hq0 h hPsi
  · have := psi_pointwise_aux q p lam Ψ hp0 h hPsi
    rw [mul_comm q p] at this
    linarith

/-- Arithmetic–geometric mean for the two mixed products. -/
lemma mixed_amgm (p q lam : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * (Real.sqrt p * Real.sqrt q) ≤ p ^ lam * q ^ (1 - lam) + q ^ lam * p ^ (1 - lam) := by
  obtain ⟨X, hXd⟩ : ∃ X, X = p ^ lam * q ^ (1 - lam) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = q ^ lam * p ^ (1 - lam) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXd]; exact mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hq _)
  have hY0 : 0 ≤ Y := by rw [hYd]; exact mul_nonneg (Real.rpow_nonneg hq _) (Real.rpow_nonneg hp _)
  have hXY : X * Y = p * q := by
    calc X * Y = (p ^ lam * p ^ (1 - lam)) * (q ^ lam * q ^ (1 - lam)) := by rw [hXd, hYd]; ring
      _ = p * q := by rw [rpow_comp _ _ hp, rpow_comp _ _ hq]
  have hr : Real.sqrt p * Real.sqrt q = Real.sqrt X * Real.sqrt Y := by
    rw [← Real.sqrt_mul hp, ← Real.sqrt_mul hX0, hXY]
  rw [← hXd, ← hYd, hr]
  nlinarith [sq_nonneg (Real.sqrt X - Real.sqrt Y), Real.sq_sqrt hX0, Real.sq_sqrt hY0]

/-- **The lower bound by `Ψ`** (abstract form of the improved dual bound). -/
theorem sigma_lower_psi (T : ι → ι → ℝ) (P : ι → ℝ) (lam Ψ : ℝ) (hl0 : 0 < lam)
    (hl1 : lam < 1 / 2) (hΨ0 : 0 ≤ Ψ)
    (hPsi : ∀ t : ℝ, 1 ≤ t → (t ^ (1 - lam) - t ^ lam) ^ 2 ≤ Ψ * (1 + t) ^ 2)
    (hTsymm : ∀ i j, T i j = T j i)
    (hTpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * T i j)
    (hcol : ∀ j, ∑ i, |T i j| ≤ 1) (hP0 : ∀ i, 0 ≤ P i) (hPsum : ∑ i, P i = 1) :
    -Ψ ≤ ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)) := by
  obtain ⟨hq, hab⟩ := charge_budget T P hTsymm hTpsd hcol hP0 hPsum
  have hTnsymm : ∀ i j, tNeg T i j = tNeg T j i := by intro i j; unfold tNeg; rw [hTsymm]
  have hswap : ∑ i, ∑ j, T i j * (P j ^ lam * P i ^ (1 - lam)) =
      ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hTsymm]))
  have hPi : ∑ i, ∑ j, tNeg T i j * P i = ∑ i, ∑ j, tNeg T i j * P j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      rw [hTnsymm]))
  have hterm : ∀ i j, 2 * (T i j * (Real.sqrt (P i) * Real.sqrt (P j))) -
      Ψ * (tNeg T i j * P i) - Ψ * (tNeg T i j * P j) -
      (2 * Ψ) * (tNeg T i j * (Real.sqrt (P i) * Real.sqrt (P j))) ≤
      T i j * (P i ^ lam * P j ^ (1 - lam)) + T i j * (P j ^ lam * P i ^ (1 - lam)) := by
    intro i j
    have hpt := psi_pointwise (P i) (P j) lam Ψ (hP0 i) (hP0 j) hl0 hl1 hΨ0 hPsi
    rw [Real.sqrt_mul (hP0 i)] at hpt
    have hamgm := mixed_amgm (P i) (P j) lam (hP0 i) (hP0 j)
    rcases le_total 0 (T i j) with hT | hT
    · have hn : tNeg T i j = 0 := by unfold tNeg; exact max_eq_right (by linarith)
      rw [hn]
      nlinarith [mul_le_mul_of_nonneg_left hamgm hT]
    · have hn : tNeg T i j = -T i j := by unfold tNeg; exact max_eq_left (by linarith)
      rw [hn]
      nlinarith [mul_le_mul_of_nonpos_left hpt hT]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm i j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [hswap, hPi] at hsum
  have hmul := mul_le_mul_of_nonneg_left hab hΨ0
  linarith

/-- **The dual bound from a lower bound on the paired sum** (abstract form). If every symmetric
positive semidefinite `T` with absolute column sums at most one and every probability vector `P`
satisfy `∑ T_ij P_i^λ P_j^(1-λ) ≥ -c`, and `(1 - δ) c < δ`, then
`‖v‖₁ ≤ |ι|^λ / (δ - (1 - δ) c)`. -/
theorem dual_of_sigma (S : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι) (δ lam c : ℝ)
    (hδ1 : δ < 1) (hl0 : 0 < lam) (hl1 : lam < 1 / 2)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hcol : ∀ j, ∑ i, |S i j| ≤ 1)
    (hres : ∀ i, δ * v i + (1 - δ) * ∑ j, S i j * v j = if i = i0 then 1 else 0)
    (hσ : ∀ (T : ι → ι → ℝ) (P : ι → ℝ), (∀ i j, T i j = T j i) →
      (∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * T i j) → (∀ j, ∑ i, |T i j| ≤ 1) →
      (∀ i, 0 ≤ P i) → ∑ i, P i = 1 → -c ≤ ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)))
    (hden : (1 - δ) * c < δ) :
    ∑ i, |v i| ≤ (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * c) := by
  have hθ0 : 0 < 1 - lam := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  -- signs and the conjugated matrix
  set s : ι → ℝ := fun i => if 0 ≤ v i then 1 else -1 with hs
  have hsv : ∀ i, s i * |v i| = v i := by
    intro i; simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hss : ∀ i, s i * s i = 1 := by intro i; simp only [s]; split_ifs <;> norm_num
  have hsabs : ∀ i, |s i| = 1 := by intro i; simp only [s]; split_ifs <;> norm_num
  have hs1 : ∀ i, s i ≤ 1 := by intro i; simp only [s]; split_ifs <;> norm_num
  set T : ι → ι → ℝ := fun i j => s i * S i j * s j with hT
  have hTabs : ∀ i j, |T i j| = |S i j| := by
    intro i j; simp only [T]; rw [abs_mul, abs_mul, hsabs, hsabs]; ring
  have hTsymm : ∀ i j, T i j = T j i := by intro i j; simp only [T]; rw [hSsymm]; ring
  have hTpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * T i j := by
    intro c
    have := hpsd (fun i => s i * c i)
    refine this.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [T]; ring
  have hTcol : ∀ j, ∑ i, |T i j| ≤ 1 := by
    intro j; simp_rw [hTabs]; exact hcol j
  -- the probability vector
  set x : ι → ℝ := fun i => |v i| ^ (1 - lam)⁻¹ with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => Real.rpow_nonneg (abs_nonneg _) _
  have hvx : ∀ i, |v i| = x i ^ (1 - lam) :=
    fun i => (Real.rpow_inv_rpow (abs_nonneg _) hθ0.ne').symm
  set W := ∑ i, x i with hWdef
  have hW : 0 < W := by
    by_contra hW0
    have hW0' : W = 0 := le_antisymm (not_lt.mp hW0) (Finset.sum_nonneg (fun i _ => hx0 i))
    have hxi : ∀ i, x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx0 i)).mp hW0' i (Finset.mem_univ i)
    have hvi : ∀ i, v i = 0 := by
      intro i; have := hvx i; rw [hxi i, Real.zero_rpow hθ0.ne'] at this
      exact abs_eq_zero.mp this
    have := hres i0
    simp [hvi] at this
  set P : ι → ℝ := fun i => x i / W with hPdef
  have hP0 : ∀ i, 0 ≤ P i := fun i => div_nonneg (hx0 i) hW.le
  have hPsum : ∑ i, P i = 1 := by simp only [P]; rw [← Finset.sum_div, ← hWdef, div_self hW.ne']
  have hP1 : ∀ i, P i ≤ 1 := fun i =>
    hPsum ▸ Finset.single_le_sum (f := P) (fun j _ => hP0 j) (Finset.mem_univ i)
  have hvP : ∀ i, |v i| = W ^ (1 - lam) * P i ^ (1 - lam) := by
    intro i; rw [hvx i, ← Real.mul_rpow hW.le (hP0 i)]; congr 1; simp only [P]; field_simp
  have hPP : ∀ i, P i ^ lam * P i ^ (1 - lam) = P i := fun i => rpow_comp (P i) lam (hP0 i)
  have hneg := hσ T P hTsymm hTpsd hTcol hP0 hPsum
  -- the pairing
  have hpair : W ^ (1 - lam) *
      (δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam))) ≤ 1 := by
    have h1 : ∑ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
        s i0 * P i0 ^ lam := by
      simp_rw [hres]; simp
    have h2 : ∑ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
        W ^ (1 - lam) * (δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam))) := by
      have t1 : ∀ i, s i * v i = |v i| := by
        intro i; conv_lhs => rw [← hsv i]
        rw [← mul_assoc, hss, one_mul]
      have t2 : ∀ i j, s i * (S i j * v j) = W ^ (1 - lam) * (T i j * P j ^ (1 - lam)) := by
        intro i j; conv_lhs => rw [← hsv j]
        rw [hvP j]; simp only [T]; ring
      have t3 : ∀ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
          W ^ (1 - lam) * (δ * P i + (1 - δ) * ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam))) := by
        intro i
        have e1 : s i * P i ^ lam * (δ * v i) = W ^ (1 - lam) * (δ * P i) := by
          rw [show s i * P i ^ lam * (δ * v i) = δ * P i ^ lam * (s i * v i) by ring, t1, hvP,
            show W ^ (1 - lam) * (δ * P i) =
              δ * W ^ (1 - lam) * (P i ^ lam * P i ^ (1 - lam)) by rw [hPP i]; ring]
          ring
        have e2 : s i * P i ^ lam * ((1 - δ) * ∑ j, S i j * v j) =
            W ^ (1 - lam) * ((1 - δ) * ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [show s i * P i ^ lam * ((1 - δ) * (S i j * v j)) =
            (1 - δ) * P i ^ lam * (s i * (S i j * v j)) by ring, t2]
          ring
        rw [mul_add, e1, e2, ← mul_add]
      simp_rw [t3]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hPsum,
        mul_one]
    rw [← h2, h1]
    calc s i0 * P i0 ^ lam ≤ 1 * P i0 ^ lam :=
          mul_le_mul_of_nonneg_right (hs1 i0) (Real.rpow_nonneg (hP0 i0) _)
      _ ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one (hP0 i0) (hP1 i0) hl0.le
  have hden' : 0 < δ - (1 - δ) * c := by linarith
  have hWθ : W ^ (1 - lam) ≤ 1 / (δ - (1 - δ) * c) := by
    rw [le_div_iff₀ hden']
    have hWθ0 : 0 ≤ W ^ (1 - lam) := Real.rpow_nonneg hW.le _
    have : δ - (1 - δ) * c ≤ δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ (1 - lam)) := by
      nlinarith
    nlinarith
  -- the final comparison
  have hsumP : ∑ i, P i ^ (1 - lam) ≤ (Fintype.card ι : ℝ) ^ lam := by
    have hH := holder_two Finset.univ P (fun _ => (1:ℝ)) hP0 (fun _ => zero_le_one) (1 - lam)
      hθ0 (by linarith)
    simp only [Real.one_rpow, mul_one, hPsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hH
    rw [show 1 - (1 - lam) = lam by ring] at hH
    simpa using hH
  calc ∑ i, |v i| = W ^ (1 - lam) * ∑ i, P i ^ (1 - lam) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hvP i)
    _ ≤ 1 / (δ - (1 - δ) * c) * (Fintype.card ι : ℝ) ^ lam :=
        mul_le_mul hWθ hsumP (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hP0 i) _))
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * c) := by ring

/-- **The dual bound** (abstract form). -/
theorem dual_abstract (S : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι) (δ lam : ℝ)
    (hδ1 : δ < 1) (hl0 : 0 < lam) (hl1 : lam < 1 / 2)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hcol : ∀ j, ∑ i, |S i j| ≤ 1)
    (hres : ∀ i, δ * v i + (1 - δ) * ∑ j, S i j * v j = if i = i0 then 1 else 0)
    (hden : (1 - δ) * phiL lam < δ) :
    ∑ i, |v i| ≤ (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * phiL lam) :=
  dual_of_sigma S v i0 δ lam (phiL lam) hδ1 hl0 hl1 hSsymm hpsd hcol hres
    (fun T P h1 h2 h3 h4 h5 => sigma_lower_phi T P lam hl0 hl1 h1 h2 h3 h4 h5) hden

/-- **The improved dual bound** (abstract form): as `dual_abstract`, with `φ(λ)` replaced by any
`Ψ ≥ 0` satisfying `(t^(1-λ) - t^λ)^2 ≤ Ψ (1 + t)^2` for all `t ≥ 1`. -/
theorem dual_abstract_psi (S : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι) (δ lam Ψ : ℝ)
    (hδ1 : δ < 1) (hl0 : 0 < lam) (hl1 : lam < 1 / 2) (hΨ0 : 0 ≤ Ψ)
    (hPsi : ∀ t : ℝ, 1 ≤ t → (t ^ (1 - lam) - t ^ lam) ^ 2 ≤ Ψ * (1 + t) ^ 2)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hcol : ∀ j, ∑ i, |S i j| ≤ 1)
    (hres : ∀ i, δ * v i + (1 - δ) * ∑ j, S i j * v j = if i = i0 then 1 else 0)
    (hden : (1 - δ) * Ψ < δ) :
    ∑ i, |v i| ≤ (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * Ψ) :=
  dual_of_sigma S v i0 δ lam Ψ hδ1 hl0 hl1 hSsymm hpsd hcol hres
    (fun T P h1 h2 h3 h4 h5 => sigma_lower_psi T P lam Ψ hl0 hl1 hΨ0 hPsi h1 h2 h3 h4 h5) hden

end Abstract

variable {d : ℕ}

lemma floor_le_mean (g : Cube d → ℝ) (δ : ℝ) (hg : ∀ x, δ ≤ g x) : δ ≤ wc g 0 := by
  rw [wc_zero_eq_mean]
  have h : ∑ _x : Cube d, δ ≤ ∑ x, g x := Finset.sum_le_sum (fun x _ => hg x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube] at h
  have hp : (0:ℝ) < 2 ^ d := by positivity
  rw [le_inv_mul_iff₀ hp]; linarith

/-- **The dual bound on the cube.** -/
theorem wnorm_inv_dual (g : Cube d → ℝ) (δ lam : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 < lam)
    (hl1 : lam < 1 / 2) (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1)
    (hden : (1 - δ) * phiL lam < δ) :
    wnorm (fun x => 1 / g x) ≤ ((2:ℝ) ^ d) ^ lam / (δ - (1 - δ) * phiL lam) := by
  have hg0 : ∀ x, g x ≠ 0 := fun x => (lt_of_lt_of_le hδ0 (hg x)).ne'
  have hmean := floor_le_mean g δ hg
  have h := dual_abstract (Smat δ g) (wc (fun x => 1 / g x)) 0 δ lam hδ1 hl0 hl1
    (Smat_symm δ g) (Smat_psd δ hδ1 g hg)
    (fun j => by
      rw [Smat_colsum δ hδ0.le hδ1 g hmean j, div_le_one (by linarith)]; linarith)
    (resolvent_identity δ hδ1.ne g hg0) hden
  rw [card_cube] at h
  exact h

/-- **The arithmetic for `λ = 1/n`.** -/
theorem dual_half_arith (n : ℕ) (hn : 16 ≤ n) (δ : ℝ) (hδ : 1 / 2 ≤ δ) :
    (1 - δ) * phiL (1 / n) < δ ∧
    ((2:ℝ) ^ n) ^ (1 / (n:ℝ)) / (δ - (1 - δ) * phiL (1 / n)) ≤
      8 * n / (3 * Real.log (n / 2)) := by
  set N : ℝ := (n : ℝ) with hNdef
  have hN : (16:ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hlog : 0 < Real.log (N / 2) := Real.log_pos (by linarith)
  set x := 2 / N * Real.log (N / 2) with hxdef
  have hx0 : 0 < x := by positivity
  -- `φ ≤ e^{-x}`
  have hφ : phiL (1 / N) ≤ Real.exp (-x) := by
    unfold phiL
    have e1 : 2 * (1 / N) = 2 / N := by ring
    rw [e1]
    have h1 : (1 - 2 / N) ^ (1 - 2 / N) ≤ 1 := by
      have : 2 / N ≤ 1 / 8 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
      have : 0 < 2 / N := by positivity
      exact Real.rpow_le_one (by linarith) (by linarith) (by linarith)
    have h2 : (2 / N) ^ (2 / N) = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      rw [hxdef, Real.log_div (by norm_num) hNpos.ne', Real.log_div hNpos.ne' (by norm_num)]
      ring
    rw [h2]
    have : 0 ≤ (1 - 2 / N) ^ (1 - 2 / N) := by
      have : 2 / N ≤ 1 := by rw [div_le_one hNpos]; linarith
      exact Real.rpow_nonneg (by linarith) _
    calc (1 - 2 / N) ^ (1 - 2 / N) * Real.exp (-x) ≤ 1 * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-x) := one_mul _
  -- `x ≤ 1/3`
  have hx3 : x ≤ 1 / 3 := by
    have hl2 := Real.log_two_lt_d9
    have e : Real.log (N / 2) = 3 * Real.log 2 + Real.log (N / 16) := by
      rw [show N / 2 = 2 ^ 3 * (N / 16) by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; push_cast; ring
    have h16 := Real.log_le_sub_one_of_pos (show 0 < N / 16 by positivity)
    have hb : Real.log (N / 2) ≤ N / 6 := by rw [e]; nlinarith
    rw [hxdef, div_mul_eq_mul_div, div_le_iff₀ hNpos]; linarith
  -- `1 - φ ≥ 3x/4`
  have hexp : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hφ3 : 3 * x / 4 ≤ 1 - phiL (1 / N) := by
    have : 3 * x / 4 ≤ 1 - 1 / (1 + x) := by
      rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hφ0 : 0 ≤ phiL (1 / N) := phiL_nonneg _ (by positivity)
    (by rw [div_lt_div_iff₀ hNpos (by norm_num)]; linarith)
  have hden : 3 * x / 8 ≤ δ - (1 - δ) * phiL (1 / N) := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hnum : ((2:ℝ) ^ n) ^ (1 / N) = 2 := by
    rw [one_div, hNdef]; exact Real.pow_rpow_inv_natCast (by norm_num) (by omega)
  rw [hnum]
  calc 2 / (δ - (1 - δ) * phiL (1 / N)) ≤ 2 / (3 * x / 8) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 8 * N / (3 * Real.log (N / 2)) := by rw [hxdef]; field_simp

/-- **The floor at or above one half, with `λ = 1/d`.** -/
theorem wnorm_inv_le_half_floor (g : Cube d → ℝ) (δ : ℝ) (hd : 16 ≤ d) (hδ : 1 / 2 ≤ δ)
    (hδ1 : δ < 1) (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) :
    wnorm (fun x => 1 / g x) ≤ 8 * d / (3 * Real.log (d / 2)) := by
  obtain ⟨hden, hb⟩ := dual_half_arith d hd δ hδ
  have hD : (16:ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : (0:ℝ) < 1 / d := by positivity
  have hl1 : (1:ℝ) / d < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact (wnorm_inv_dual g δ (1 / d) (by linarith) hδ1 hl0 hl1 hg hA hden).trans hb

/-- **The exponent `d/4`** (`λ = 1/4`, `φ = 1/2`). -/
theorem wnorm_inv_quarter (g : Cube d → ℝ) (δ : ℝ) (hδ : 1 / 3 < δ) (hδ1 : δ < 1)
    (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) :
    wnorm (fun x => 1 / g x) ≤ ((2:ℝ) ^ d) ^ (1 / 4 : ℝ) / ((3 * δ - 1) / 2) := by
  have hφ : phiL (1 / 4) = 1 / 2 := by
    unfold phiL
    rw [show (1:ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num, show (2:ℝ) * (1 / 4) = 1 / 2 by norm_num,
      ← Real.rpow_add (by norm_num)]
    norm_num
  have h := wnorm_inv_dual g δ (1 / 4) (by linarith) hδ1 (by norm_num) (by norm_num) hg hA
    (by rw [hφ]; linarith)
  rw [hφ] at h
  convert h using 2; ring

/-- **The improved dual bound on the cube.** For real `g ≥ δ` on `𝔽₂^d` with `A(g) ≤ 1` and any
`Ψ ≥ 0` with `(t^(1-λ) - t^λ)^2 ≤ Ψ (1 + t)^2` for `t ≥ 1` and `(1 - δ) Ψ < δ`:
`A(1/g) ≤ 2^(λd) / (δ - (1 - δ) Ψ)`. -/
theorem wnorm_inv_dual_psi (g : Cube d → ℝ) (δ lam Ψ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 < lam) (hl1 : lam < 1 / 2) (hΨ0 : 0 ≤ Ψ)
    (hPsi : ∀ t : ℝ, 1 ≤ t → (t ^ (1 - lam) - t ^ lam) ^ 2 ≤ Ψ * (1 + t) ^ 2)
    (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) (hden : (1 - δ) * Ψ < δ) :
    wnorm (fun x => 1 / g x) ≤ ((2:ℝ) ^ d) ^ lam / (δ - (1 - δ) * Ψ) := by
  have hg0 : ∀ x, g x ≠ 0 := fun x => (lt_of_lt_of_le hδ0 (hg x)).ne'
  have hmean := floor_le_mean g δ hg
  have h := dual_abstract_psi (Smat δ g) (wc (fun x => 1 / g x)) 0 δ lam Ψ hδ1 hl0 hl1 hΨ0 hPsi
    (Smat_symm δ g) (Smat_psd δ hδ1 g hg)
    (fun j => by
      rw [Smat_colsum δ hδ0.le hδ1 g hmean j, div_le_one (by linarith)]; linarith)
    (resolvent_identity δ hδ1.ne g hg0) hden
  rw [card_cube] at h
  exact h

/-- The polynomial identity behind `Ψ(1/6) = 1/4`. -/
theorem sixth_identity (u : ℝ) :
    u ^ 6 - 2 * u ^ 5 + 2 * u + 1 = (u ^ 2 - u - 1) ^ 2 * (u ^ 2 + 1) := by ring

lemma sixth_powers (t : ℝ) (ht : 0 ≤ t) :
    t ^ ((1:ℝ) - 1 / 6) = (t ^ ((1:ℝ) / 6)) ^ 5 ∧ t = (t ^ ((1:ℝ) / 6)) ^ 6 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

/-- **`Ψ(1/6) ≤ 1/4`**: `(t^(5/6) - t^(1/6))^2 ≤ (1 + t)^2 / 4` for `t ≥ 1`. -/
theorem psi_sixth : ∀ t : ℝ, 1 ≤ t →
    (t ^ ((1:ℝ) - 1 / 6) - t ^ ((1:ℝ) / 6)) ^ 2 ≤ 1 / 4 * (1 + t) ^ 2 := by
  intro t ht
  obtain ⟨h5, h6⟩ := sixth_powers t (by linarith)
  set u := t ^ ((1:ℝ) / 6) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow ht (by norm_num)
  rw [h5]
  conv_rhs => rw [h6]
  have h1 : 0 ≤ (1 + u ^ 6) - 2 * (u ^ 5 - u) := by
    have := sixth_identity u
    nlinarith [sq_nonneg (u ^ 2 - u - 1), sq_nonneg u]
  have h2 : 0 ≤ (1 + u ^ 6) + 2 * (u ^ 5 - u) := by
    have : u ≤ u ^ 5 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 5 := pow_le_pow_right₀ hu1 (by norm_num)
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ u) 6]
  nlinarith [mul_nonneg h1 h2]

/-- **Equality in `psi_sixth`** at `t = ((1 + √5)/2)^6 = 9 + 4√5`, so `Ψ(1/6) = 1/4`. -/
theorem psi_sixth_attained :
    let t : ℝ := ((1 + Real.sqrt 5) / 2) ^ 6
    (t ^ ((1:ℝ) - 1 / 6) - t ^ ((1:ℝ) / 6)) ^ 2 = 1 / 4 * (1 + t) ^ 2 ∧
      t = 9 + 4 * Real.sqrt 5 := by
  intro t
  set u : ℝ := (1 + Real.sqrt 5) / 2 with hu
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hu2 : u ^ 2 = u + 1 := by rw [hu]; nlinarith [h5]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have ht : t ^ ((1:ℝ) / 6) = u := by
    show (u ^ 6) ^ ((1:ℝ) / 6) = u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
  obtain ⟨h5', -⟩ := sixth_powers t (by positivity)
  rw [h5', ht]
  have hu6 : u ^ 6 = 8 * u + 5 := by
    have e3 : u ^ 3 = 2 * u + 1 := by nlinarith [hu2]
    nlinarith [hu2, e3]
  have hu5 : u ^ 5 = 5 * u + 3 := by nlinarith [hu2]
  refine ⟨?_, ?_⟩
  · show (u ^ 5 - u) ^ 2 = 1 / 4 * (1 + u ^ 6) ^ 2
    rw [hu5, hu6]; ring
  · show u ^ 6 = 9 + 4 * Real.sqrt 5
    rw [hu6, hu]; ring

/-- **The floor one fifth** (`λ = 1/6`, `Ψ = 1/4`): for `1/5 < δ < 1`,
`A(1/g) ≤ 2^(d/6) / (δ - (1 - δ)/4)`. -/
theorem wnorm_inv_sixth (g : Cube d → ℝ) (δ : ℝ) (hδ : 1 / 5 < δ) (hδ1 : δ < 1)
    (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) :
    wnorm (fun x => 1 / g x) ≤ ((2:ℝ) ^ d) ^ ((1:ℝ) / 6) / (δ - (1 - δ) * (1 / 4)) :=
  wnorm_inv_dual_psi g δ (1 / 6) (1 / 4) (by linarith) hδ1 (by norm_num) (by norm_num)
    (by norm_num) psi_sixth hg hA (by linarith)

/-- The polynomial identity behind `Ψ(1/4) = 1/8`. -/
theorem quarter_identity (u : ℝ) :
    (1 + u ^ 4) ^ 2 - 8 * (u ^ 3 - u) ^ 2 = (u ^ 4 - 4 * u ^ 2 + 1) ^ 2 := by ring

lemma quarter_powers (t : ℝ) (ht : 0 ≤ t) :
    t ^ ((1:ℝ) - 1 / 4) = (t ^ ((1:ℝ) / 4)) ^ 3 ∧ t = (t ^ ((1:ℝ) / 4)) ^ 4 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num

/-- **`Ψ(1/4) ≤ 1/8`**: `(t^(3/4) - t^(1/4))^2 ≤ (1 + t)^2 / 8` for `t ≥ 1`. -/
theorem psi_quarter : ∀ t : ℝ, 1 ≤ t →
    (t ^ ((1:ℝ) - 1 / 4) - t ^ ((1:ℝ) / 4)) ^ 2 ≤ 1 / 8 * (1 + t) ^ 2 := by
  intro t ht
  obtain ⟨h3, h4⟩ := quarter_powers t (by linarith)
  set u := t ^ ((1:ℝ) / 4) with hu
  rw [h3]
  conv_rhs => rw [h4]
  nlinarith [quarter_identity u, sq_nonneg (u ^ 4 - 4 * u ^ 2 + 1)]

/-- **The floor one ninth** (`λ = 1/4`, `Ψ = 1/8`): for `1/9 < δ < 1`,
`A(1/g) ≤ 2^(d/4) / (δ - (1 - δ)/8)`. -/
theorem wnorm_inv_quarter_psi (g : Cube d → ℝ) (δ : ℝ) (hδ : 1 / 9 < δ) (hδ1 : δ < 1)
    (hg : ∀ x, δ ≤ g x) (hA : wnorm g ≤ 1) :
    wnorm (fun x => 1 / g x) ≤ ((2:ℝ) ^ d) ^ ((1:ℝ) / 4) / (δ - (1 - δ) * (1 / 8)) :=
  wnorm_inv_dual_psi g δ (1 / 4) (1 / 8) (by linarith) hδ1 (by norm_num) (by norm_num)
    (by norm_num) psi_quarter hg hA (by linarith)

end WalshInverseNorm

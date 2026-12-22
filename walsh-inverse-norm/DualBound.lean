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

/-- **The dual bound** (abstract form). -/
theorem dual_abstract (S : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι) (δ lam : ℝ)
    (hδ1 : δ < 1) (hl0 : 0 < lam) (hl1 : lam < 1 / 2)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hcol : ∀ j, ∑ i, |S i j| ≤ 1)
    (hres : ∀ i, δ * v i + (1 - δ) * ∑ j, S i j * v j = if i = i0 then 1 else 0)
    (hden : (1 - δ) * phiL lam < δ) :
    ∑ i, |v i| ≤ (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * phiL lam) := by
  set θ := 1 - lam with hθ
  have hθ0 : 0 < θ := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hφ0 := phiL_nonneg lam hl0 hl1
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
  -- the probability vector
  set x : ι → ℝ := fun i => |v i| ^ θ⁻¹ with hx
  have hx0 : ∀ i, 0 ≤ x i := fun i => Real.rpow_nonneg (abs_nonneg _) _
  have hvx : ∀ i, |v i| = x i ^ θ := fun i => (Real.rpow_inv_rpow (abs_nonneg _) hθ0.ne').symm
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
  have hvP : ∀ i, |v i| = W ^ θ * P i ^ θ := by
    intro i; rw [hvx i, ← Real.mul_rpow hW.le (hP0 i)]; congr 1; simp only [P]; field_simp
  have hPP : ∀ i, P i ^ lam * P i ^ θ = P i := by
    intro i
    rw [← Real.rpow_add' (hP0 i) (by rw [hθ]; norm_num), show lam + θ = 1 by rw [hθ]; ring,
      Real.rpow_one]
  -- positive and negative parts
  set Tp : ι → ι → ℝ := fun i j => max (T i j) 0 with hTp
  set Tm : ι → ι → ℝ := fun i j => max (-T i j) 0 with hTm
  have hTpm : ∀ i j, T i j = Tp i j - Tm i j := by
    intro i j; simp only [Tp, Tm]
    rcases le_total 0 (T i j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hTpm' : ∀ i j, |S i j| = Tp i j + Tm i j := by
    intro i j; rw [← hTabs]; simp only [Tp, Tm]
    rcases le_total 0 (T i j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hTp0 : ∀ i j, 0 ≤ Tp i j := fun i j => le_max_right _ _
  have hTm0 : ∀ i j, 0 ≤ Tm i j := fun i j => le_max_right _ _
  have hTpsymm : ∀ i j, Tp i j = Tp j i := by intro i j; simp only [Tp]; rw [hTsymm]
  set u : ι → ℝ := fun i => Real.sqrt (P i) with hu
  have hu2 : ∀ i, u i * u i = P i := fun i => Real.mul_self_sqrt (hP0 i)
  have hu0 : ∀ i, 0 ≤ u i := fun i => Real.sqrt_nonneg _
  set a := ∑ i, ∑ j, Tm i j * P j with ha
  set bb := ∑ i, ∑ j, Tm i j * (u i * u j) with hbb
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hTm0 i j) (hP0 j)))
  have hb0 : 0 ≤ bb := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hTm0 i j) (mul_nonneg (hu0 i) (hu0 j))))
  -- `b ≤ 1 - a`
  have hb1 : bb ≤ 1 - a := by
    have hq := hTpsd u
    have e1 : ∑ i, ∑ j, u i * u j * T i j =
        ∑ i, ∑ j, Tp i j * (u i * u j) - bb := by
      rw [hbb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hTpm]; ring)
    have e2 : ∑ i, ∑ j, Tp i j * (u i * u j) ≤ ∑ i, ∑ j, Tp i j * P j := by
      have h1 : ∑ i, ∑ j, Tp i j * (u i * u j) ≤ ∑ i, ∑ j, Tp i j * ((P i + P j) / 2) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (hTp0 i j)
        rw [← hu2 i, ← hu2 j]; nlinarith [sq_nonneg (u i - u j)]
      have h2 : ∑ i, ∑ j, Tp i j * P i = ∑ i, ∑ j, Tp i j * P j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [hTpsymm]))
      have h3 : ∑ i, ∑ j, Tp i j * ((P i + P j) / 2) =
          (∑ i, ∑ j, Tp i j * P i + ∑ i, ∑ j, Tp i j * P j) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [h3, h2] at h1; linarith
    have e3 : ∑ i, ∑ j, Tp i j * P j + a ≤ 1 := by
      have : ∑ i, ∑ j, Tp i j * P j + a = ∑ j, P j * ∑ i, |S i j| := by
        rw [ha, ← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [hTpm']; ring)
      rw [this]
      calc ∑ j, P j * ∑ i, |S i j| ≤ ∑ j, P j * 1 :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcol j) (hP0 j))
        _ = 1 := by simp [hPsum]
    linarith
  have ha1 : a ≤ 1 := by linarith
  -- the Hölder step
  have hhold : ∑ i, ∑ j, Tm i j * (P i ^ lam * P j ^ θ) ≤ phiL lam := by
    have e : ∀ i j, Tm i j * (P i ^ lam * P j ^ θ) =
        (Tm i j * P j) ^ (1 - 2 * lam) * (Tm i j * (u i * u j)) ^ (1 - (1 - 2 * lam)) := by
      intro i j
      rw [show 1 - (1 - 2 * lam) = 2 * lam by ring, hθ]
      exact (rpow_split (Tm i j) (P i) (P j) lam (hTm0 i j) (hP0 i) (hP0 j) hl0 hl1).symm
    have hH := holder_two (Finset.univ ×ˢ Finset.univ : Finset (ι × ι))
      (fun p => Tm p.1 p.2 * P p.2) (fun p => Tm p.1 p.2 * (u p.1 * u p.2))
      (fun p => mul_nonneg (hTm0 _ _) (hP0 _))
      (fun p => mul_nonneg (hTm0 _ _) (mul_nonneg (hu0 _) (hu0 _))) (1 - 2 * lam)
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
  have hneg : -phiL lam ≤ ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ θ) := by
    have e : ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ θ) =
        ∑ i, ∑ j, Tp i j * (P i ^ lam * P j ^ θ) - ∑ i, ∑ j, Tm i j * (P i ^ lam * P j ^ θ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [hTpm]; ring)
    have hpos : 0 ≤ ∑ i, ∑ j, Tp i j * (P i ^ lam * P j ^ θ) :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hTp0 i j)
        (mul_nonneg (Real.rpow_nonneg (hP0 i) _) (Real.rpow_nonneg (hP0 j) _))))
    linarith
  -- the pairing
  have hpair : W ^ θ * (δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ θ)) ≤ 1 := by
    have h1 : ∑ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
        s i0 * P i0 ^ lam := by
      simp_rw [hres]; simp
    have h2 : ∑ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
        W ^ θ * (δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ θ)) := by
      have t1 : ∀ i, s i * v i = |v i| := by
        intro i; conv_lhs => rw [← hsv i]
        rw [← mul_assoc, hss, one_mul]
      have t2 : ∀ i j, s i * (S i j * v j) = W ^ θ * (T i j * P j ^ θ) := by
        intro i j; conv_lhs => rw [← hsv j]
        rw [hvP j]; simp only [T]; ring
      have t3 : ∀ i, s i * P i ^ lam * (δ * v i + (1 - δ) * ∑ j, S i j * v j) =
          W ^ θ * (δ * P i + (1 - δ) * ∑ j, T i j * (P i ^ lam * P j ^ θ)) := by
        intro i
        have e1 : s i * P i ^ lam * (δ * v i) = W ^ θ * (δ * P i) := by
          rw [show s i * P i ^ lam * (δ * v i) = δ * P i ^ lam * (s i * v i) by ring, t1, hvP,
            show W ^ θ * (δ * P i) = δ * W ^ θ * (P i ^ lam * P i ^ θ) by rw [hPP i]; ring]
          ring
        have e2 : s i * P i ^ lam * ((1 - δ) * ∑ j, S i j * v j) =
            W ^ θ * ((1 - δ) * ∑ j, T i j * (P i ^ lam * P j ^ θ)) := by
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
  have hden' : 0 < δ - (1 - δ) * phiL lam := by linarith
  have hWθ : W ^ θ ≤ 1 / (δ - (1 - δ) * phiL lam) := by
    rw [le_div_iff₀ hden']
    have hWθ0 : 0 ≤ W ^ θ := Real.rpow_nonneg hW.le _
    have : δ - (1 - δ) * phiL lam ≤ δ + (1 - δ) * ∑ i, ∑ j, T i j * (P i ^ lam * P j ^ θ) := by
      nlinarith
    nlinarith
  -- the final comparison
  have hsumP : ∑ i, P i ^ θ ≤ (Fintype.card ι : ℝ) ^ lam := by
    have hH := holder_two Finset.univ P (fun _ => (1:ℝ)) hP0 (fun _ => zero_le_one) θ hθ0
      (by linarith)
    simp only [Real.one_rpow, mul_one, hPsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hH
    rw [show 1 - θ = lam by rw [hθ]; ring] at hH
    simpa using hH
  calc ∑ i, |v i| = W ^ θ * ∑ i, P i ^ θ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hvP i)
    _ ≤ 1 / (δ - (1 - δ) * phiL lam) * (Fintype.card ι : ℝ) ^ lam :=
        mul_le_mul hWθ hsumP (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hP0 i) _))
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ lam / (δ - (1 - δ) * phiL lam) := by ring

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

end WalshInverseNorm

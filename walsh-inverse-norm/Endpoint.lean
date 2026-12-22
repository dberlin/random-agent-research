import Walsh

/-!
# The floor matrix: finite linear algebra at a general floor `δ`

For `0 < δ < 1` and `g ≥ δ` index rows and columns by frequencies and put
`S i j = ĥ(i + j)` with `h = (g - δ)/(1 - δ) ≥ 0`.

* `resolvent_identity`: `δ v + (1 - δ) S v = e₀` for `v = (1/g)^`.
* `Smat_psd`: `S` is positive semidefinite.
* `Smat_colsum`: the absolute column sums of `S` equal `q = (A(g) - δ)/(1 - δ)`.
* `endpoint_quadratic`: an abstract statement over any finite index type: if `S` is symmetric
  positive semidefinite, `B ≥ |S|` entrywise is symmetric with unit column sums, and
  `δ v + (1 - δ) S v = e_{i₀}` with `v_{i₀} > 0`, then for `L = ‖v‖₁`, `P = |v| / L`, the signs
  `s` of `v` and `C = B + D S D`: `C ≥ 0`, `√P·B√P ≤ √P·C√P ≤ 1 - δ/(1-δ) + 1/((1-δ)L)`, and
  `δ P ≤ (1 - δ) B P + e_{i₀}/L` coordinatewise.
* `endpoint_half`: the case `δ = 1/2`: `√P·C√P ≤ 2/L` and `∑ (P - BP)₊ ≤ 2/L`.
-/

namespace WalshInverseNorm

open Finset

variable {d : ℕ}

/-- The convolution matrix of `h = (g - δ)/(1 - δ)` on the frequency group. -/
noncomputable def Smat (δ : ℝ) (g : Cube d → ℝ) (i j : Cube d) : ℝ :=
  wc (fun x => (g x - δ) / (1 - δ)) (i + j)

lemma Smat_symm (δ : ℝ) (g : Cube d → ℝ) (i j : Cube d) : Smat δ g i j = Smat δ g j i := by
  simp [Smat, add_comm]

/-- **`δ v + (1 - δ) S v = e₀`** for `v = (1/g)^`, whenever `g` has no zeros and `δ ≠ 1`. -/
theorem resolvent_identity (δ : ℝ) (hδ : δ ≠ 1) (g : Cube d → ℝ) (hg : ∀ x, g x ≠ 0)
    (i : Cube d) :
    δ * wc (fun x => 1 / g x) i + (1 - δ) * ∑ j, Smat δ g i j * wc (fun x => 1 / g x) j =
      if i = 0 then 1 else 0 := by
  have h1δ : (1 - δ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hδ)
  have h1 : ∑ j, Smat δ g i j * wc (fun x => 1 / g x) j =
      wc (fun x => 1 / g x * ((g x - δ) / (1 - δ))) i := by
    rw [wc_mul]
    exact Finset.sum_congr rfl (fun j _ => by rw [Smat]; ring)
  have h2 : (fun x => δ * (1 / g x) + (1 - δ) * (1 / g x * ((g x - δ) / (1 - δ)))) =
      fun _ => (1:ℝ) := by
    funext x; field_simp [hg x, h1δ]; ring
  rw [h1, ← wc_smul, ← wc_smul, ← wc_add, h2, wc_const]

lemma wc_chi_comb (c : Cube d → ℝ) (j : Cube d) :
    wc (fun x => ∑ k, c k * chi k x) j = c j := by
  rw [wc_sum]
  simp_rw [wc_smul, wc_chi]
  simp

/-- **`S` is positive semidefinite** when `g ≥ δ` and `δ < 1`. -/
theorem Smat_psd (δ : ℝ) (hδ : δ < 1) (g : Cube d → ℝ) (hg : ∀ x, δ ≤ g x) (c : Cube d → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Smat δ g i j := by
  set hf : Cube d → ℝ := fun x => (g x - δ) / (1 - δ) with hhf
  have h1 : ∀ i, ∑ j, c i * c j * Smat δ g i j =
      c i * wc (fun x => (∑ k, c k * chi k x) * hf x) i := by
    intro i
    rw [wc_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [wc_chi_comb, Smat]; ring
  simp_rw [h1]
  have h2 : ∑ i, c i * wc (fun x => (∑ k, c k * chi k x) * hf x) i =
      ∑ x, ((2:ℝ) ^ d)⁻¹ * hf x * (∑ k, c k * chi k x) ^ 2 := by
    simp only [wc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hK : ∀ K : ℝ, ∑ i, c i * (K * chi i x) = K * ∑ i, c i * chi i x := by
      intro K; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
    calc ∑ i, c i * (((2:ℝ) ^ d)⁻¹ * ((∑ k, c k * chi k x) * hf x * chi i x))
        = ∑ i, c i * ((((2:ℝ) ^ d)⁻¹ * ((∑ k, c k * chi k x) * hf x)) * chi i x) :=
          Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [hK]; ring
  rw [h2]
  refine Finset.sum_nonneg (fun x _ => ?_)
  have : 0 ≤ hf x := div_nonneg (by linarith [hg x]) (by linarith)
  positivity

/-- Absolute column sums of `S`: `∑ i |S i j| = A(h) = (A(g) - δ)/(1 - δ)` when
`0 ≤ δ ≤ ĝ(0)` and `δ < 1`. -/
theorem Smat_colsum (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (g : Cube d → ℝ) (h0 : δ ≤ wc g 0)
    (j : Cube d) : ∑ i, |Smat δ g i j| = (wnorm g - δ) / (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have e1 : ∑ i, |Smat δ g i j| = wnorm (fun x => (g x - δ) / (1 - δ)) :=
    Fintype.sum_equiv (Equiv.addRight j) _ _ (fun i => rfl)
  rw [e1, wnorm]
  have hpt : ∀ u, |wc (fun x => (g x - δ) / (1 - δ)) u| =
      (|wc g u| - if u = 0 then δ else 0) / (1 - δ) := by
    intro u
    have : wc (fun x => (g x - δ) / (1 - δ)) u = (wc g u - if u = 0 then δ else 0) / (1 - δ) := by
      have e : (fun x => (g x - δ) / (1 - δ)) = fun x => (1 - δ)⁻¹ * (g x - (fun _ => δ) x) := by
        funext x; ring
      rw [e, wc_smul, wc_sub, wc_const]; ring
    rw [this, abs_div, abs_of_pos h1δ]
    by_cases hu : u = 0
    · subst hu
      simp only [ite_true]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    · simp [hu]
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp [wnorm]

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The signed quadratic form at a general floor** (abstract form). -/
theorem endpoint_quadratic (S B : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hBsymm : ∀ i j, B i j = B j i) (hBS : ∀ i j, |S i j| ≤ B i j)
    (hBcol : ∀ j, ∑ i, B i j = 1)
    (hres : ∀ i, δ * v i + (1 - δ) * ∑ j, S i j * v j = if i = i0 then 1 else 0)
    (hv0 : 0 < v i0) :
    let L := ∑ i, |v i|
    let P : ι → ℝ := fun i => |v i| / L
    let s : ι → ℝ := fun i => if 0 ≤ v i then 1 else -1
    let C : ι → ι → ℝ := fun i j => B i j + s i * s j * S i j
    (∀ i j, 0 ≤ C i j) ∧
    (∑ i, ∑ j, B i j * Real.sqrt (P i) * Real.sqrt (P j) ≤
      ∑ i, ∑ j, C i j * Real.sqrt (P i) * Real.sqrt (P j)) ∧
    (∑ i, ∑ j, C i j * Real.sqrt (P i) * Real.sqrt (P j) ≤
      1 - δ / (1 - δ) + 1 / ((1 - δ) * L)) ∧
    (∀ i, δ * P i ≤ (1 - δ) * ∑ j, B i j * P j + (if i = i0 then 1 else 0) / L) := by
  intro L P s C
  have h1δ : 0 < 1 - δ := by linarith
  have hL : 0 < L := lt_of_lt_of_le (abs_pos.mpr hv0.ne')
    (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i0))
  have hsv : ∀ i, s i * |v i| = v i := by
    intro i; simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hsabs : ∀ i, |s i| = 1 := by intro i; simp only [s]; split_ifs <;> simp
  have hs0 : s i0 = 1 := by simp [s, hv0.le]
  have hsvsum : ∑ i, s i * v i = L := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : s i * s i = 1 := by
      have := hsabs i
      rcases abs_cases (s i) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
    rw [show s i * v i = (s i * s i) * |v i| by rw [mul_assoc, hsv], this, one_mul]
  have hP0 : ∀ i, 0 ≤ P i := fun i => div_nonneg (abs_nonneg _) hL.le
  have hPsum : ∑ i, P i = 1 := by
    simp only [P]; rw [← Finset.sum_div]; exact div_self hL.ne'
  have hsP : ∀ j, s j * P j = v j / L := by
    intro j; simp only [P]; rw [← mul_div_assoc, hsv]
  set u : ι → ℝ := fun i => Real.sqrt (P i) with hu
  have hu2 : ∀ i, u i * u i = P i := fun i => Real.mul_self_sqrt (hP0 i)
  have hCnn : ∀ i j, 0 ≤ C i j := by
    intro i j
    have h1 : |s i * s j * S i j| = |S i j| := by rw [abs_mul, abs_mul, hsabs, hsabs]; ring
    have h2 := neg_abs_le (s i * s j * S i j)
    have h3 := hBS i j
    simp only [C]; linarith
  have hCsymm : ∀ i j, C i j = C j i := by
    intro i j; simp only [C]; rw [hBsymm, hSsymm]; ring
  refine ⟨hCnn, ?_, ?_, ?_⟩
  · have hsplit : ∑ i, ∑ j, C i j * u i * u j =
        ∑ i, ∑ j, B i j * u i * u j + ∑ i, ∑ j, (s i * u i) * (s j * u j) * S i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by simp only [C]; ring)
    have := hpsd (fun i => s i * u i)
    show ∑ i, ∑ j, B i j * u i * u j ≤ ∑ i, ∑ j, C i j * u i * u j
    linarith
  · have hamgm : ∑ i, ∑ j, C i j * u i * u j ≤ ∑ i, ∑ j, C i j * ((P i + P j) / 2) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      have : u i * u j ≤ (P i + P j) / 2 := by
        rw [← hu2 i, ← hu2 j]; nlinarith [sq_nonneg (u i - u j)]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (hCnn i j)
    have hsymm : ∑ i, ∑ j, C i j * ((P i + P j) / 2) = ∑ i, ∑ j, C i j * P j := by
      have e : ∑ i, ∑ j, C i j * P i = ∑ i, ∑ j, C i j * P j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
          rw [hCsymm]))
      have e2 : ∑ i, ∑ j, C i j * ((P i + P j) / 2) =
          (∑ i, ∑ j, C i j * P i + ∑ i, ∑ j, C i j * P j) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e2, e]; ring
    have hval : ∑ i, ∑ j, C i j * P j = 1 - δ / (1 - δ) + 1 / ((1 - δ) * L) := by
      have eB : ∑ i, ∑ j, B i j * P j = 1 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hBcol, one_mul]; exact hPsum
      have eS : ∑ i, ∑ j, s i * s j * S i j * P j = (1 - δ * L) / ((1 - δ) * L) := by
        have : ∀ i, ∑ j, s i * s j * S i j * P j = s i * (∑ j, S i j * v j) / L := by
          intro i
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [show s i * s j * S i j * P j = s i * S i j * (s j * P j) by ring, hsP]; ring
        simp_rw [this]
        rw [← Finset.sum_div]
        have h3 : ∀ i, s i * ∑ j, S i j * v j =
            (s i * (if i = i0 then 1 else 0) - δ * (s i * v i)) / (1 - δ) := by
          intro i; rw [← hres i]; field_simp; ring
        simp_rw [h3]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsvsum]
        simp [hs0]
        field_simp
      have : ∀ i, ∑ j, C i j * P j = ∑ j, B i j * P j + ∑ j, s i * s j * S i j * P j := by
        intro i; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by simp only [C]; ring)
      simp_rw [this]
      rw [Finset.sum_add_distrib, eB, eS]
      field_simp; ring
    show ∑ i, ∑ j, C i j * u i * u j ≤ 1 - δ / (1 - δ) + 1 / ((1 - δ) * L)
    linarith
  · intro i
    have h1 : ∑ j, |S i j| * P j ≤ ∑ j, B i j * P j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hBS i j) (hP0 j))
    have h2 : |∑ j, S i j * v j| / L ≤ ∑ j, |S i j| * P j := by
      have e : ∑ j, |S i j| * P j = (∑ j, |S i j * v j|) / L := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun j _ => by simp only [P]; rw [abs_mul]; ring)
      rw [e]; exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hL.le
    have h3 : δ * |v i| ≤ (if i = i0 then 1 else 0) + (1 - δ) * |∑ j, S i j * v j| := by
      have e : δ * v i = (if i = i0 then 1 else 0) - (1 - δ) * ∑ j, S i j * v j := by
        rw [← hres i]; ring
      have hab : |δ * v i| = δ * |v i| := by rw [abs_mul, abs_of_pos hδ0]
      rw [← hab, e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos h1δ]
      split_ifs <;> simp
    have h4 : δ * P i ≤ (if i = i0 then 1 else 0) / L + (1 - δ) * (|∑ j, S i j * v j| / L) := by
      have e1 : δ * P i = (δ * |v i|) / L := by simp only [P]; ring
      have e2 : (if i = i0 then (1:ℝ) else 0) / L + (1 - δ) * (|∑ j, S i j * v j| / L) =
          ((if i = i0 then 1 else 0) + (1 - δ) * |∑ j, S i j * v j|) / L := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h3 hL.le
    nlinarith

/-- **The case `δ = 1/2`** (Steps 1 and 2 of the entropy argument). -/
theorem endpoint_half (S B : ι → ι → ℝ) (v : ι → ℝ) (i0 : ι)
    (hSsymm : ∀ i j, S i j = S j i) (hpsd : ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * S i j)
    (hBsymm : ∀ i j, B i j = B j i) (hBS : ∀ i j, |S i j| ≤ B i j)
    (hBcol : ∀ j, ∑ i, B i j = 1)
    (hres : ∀ i, v i + ∑ j, S i j * v j = if i = i0 then 2 else 0)
    (hv0 : 0 < v i0) :
    let L := ∑ i, |v i|
    let P : ι → ℝ := fun i => |v i| / L
    (∑ i, ∑ j, B i j * Real.sqrt (P i) * Real.sqrt (P j) ≤ 2 / L) ∧
    (∑ i, max (P i - ∑ j, B i j * P j) 0 ≤ 2 / L) := by
  intro L P
  have hres' : ∀ i, (1/2:ℝ) * v i + (1 - 1/2) * ∑ j, S i j * v j = if i = i0 then 1 else 0 := by
    intro i; have := hres i; split_ifs at * <;> linarith
  obtain ⟨-, h2, h3, h4⟩ := endpoint_quadratic S B v i0 (1/2) (by norm_num) (by norm_num)
    hSsymm hpsd hBsymm hBS hBcol hres' hv0
  have hL : 0 < L := lt_of_lt_of_le (abs_pos.mpr hv0.ne')
    (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i0))
  refine ⟨?_, ?_⟩
  · have e : (1:ℝ) - 1 / 2 / (1 - 1 / 2) + 1 / ((1 - 1 / 2) * L) = 2 / L := by
      field_simp; ring
    exact h2.trans (e ▸ h3)
  · calc ∑ i, max (P i - ∑ j, B i j * P j) 0 ≤ ∑ i, (if i = i0 then 2 else 0) / L := by
          refine Finset.sum_le_sum (fun i _ => max_le ?_ ?_)
          · have := h4 i
            have e : (if i = i0 then (2:ℝ) else 0) / L = 2 * ((if i = i0 then 1 else 0) / L) := by
              split_ifs <;> ring
            rw [e]; linarith
          · split_ifs <;> positivity
      _ = 2 / L := by rw [← Finset.sum_div]; simp

end Abstract

end WalshInverseNorm

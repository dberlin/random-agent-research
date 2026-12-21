import Mathlib
import Basic

/-!
# Numerical facts about the product bound `F`

* `F_split_le`: the potential inequality used in the induction, `F (M - a) + F (M - b) ≤ F M`
  whenever `q ^ a + q ^ b ≤ 1` for `q = M ^ (-1 / (M - 1))`.
* `F_le_exp'`: the closed-form estimate `F m ≤ exp ((log m)^2 / 2 + 2)`.
-/

namespace SubcubeSearch

/-! ### Basic facts about `F` -/

theorem F_one : F 1 = 1 := by simp [F]

theorem F_pos (m : ℕ) : 0 < F m := by
  unfold F
  apply Finset.prod_pos
  intro j hj
  have : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  apply Real.rpow_pos_of_pos
  exact_mod_cast (by omega : 0 < j)

theorem F_succ (k : ℕ) (hk : 1 ≤ k) :
    F (k + 1) = F k * ((k + 1 : ℕ) : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) - 1)) := by
  unfold F
  rw [Finset.prod_Icc_succ_top (by omega)]

/-! ### Monotonicity of `log x / (x - 1)` -/

/-- `log x / (x - 1)` is decreasing on `(1, ∞)`; this is concavity of `log` on the chord from
`1` to `y`. -/
theorem log_div_sub_one_anti {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Real.log y / (y - 1) ≤ Real.log x / (x - 1) := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hx0 : 0 < x - 1 := by linarith
  have hy0 : 0 < y - 1 := by linarith
  have hb0 : 0 ≤ (x - 1) / (y - 1) := div_nonneg hx0.le hy0.le
  have hb1 : (x - 1) / (y - 1) ≤ 1 := by rw [div_le_one hy0]; linarith
  have key := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < y)) (sub_nonneg.mpr hb1) hb0
    (by ring : (1 - (x - 1) / (y - 1)) + (x - 1) / (y - 1) = 1)
  have e : (1 - (x - 1) / (y - 1)) • (1 : ℝ) + ((x - 1) / (y - 1)) • y = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at key
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at key
  rw [div_le_div_iff₀ hy0 hx0]
  have hmul : (x - 1) / (y - 1) * (y - 1) = x - 1 := by field_simp
  calc Real.log y * (x - 1) = Real.log y * ((x - 1) / (y - 1) * (y - 1)) := by rw [hmul]
    _ = ((x - 1) / (y - 1) * Real.log y) * (y - 1) := by ring
    _ ≤ Real.log x * (y - 1) := mul_le_mul_of_nonneg_right key hy0.le

/-- The `(M-1)`-th root of `M`. -/
noncomputable def rootOf (M : ℕ) : ℝ := (M : ℝ) ^ (1 / ((M : ℝ) - 1))

/-- The split parameter `q = M ^ (-1 / (M - 1))`. -/
noncomputable def qOf (M : ℕ) : ℝ := (rootOf M)⁻¹

theorem rootOf_pos {M : ℕ} (hM : 2 ≤ M) : 0 < rootOf M :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) _

theorem rootOf_anti {j M : ℕ} (hj : 2 ≤ j) (hjM : j ≤ M) : rootOf M ≤ rootOf j := by
  have hj1 : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
  have hjM' : (j : ℝ) ≤ M := by exact_mod_cast hjM
  have hM1 : (1 : ℝ) < M := lt_of_lt_of_le hj1 hjM'
  unfold rootOf
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  rw [mul_one_div, mul_one_div]
  exact log_div_sub_one_anti hj1 hjM'

theorem qOf_pos {M : ℕ} (hM : 2 ≤ M) : 0 < qOf M := inv_pos.mpr (rootOf_pos hM)

theorem qOf_le_one {M : ℕ} (hM : 2 ≤ M) : qOf M ≤ 1 := by
  unfold qOf rootOf
  apply inv_le_one_of_one_le₀
  apply Real.one_le_rpow
  · exact_mod_cast (by omega : 1 ≤ M)
  · have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    apply div_nonneg zero_le_one
    linarith

theorem qOf_pow {M : ℕ} (hM : 2 ≤ M) : qOf M ^ (M - 1) = 1 / (M : ℝ) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hne : (M : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  unfold qOf rootOf
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le, Nat.cast_sub (by omega), Nat.cast_one,
    one_div_mul_cancel hne, Real.rpow_one, one_div]

theorem F_shift {M : ℕ} (hM : 2 ≤ M) : ∀ d : ℕ, d + 1 ≤ M →
    F (M - d) * rootOf M ^ d ≤ F M := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, M - (d + 1) = k := ⟨_, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : M - d = k + 1 := by omega
    rw [hk]
    rw [hk2, F_succ k hk1] at ih'
    have hroot : rootOf M ≤ rootOf (k + 1) := rootOf_anti (by omega) (by omega)
    unfold rootOf at hroot
    have hFk := F_pos k
    have hr := rootOf_pos hM
    calc F k * rootOf M ^ (d + 1) = F k * rootOf M * rootOf M ^ d := by ring
      _ ≤ F k * ((k + 1 : ℕ) : ℝ) ^ (1 / (((k + 1 : ℕ) : ℝ) - 1)) * rootOf M ^ d := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le d)
          exact mul_le_mul_of_nonneg_left hroot hFk.le
      _ ≤ F M := ih'

theorem F_sub_le {M : ℕ} (hM : 2 ≤ M) (a : ℕ) (ha : a + 1 ≤ M) :
    F (M - a) ≤ qOf M ^ a * F M := by
  have h := F_shift hM a ha
  have hr := rootOf_pos hM
  unfold qOf
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hr a)]
  exact h

/-- The potential inequality of the induction step. -/
theorem F_split_le {M a b : ℕ} (hM : 2 ≤ M) (ha : a + 1 ≤ M) (hb : b + 1 ≤ M)
    (h : qOf M ^ a + qOf M ^ b ≤ 1) : F (M - a) + F (M - b) ≤ F M := by
  have h1 := F_sub_le hM a ha
  have h2 := F_sub_le hM b hb
  have hF := F_pos M
  have h3 := mul_le_mul_of_nonneg_right h hF.le
  nlinarith

/-! ### The closed-form estimate -/

theorem F_eq_exp (m : ℕ) :
    F m = Real.exp (∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1)) := by
  unfold F
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < j)), mul_one_div]

/-- Telescoping bound for the convergent part: with `T j = (log (j + 1) + 1) / j` one has
`log j / (j (j - 1)) ≤ T (j - 1) - T j`. -/
theorem sumB_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) * ((j : ℝ) - 1)) ≤
      1 + Real.log 2 - (Real.log ((m : ℝ) + 1) + 1) / m := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [e1, add_sub_cancel_right]
    set L := Real.log ((m : ℝ) + 1) with hL
    set L' := Real.log ((m : ℝ) + 1 + 1) with hL'
    have hlog : L' - L ≤ 1 / ((m : ℝ) + 1) := by
      rw [hL, hL', ← Real.log_div (by positivity) (by positivity)]
      have := Real.log_le_sub_one_of_pos (x := ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) (by positivity)
      calc _ ≤ ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) - 1 := this
        _ = 1 / ((m : ℝ) + 1) := by field_simp; ring
    have hx1 : (L' - L) * m ≤ 1 := by
      calc (L' - L) * m ≤ 1 / ((m : ℝ) + 1) * m := mul_le_mul_of_nonneg_right hlog hm0.le
        _ ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]
          linarith
    have e : (L + 1) / m - (L' + 1) / ((m : ℝ) + 1) - L / (((m : ℝ) + 1) * m) =
        (1 - (L' - L) * m) / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp
      ring
    have h0 : 0 ≤ (1 - (L' - L) * m) / ((m : ℝ) * ((m : ℝ) + 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith

/-- Integral comparison for the main part: `∑_{j=4}^m log j / j ≤ (log m)^2/2 - (log 3)^2/2`. -/
theorem sumA_le (m : ℕ) (hm : 3 ≤ m) :
    ∑ j ∈ Finset.Icc 4 m, Real.log j / (j : ℝ) ≤
      (Real.log m) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 := by
  have hanti : AntitoneOn (fun x : ℝ => Real.log x / x) (Set.Icc ((3 : ℕ) : ℝ) ((m : ℕ) : ℝ)) := by
    apply Real.log_div_self_antitoneOn.mono
    intro x hx
    simp only [Set.mem_Icc, Set.mem_Ici] at hx ⊢
    have h3 := Real.exp_one_lt_d9
    have := hx.1
    push_cast at this
    linarith
  have h1 := AntitoneOn.sum_le_integral_Ico hm hanti
  have h2 : ∫ x in ((3 : ℕ) : ℝ)..(m : ℝ), Real.log x / x =
      (Real.log m) ^ 2 / 2 - (Real.log ((3 : ℕ) : ℝ)) ^ 2 / 2 := by
    have hm3 : ((3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : ∀ x ∈ Set.uIcc ((3 : ℕ) : ℝ) (m : ℝ), 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le hm3] at hx
      have := hx.1
      push_cast at this
      linarith
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (Real.log x) ^ 2 / 2)
    · intro x hx
      have hx0 : 0 < x := hpos x hx
      have := ((Real.hasDerivAt_log hx0.ne').pow 2).div_const 2
      convert this using 1
      field_simp
      norm_num
      ring
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      have hx0 : 0 < x := hpos x hx
      exact ((Real.continuousAt_log hx0.ne').div continuousAt_id hx0.ne').continuousWithinAt
  have h3 : ∑ j ∈ Finset.Icc 4 m, Real.log j / (j : ℝ) =
      ∑ i ∈ Finset.Ico 3 m, (fun x : ℝ => Real.log x / x) ((i + 1 : ℕ) : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.sum_Ico_add' (fun j : ℕ => Real.log j / (j : ℝ)) 3 m 1]
  rw [h3]
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h2, e3] at h1
  exact h1

/-- The exponent bound `log F m ≤ (log m)^2/2 + 2`. -/
theorem sum_log_le (m : ℕ) (hm : 3 ≤ m) :
    ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) ≤ (Real.log m) ^ 2 / 2 + 2 := by
  have hsplit : ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) - 1) =
      ∑ j ∈ Finset.Icc 2 m, Real.log j / (j : ℝ) +
      ∑ j ∈ Finset.Icc 2 m, Real.log j / ((j : ℝ) * ((j : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hj1 : (j : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
    field_simp
    ring
  have hpeel : ∑ j ∈ Finset.Icc 2 m, Real.log j / (j : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 + ∑ j ∈ Finset.Icc 4 m, Real.log j / (j : ℝ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.sum_Ico_consecutive _ (by norm_num : 2 ≤ 4) (by omega : 4 ≤ m + 1)]
    congr 1
    simp [Finset.sum_Ico_succ_top]
  have hA := sumA_le m hm
  have hB := sumB_le m (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hT : 0 ≤ (Real.log ((m : ℝ) + 1) + 1) / m := by
    apply div_nonneg _ hm0.le
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
    linarith
  have hl2 : Real.log 2 ≤ 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hq : Real.log 3 / 3 - (Real.log 3) ^ 2 / 2 ≤ -(1 / 6) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl3) (by linarith : (0 : ℝ) ≤ 3 * Real.log 3 + 1)]
  rw [hsplit, hpeel]
  linarith

theorem F_le_exp' (m : ℕ) (hm : 1 ≤ m) :
    F m ≤ Real.exp ((Real.log m) ^ 2 / 2 + 2) := by
  rcases Nat.lt_or_ge m 3 with h | h
  · have hsq : 0 ≤ (Real.log m) ^ 2 / 2 := by positivity
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [F_one]
      exact Real.one_le_exp (by linarith)
    · have hF2 : F 2 = 2 := by
        unfold F
        rw [Finset.Icc_self, Finset.prod_singleton]
        norm_num
      rw [hF2]
      have h1 := Real.add_one_le_exp ((Real.log ((2 : ℕ) : ℝ)) ^ 2 / 2 + 2)
      linarith
  · rw [F_eq_exp]
    exact Real.exp_le_exp.mpr (sum_log_le m h)

end SubcubeSearch

module

public import PachCapBasic

/-! Minimize the exponential of the cap objective. The positive minimum of the
finite determinant powers and the tangent to `exp` at zero give a compact sublevel. -/

@[expose] public section

namespace PachSelection

open Finset Real Filter Topology

section Minimize

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

private theorem cap_minimum (P D : Ω → ℝ) (L : Ω → S → ℝ)
    (hp : ∀ J, 0 ≤ P J) (hs : ∑ J, P J = 1) (hd : ∀ J, 0 < D J)
    (hl : ∀ s, 0 < ∑ J, P J * L J s) :
    ∃ a : S → ℝ, 0 ≤ a ∧ IsMinOn (fun b : S → ℝ => ∑ J, P J * D J *
      exp (∑ s, L J s * b s)) (Set.Ici 0) a := by
  let F := fun b : S → ℝ => ∑ J, P J * D J * exp (∑ s, L J s * b s)
  have hcont : Continuous F := by unfold F; fun_prop
  obtain ⟨J, hJ, _⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨K, _, hK⟩ := exists_min_image univ D ⟨J, hJ⟩
  let R := fun s => (F 0 / D K) / (∑ J, P J * L J s)
  have bound (a : S → ℝ) (ha : 0 ≤ a) (hf : F a ≤ F 0) : a ≤ R := by
    intro s
    apply (le_div_iff₀ (hl s)).mpr
    apply (le_div_iff₀ (hd K)).mpr
    rw [mul_comm (a s)]
    refine le_trans (mul_le_mul_of_nonneg_right (single_le_sum (s := univ)
      (f := fun t => (∑ J, P J * L J t) * a t) (fun t _ => mul_nonneg (hl t).le (ha t))
      (mem_univ s)) (hd K).le) (le_trans ?_ hf)
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_le_sum fun I _ => ?_
    rw [← mul_sum, mul_assoc (P I) (D I)]
    apply mul_le_mul_of_nonneg_left _ (hp I)
    simp only [← mul_assoc, ← sum_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (show (∑ t, L I t * a t) ≤ exp (∑ t, L I t * a t)
      by linarith only [Real.add_one_le_exp (∑ t, L I t * a t)]) (hd K).le |>.trans
      (mul_le_mul_of_nonneg_right (hK I (mem_univ _)) (exp_pos _).le)
  have h0 : (0 : S → ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, bound 0 le_rfl le_rfl⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨a, ha.1, fun b hb => ?_⟩
  rcases le_total (F b) (F 0) with h | h
  · exact hmin ⟨hb, bound b hb h⟩
  · exact (hmin h0).trans h

private theorem cap_optimality (P D : Ω → ℝ) (L : Ω → S → ℝ) (a : S → ℝ)
    (ha : 0 ≤ a) (hmin : IsMinOn (fun b : S → ℝ => ∑ J, P J * D J *
      exp (∑ s, L J s * b s)) (Set.Ici 0) a) (s : S) :
    let g := ∑ J, P J * D J * exp (∑ t, L J t * a t) * L J s
    0 ≤ g ∧ (0 < a s → g = 0) := by
  classical
  let F := fun t : ℝ => ∑ J, P J * D J * exp ((∑ k, L J k * a k) + t * L J s)
  have hmin' (t : ℝ) (ht : 0 ≤ a s + t) : F 0 ≤ F t := by
    let b := fun k => a k + if k = s then t else 0
    have hb : 0 ≤ b := by
      intro k
      by_cases h : k = s
      · subst k; simpa [b] using ht
      · simpa [b, h] using ha k
    simpa [F, b, mul_add, sum_add_distrib, mul_ite, mul_comm t] using hmin (show b ∈ Set.Ici 0 from hb)
  have hder : HasDerivAt F (∑ J, P J * D J * exp (∑ t, L J t * a t) * L J s) 0 := by
    unfold F
    apply HasDerivAt.fun_sum
    intro J _
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (L J s)).const_add
      (∑ k, L J k * a k)).exp.const_mul (P J * D J)
    simpa [mul_assoc] using h
  constructor
  · apply ge_of_tendsto hder.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (sub_nonneg.mpr (hmin' t (add_nonneg (ha s) (le_of_lt ht))))
  · intro hs
    have hloc : IsLocalMin F 0 := by
      filter_upwards [lt_mem_nhds (show -(a s) < 0 by linarith)] with t ht
      exact hmin' t (by linarith)
    exact hloc.hasDerivAt_eq_zero hder

private theorem cap_events [DecidableEq Ω] (P D : Ω → ℝ) (A : S → Finset Ω) (r : S → ℝ)
    (hp : ∀ J, 0 ≤ P J) (hs : ∑ J, P J = 1) (hd : ∀ J, 0 < D J)
    (hr : ∀ s, 0 < r s) (hm : ∀ s, ∑ J ∈ A s, P J = r s) {C : ℝ} (hC : 1 < C) :
    ∃ a : S → ℝ, 0 ≤ a ∧
      let w := fun J => P J * D J * exp (-(∑ s, if J ∈ A s then a s else 0))
      ∀ s, (∑ J ∈ A s, w J) ≤ C * r s * (∑ J, w J) ∧
        (0 < a s → (∑ J ∈ A s, w J) = C * r s * (∑ J, w J)) := by
  let L := fun J s => C * r s - if J ∈ A s then 1 else 0
  have hl (s) : 0 < ∑ J, P J * L J s := by
    simp only [L, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, mul_ite, mul_one,
      mul_zero, ← sum_filter, filter_univ_mem, hm]
    exact sub_pos.mpr (lt_mul_of_one_lt_left (hr s) hC)
  obtain ⟨a, ha, hmin⟩ := cap_minimum P D L hp hs hd hl
  refine ⟨a, ha, ?_⟩
  let w := fun J => P J * D J * exp (-(∑ s, if J ∈ A s then a s else 0))
  let B := exp (∑ t, C * r t * a t)
  have hb : 0 < B := exp_pos _
  have he (J) : P J * D J * exp (∑ t, L J t * a t) = B * w J := by
    simp only [L, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, w, B]
    rw [sub_eq_add_neg, exp_add]
    ring
  dsimp only
  intro s
  have h := cap_optimality P D L a ha hmin s
  have ht : (∑ J, P J * D J * exp (∑ t, L J t * a t) * L J s) =
      B * (C * r s * (∑ J, w J) - ∑ J ∈ A s, w J) := by
    simp only [he, L, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_univ_mem, ← sum_mul, ← mul_sum]
    ring
  simp only [ht, mul_nonneg_iff_of_pos_left hb, sub_nonneg, mul_eq_zero_iff_left hb.ne',
    sub_eq_zero] at h
  exact ⟨h.1, fun hs' => (h.2 hs').symm⟩

end Minimize

variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {m : ℕ} {C : ℝ}

noncomputable def absorbCap (v : ∀ i, ι i → Fin d → ℝ) (a : ∀ i, ι i → ℝ) (m : ℕ)
    (i : Fin d) (j : ι i) : Fin d → ℝ := exp (-a i j / m) • v i j

omit [∀ i, Fintype (ι i)] in
theorem capWeight_absorb (a : ∀ i, ι i → ℝ) (hm : 0 < m) (J : ∀ i, ι i) :
    capWeight p (absorbCap v a m) m J = capWeight p v m J * exp (-(∑ i, a i (J i))) := by
  have he : |∏ i, exp (-a i (J i) / m)| ^ m = exp (-(∑ i, a i (J i))) := by
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [abs_of_pos (prod_pos fun _ _ => exp_pos _), ← exp_sum, ← exp_nat_mul,
      mul_sum, ← sum_neg_distrib]
    simp only [mul_div_cancel₀ _ hm']
  unfold capWeight
  rw [show (Matrix.of fun i => absorbCap v a m i (J i)).det =
    (∏ i, exp (-a i (J i) / m)) * (Matrix.of fun i => v i (J i)).det from
      Matrix.det_mul_column _ _, abs_mul, mul_pow, he]
  ring

/-- Each capped row has conditional determinant moment at most `C Z`. Equality on
the active cap gives the original, rather than tilted, deletion budget. -/
theorem exists_absorbedCap (hp : ∀ i j, 0 < p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => v i (J i)).det ≠ 0)
    (hm : 0 < m) (hC : 1 < C) :
    ∃ a : ∀ i, ι i → ℝ, (∀ i j, 0 ≤ a i j) ∧
      let y := absorbCap v a m
      (∀ i j, capMoment p y m i (y i j) ≤ C * capZ p y m) ∧
      (∀ i j, 0 < a i j → capMoment p y m i (y i j) = C * capZ p y m) := by
  classical
  let P := fun J : ∀ i, ι i => ∏ i, p i (J i)
  let D := fun J : ∀ i, ι i => |(Matrix.of fun i => v i (J i)).det| ^ m
  let A := fun s : Σ i, ι i => univ.filter (fun J : ∀ i, ι i => J s.1 = s.2)
  let r := fun s : Σ i, ι i => p s.1 s.2
  obtain ⟨b, hb, h⟩ := cap_events P D A r (fun J => prod_nonneg fun _ _ => (hp _ _).le)
    (sum_frameProduct hsum) (fun J => pow_pos (abs_pos.mpr (hdet J)) _)
    (fun s => hp _ _) (fun s => sum_frameProduct_fiber hsum _ _) hC
  let a := fun i (j : ι i) => b ⟨i, j⟩
  let y := absorbCap v a m
  have he (J : ∀ i, ι i) :
      P J * D J * exp (-(∑ s, if J ∈ A s then b s else 0)) = capWeight p y m J := by
    dsimp only [y]
    rw [capWeight_absorb a hm, Fintype.sum_sigma]
    simp only [A, mem_filter, mem_univ, true_and, Fintype.sum_ite_eq]
    rfl
  have hc (i) (j : ι i) :
      capMoment p y m i (y i j) ≤ C * capZ p y m ∧
      (0 < a i j → capMoment p y m i (y i j) = C * capZ p y m) := by
    have hh := h ⟨i, j⟩
    simp only [he, A, r, capWeight_fiber hsum, mul_comm C (p i j), mul_assoc,
      mul_le_mul_iff_right₀ (hp i j), mul_right_inj' (hp i j).ne'] at hh
    exact hh
  exact ⟨a, fun i j => hb ⟨i, j⟩, fun i j => (hc i j).1, fun i j => (hc i j).2⟩

end PachSelection

end

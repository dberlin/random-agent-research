module

public import Basic

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped RealInnerProductSpace

variable {P : Type*} [Fintype P]

private lemma expandPair {K : P → P → ℝ} (hs : ∀ p q, K p q = K q p) (a b : P → ℝ) :
    pair K (a + b) (a + b) = pair K a a + 2 * pair K a b + pair K b b := by
  have swap (x y : P → ℝ) : pair K x y = pair K y x := by
    simp only [pair, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [hs p q]; ring
  have add (x y z : P → ℝ) : pair K (x + y) z = pair K x z + pair K y z := by
    simp only [pair, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  rw [add, swap a (a + b), swap b (a + b), add, add, swap b a]
  ring

variable [DecidableEq P] {K K' : P → P → ℝ} {w : P → ℝ} {c : P → ℕ} {m : ℕ} {γ : ℝ}

/-- Keep the linear-in-draw error before summing, rather than bounding each
score perturbation by its final-round value. -/
theorem Greedy.sharpEnergy (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hs : ∀ p q, K p q = K q p) (hd : ∀ p, K p p ≤ 1) (hp : 0 ≤ pair K w w)
    (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - K p q| ≤ γ) (run : Greedy K' w m c) :
    (∑ p, c p) = m ∧ pair K (residual w c m) (residual w c m) ≤
      (m : ℝ) + 4 * m * ((m : ℝ) + 1) * γ := by
  induction run with
  | start => simp [pair, residual]
  | @draw n c _ q best ih =>
    refine ⟨by simp [sum_add_distrib, ih.1], ?_⟩
    let a := residual w c (n + 1)
    let e := 8 * ((n : ℝ) + 1) * γ
    have avg : score K a q ≤ 2 * pair K a w + (1 + e) := by
      calc
        _ = ∑ p, w p * score K a q := by rw [← sum_mul, hw1, one_mul]
        _ ≤ ∑ p, (2 * (w p * ∑ r, a r * K r p) + w p * (1 + e)) := by
          refine sum_le_sum fun p _ => ?_
          rw [show 2 * (w p * ∑ r, a r * K r p) + w p * (1 + e) =
            w p * (2 * (∑ r, a r * K r p) + 1 + e) by ring]
          apply mul_le_mul_of_nonneg_left _ (hw p)
          have err := score_error hw hw1 ih.1 hγ he
          have cmp : score K a q ≤ score K a p + e := by
            dsimp [a, e]
            linarith only [best p, (abs_le.mp (err p)).2, (abs_le.mp (err q)).1, hγ]
          exact cmp.trans (add_le_add_left (add_le_add_right (hd p) _) _)
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, hw1, one_mul]; rfl
    let b : P → ℝ := fun p => if p = q then 1 else 0
    have one : 2 * pair K a b + pair K b b = score K a q := by simp [b, pair, score]
    have prev : residual w c n = a + w := by ext p; simp [a, residual]; ring
    have next : residual w (fun p => c p + if p = q then 1 else 0) (n + 1) = a + b := by
      ext p
      by_cases h : p = q <;> simp [h, a, b, residual]
      ring
    have old := ih.2
    rw [prev, expandPair hs] at old
    rw [next, expandPair hs, Nat.cast_add, Nat.cast_one]
    unfold e at avg
    linarith only [one, avg, hp, old]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : P → E}

omit [DecidableEq P] in
private lemma vectorEnergy (V : P → E) (a : P → ℝ) :
    pair (fun p q => ⟪V p, V q⟫) a a = ‖∑ p, a p • V p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, pair, mul_sum]

/-- Normalized residual in any real inner product space. -/
theorem Greedy.sharpSelection (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hV : ∀ p, ‖V p‖ ≤ 1) (hγ : 0 ≤ γ) (he : ∀ p q, |K' p q - ⟪V p, V q⟫| ≤ γ)
    (hm : 0 < m) (run : Greedy K' w m c) :
    ‖(m : ℝ)⁻¹ • ∑ p, residual w c m p • V p‖ ^ 2 ≤
      1 / (m : ℝ) + 4 * (1 + 1 / (m : ℝ)) * γ := by
  have hd (p : P) : ⟪V p, V p⟫ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (hV p)
  have hp : 0 ≤ pair (fun p q => ⟪V p, V q⟫) w w := by
    rw [vectorEnergy]; exact sq_nonneg _
  have h := (run.sharpEnergy hw hw1 (fun p q => real_inner_comm _ _) hd hp hγ he).2
  rw [vectorEnergy] at h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm'), mul_pow, inv_pow,
    ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (m : ℝ) ^ 2)]
  refine h.trans_eq ?_
  field_simp

theorem Greedy.exactSelection (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hV : ∀ p, ‖V p‖ ≤ 1) (hm : 0 < m) (run : Greedy (fun p q => ⟪V p, V q⟫) w m c) :
    ‖(m : ℝ)⁻¹ • ∑ p, residual w c m p • V p‖ ^ 2 ≤ 1 / (m : ℝ) := by
  simpa using run.sharpSelection hw hw1 hV (le_refl 0) (by intros; simp) hm

/-- With exact comparisons the panel size alone pays for the half-step,
including after restoring the omitted common contraction. -/
theorem Greedy.exactHalfStep {U Y : Type*} [Fintype U] [Nonempty U] [Fintype Y]
    {μ : Y → ℝ} {f : P → U → Y → ℂ} {ρ : ℝ} {v : ℕ}
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1) (hμ : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) (hf : ∀ p u y, ‖f p u y‖ ≤ 1) (hρ : 0 < ρ)
    (hsize : 4 * (Fintype.card U : ℝ) * (max 1 v : ℕ) ^ 2 / ρ ^ 2 ≤ m)
    (run : Greedy (gram μ f) w m c) (u : U) (g : Y → ℂ) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖mix (empirical c m) (fun p => mix μ (fun y => f p u y * g y)) -
      mix w (fun p => mix μ (fun y => f p u y * g y))‖ ≤ ρ / (2 * (max 1 v : ℕ)) := by
  have hU : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : 0 < ((max 1 v : ℕ) : ℝ) := by positivity
  have hm : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hs (p q : P) : gram μ f p q = gram μ f q p := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
    rw [real_inner_comm]
  have hd (p : P) : gram μ f p p ≤ 1 := by
    calc
      _ ≤ ∑ _i : U, ∑ y, μ y / Fintype.card U := by
        refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
        rw [real_inner_self_eq_norm_sq]
        exact mul_le_of_le_one_right (div_nonneg (hμ y) hU.le)
          (pow_le_one₀ (norm_nonneg _) (hf p i y))
      _ = 1 := by simp [← sum_div, hμ1, hU.ne']
  have hp : 0 ≤ pair (gram μ f) w w := by
    rw [gram_energy]
    exact sum_nonneg fun _ _ => sum_nonneg fun y _ =>
      mul_nonneg (div_nonneg (hμ y) hU.le) (sq_nonneg _)
  have energy := (run.sharpEnergy hw hw1 hs hd hp (le_refl 0) (by intros; simp)).2
  rw [gram_energy, mul_zero, add_zero] at energy
  let z := fun y => mix (residual w c m) (fun p => f p u y)
  have hu : ∑ y, μ y / Fintype.card U * ‖z y‖ ^ 2 ≤ (m : ℝ) := by
    refine le_trans ?_ energy
    exact single_le_sum (f := fun i : U => ∑ y, μ y / Fintype.card U *
      ‖mix (residual w c m) (fun p => f p i y)‖ ^ 2)
      (fun _ _ => sum_nonneg fun y _ =>
        mul_nonneg (div_nonneg (hμ y) hU.le) (sq_nonneg _)) (mem_univ u)
  have hz : (∑ y, μ y * ‖z y‖ ^ 2) / Fintype.card U ≤ (m : ℝ) := by
    simpa only [sum_div, div_mul_eq_mul_div] using hu
  have hsq := (restore_contraction hμ hμ1 z g hg).trans ((div_le_iff₀ hU).mp hz)
  let t := fun p => mix μ (fun y => f p u y * g y)
  have center : (m : ℝ) • (mix (empirical c m) t - mix w t) = mix μ (fun y => z y * g y) := by
    have h (p : P) : (m : ℝ) * (empirical c m p - w p) = residual w c m p := by
      rw [mul_sub, empirical, mul_div_cancel₀ _ hm.ne']; rfl
    unfold mix
    rw [← sum_sub_distrib, smul_sum]
    simp only [← sub_smul, ← mul_smul, h]
    simp only [t, z, mix, smul_sum, sum_mul, smul_mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [smul_comm (residual _ _ _ _) (μ _)]
  rw [← center, norm_smul, Real.norm_eq_abs, abs_of_pos hm, mul_pow] at hsq
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity : 0 < (2 * ((max 1 v : ℕ) : ℝ)) ^ 2)]
  have size := (div_le_iff₀ (by positivity : 0 < ρ ^ 2)).mp hsize
  change ‖mix (empirical c m) t - mix w t‖ ^ 2 * _ ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ((max 1 v : ℕ) : ℝ)),
    mul_le_mul_of_nonneg_left size hm.le]

#print axioms Greedy.sharpEnergy
#print axioms Greedy.sharpSelection
#print axioms Greedy.exactSelection
#print axioms Greedy.exactHalfStep

end
end ThresholdCounting

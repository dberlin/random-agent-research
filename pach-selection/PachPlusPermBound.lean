module

public import Mathlib

/-! # Bounded differences under a uniform permutation

Average over one more unrevealed position at a time. Completions which differ
at that position are coupled by a single transposition. The same averaging
argument controls the second moment of a Hilbert-space valued observable. -/

@[expose] public section
namespace PachSelection.PlusPerm
open Finset Equiv Real
open scoped BigOperators InnerProductSpace
noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ}

/-- A transposition of two of the assigned labels. -/
def SwapBound (f : Perm I → E) (c : ℝ) : Prop :=
  ∀ (σ : Perm I) i j, ‖f (swap i j * σ) - f σ‖ ≤ c

variable [Module ℚ≥0 E]

omit [Fintype I] [DecidableEq I] in
private theorem avg_norm {s : Finset I} (x : I → E) :
    ‖𝔼 i ∈ s, x i‖ ≤ 𝔼 i ∈ s, ‖x i‖ := by
  simp only [expect, ← NNRat.cast_smul_eq_nnqsmul ℝ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (NNRat.cast_nonneg _ : (0 : ℝ) ≤ (((s.card : ℚ≥0)⁻¹ : ℚ≥0) : ℝ)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private theorem resample {F : Type*} [AddCommMonoid F] [Module ℚ≥0 F]
    {s : Finset I} (hs : s.Nonempty) (a : I) (g : Perm I → F) :
    (𝔼 σ : Perm I, 𝔼 i ∈ s, g (σ * swap a i)) = 𝔼 σ, g σ := by
  rw [expect_comm]
  refine (expect_congr rfl (g := fun _ => 𝔼 σ, g σ) fun i _ => ?_).trans (expect_const hs _)
  exact Fintype.expect_equiv (Equiv.mulRight (swap a i)) _ _ (fun _ => rfl)

/-- If two permutations agree outside `s`, their previously averaged values agree.
Enlarging `s` by `a` takes a uniform average of values of diameter at most `c`. -/
private theorem expose {f : Perm I → E} (hf : SwapBound f c)
    (P : ℕ → (Perm I → E) → Prop) (h0 : P 0 f)
    (step : ∀ n g (s : Finset I) (a : I), P n g → s.Nonempty →
      (∀ σ : Perm I, ∀ i ∈ s, ∀ j ∈ s, ‖g (σ * swap a i) - g (σ * swap a j)‖ ≤ c) →
      P (n+1) (fun σ => 𝔼 i ∈ s, g (σ * swap a i))) :
    P (Fintype.card I) (fun _ => 𝔼 σ, f σ) := by
  have aux (s : Finset I) : ∃ g : Perm I → E, P s.card g ∧ SwapBound g c ∧
      (𝔼 σ, g σ) = (𝔼 σ, f σ) ∧
      ∀ σ τ : Perm I, (∀ x ∉ s, σ x = τ x) → g σ = g τ := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f, h0, hf, rfl, fun σ τ h => congrArg f (Equiv.ext fun x => h x (notMem_empty _))⟩
    | @insert a s ha ih =>
      obtain ⟨g, hp, hg, hm, hi⟩ := ih
      let t := insert a s
      have ht : t.Nonempty := insert_nonempty _ _
      have hx (x : I) (h : x ∉ s) (hne : x ≠ a) : x ∉ t := by simp [t, hne, h]
      refine ⟨fun σ => 𝔼 i ∈ t, g (σ * swap a i), ?_, ?_, (resample ht a g).trans hm, ?_⟩
      · rw [card_insert_of_notMem ha]
        refine step _ _ t a hp ht fun σ i hi' j hj => ?_
        have he : g (σ * swap a i) = g (swap (σ j) (σ i) * (σ * swap a j)) := by
          apply hi
          intro x h
          by_cases hxa : x = a
          · subst x; simp
          have hxi : x ≠ i := ne_of_mem_of_not_mem hi' (hx x h hxa) |>.symm
          have hxj : x ≠ j := ne_of_mem_of_not_mem hj (hx x h hxa) |>.symm
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxi,
            swap_apply_of_ne_of_ne hxa hxj, swap_apply_of_ne_of_ne (σ.injective.ne hxj)
              (σ.injective.ne hxi)]
        rw [he]
        exact hg _ _ _
      · intro σ u v
        rw [← expect_sub_distrib]
        refine (avg_norm _).trans (expect_le ht fun i _ => ?_)
        rw [mul_assoc]
        exact hg _ _ _
      · intro σ τ h
        let e : Perm I := τ⁻¹ * σ
        have he (x) : τ (e x) = σ x := by simp [e]
        have fixed (x) (hxt : x ∉ t) : e x = x := τ.injective ((he x).trans (h x hxt))
        have mem (x) : x ∈ t ↔ e x ∈ t := by
          constructor
          · intro hxt
            by_contra hn
            exact hn ((e.injective (fixed (e x) hn)).symm ▸ hxt)
          · intro hxt
            by_contra hn
            rw [fixed x hn] at hxt
            exact hn hxt
        refine expect_equiv e mem fun i hit => hi _ _ fun x hxs => ?_
        by_cases hxa : x = a
        · subst x; simp only [Perm.mul_apply, swap_apply_left, he]
        have hn := hx x hxs hxa
        have hxi := (ne_of_mem_of_not_mem hit hn).symm
        have hxe := (ne_of_mem_of_not_mem ((mem i).mp hit) hn).symm
        simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxi,
          swap_apply_of_ne_of_ne hxa hxe] using h x hn
  obtain ⟨g, hp, _, hm, hi⟩ := aux univ
  have he : g = fun _ => 𝔼 σ, f σ := by
    funext σ
    rw [← hm, show (𝔼 τ, g τ) = 𝔼 _τ : Perm I, g σ from
      expect_congr rfl fun τ _ => hi τ σ (by simp), Fintype.expect_const]
  rwa [card_univ, he] at hp

omit [Fintype I] [DecidableEq I] in
/-- Symmetrization: `exp (-E X) ≤ E exp (-X)` by the tangent inequality;
the independent copy then gives `E cosh (X-X')`. -/
private theorem local_exp {s : Finset I} (hs : s.Nonempty) (x : I → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, |x i - x j| ≤ c) :
    (𝔼 i ∈ s, exp (x i)) ≤ exp (c^2/2) * exp (𝔼 i ∈ s, x i) := by
  let m := 𝔼 i ∈ s, x i
  have hneg : exp (-m) ≤ 𝔼 i ∈ s, exp (-x i) := by
    calc
      _ = 𝔼 i ∈ s, exp (-m) * (m - x i + 1) := by
        rw [← mul_expect, expect_add_distrib, expect_sub_distrib, expect_const hs,
          expect_const hs, show (𝔼 i ∈ s, x i) = m from rfl, sub_self, zero_add, mul_one]
      _ ≤ _ := expect_le_expect fun i _ => by
        simpa only [← exp_add, sub_eq_add_neg, neg_add_cancel_left] using
          mul_le_mul_of_nonneg_left (add_one_le_exp (m - x i)) (exp_pos (-m)).le
  have hb : (𝔼 i ∈ s, 𝔼 j ∈ s, cosh (x i - x j)) ≤ exp (c^2/2) := by
    refine expect_le hs fun i hi => expect_le hs fun j hj =>
      (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr ((h i hi j hj).trans (le_abs_self _)))
      (by norm_num)
  simp only [cosh_eq, neg_sub] at hb
  simp only [sub_eq_add_neg, exp_add, ← expect_div, expect_add_distrib,
    ← mul_expect, ← expect_mul] at hb
  rw [← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left hneg (expect_nonneg fun _ _ => (exp_pos _).le)).trans ?_
  linarith only [hb]

/-- Exponential moment bound, including the factor `1/2`. -/
theorem exp_bound {f : Perm I → ℝ} (hf : SwapBound f c) :
    (𝔼 σ, exp (f σ)) ≤ exp (Fintype.card I * c^2 / 2) * exp (𝔼 σ, f σ) := by
  let P (n : ℕ) (g : Perm I → ℝ) :=
    (𝔼 σ, exp (f σ)) ≤ exp (n * c^2 / 2) * 𝔼 σ, exp (g σ)
  have h0 : P 0 f := by simp [P]
  suffices P (Fintype.card I) (fun _ => 𝔼 σ, f σ) by
    simpa only [P, Fintype.expect_const] using this
  refine expose hf P h0 fun n g s a hp hs h => ?_
  have hh := expect_le_expect (s := univ) (fun σ _ =>
    local_exp hs (fun i => g (σ * swap a i)) (by simpa only [Real.norm_eq_abs] using h σ))
  rw [resample hs a (fun σ => exp (g σ)), ← mul_expect] at hh
  refine le_trans hp ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc, ← exp_add, Nat.cast_succ]
  congr 2
  ring

/-- Normalized one-sided permutation bounded differences. -/
theorem upper_tail {f : Perm I → ℝ} (hf : SwapBound f c) (hc : 0 < c)
    (hk : 0 < Fintype.card I) {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 σ, {σ | (𝔼 τ, f τ) + t ≤ f σ}.indicator (1 : Perm I → ℝ) σ) ≤
      exp (-(t^2) / (2 * Fintype.card I * c^2)) := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hk
  let r := t / (Fintype.card I * c^2)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : SwapBound (fun σ => r * f σ) (r*c) := by
    intro σ i j
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hf σ i j) hr
  have he := exp_bound h
  rw [← mul_expect] at he
  apply le_of_mul_le_mul_right _ (exp_pos (r * ((𝔼 τ, f τ) + t)))
  rw [expect_mul]
  refine le_trans (expect_le_expect ?_) (he.trans_eq ?_)
  · intro σ _
    by_cases hσ : (𝔼 τ, f τ) + t ≤ f σ
    · rw [Set.indicator_of_mem hσ, Pi.one_apply, one_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ hr)
    · rw [Set.indicator_of_notMem hσ, zero_mul]
      exact (exp_pos _).le
  · rw [← exp_add, ← exp_add]
    congr 1
    unfold r
    field_simp
    ring

omit [Fintype I] [DecidableEq I] in
private theorem local_square {s : Finset I} (hs : s.Nonempty) (x : I → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖x i - x j‖ ≤ c) :
    (𝔼 i ∈ s, ‖x i‖^2) ≤ ‖𝔼 i ∈ s, x i‖^2 + c^2/2 := by
  have h2 : (𝔼 i ∈ s, 𝔼 j ∈ s, ‖x i - x j‖^2) ≤ c^2 :=
    expect_le hs fun i hi => expect_le hs fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (h i hi j hj) _
  have hinner : (𝔼 i ∈ s, 𝔼 j ∈ s, ⟪x i, x j⟫_ℝ) = ‖𝔼 i ∈ s, x i‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, expect, ← NNRat.cast_smul_eq_nnqsmul ℝ,
      real_inner_smul_left, real_inner_smul_right, smul_eq_mul, sum_inner, inner_sum, mul_sum]
    exact sum_comm
  simp only [norm_sub_sq_real, expect_add_distrib, expect_sub_distrib, expect_const hs,
    ← mul_expect, hinner] at h2
  linarith only [h2]

/-- Hilbert-space version: one pays half the squared diameter per exposure. -/
theorem squared_deviation {f : Perm I → E} (hf : SwapBound f c) :
    (𝔼 σ, ‖f σ - 𝔼 τ, f τ‖^2) ≤ Fintype.card I * c^2 / 2 := by
  let m := 𝔼 τ, f τ
  let P (n : ℕ) (g : Perm I → E) :=
    (𝔼 σ, ‖f σ - m‖^2) ≤ (𝔼 σ, ‖g σ - m‖^2) + n * c^2 / 2
  have h0 : P 0 f := by simp [P]
  suffices P (Fintype.card I) (fun _ => 𝔼 σ, f σ) by simpa [P, m] using this
  refine expose hf P h0 fun n g s a hp hs h => ?_
  have hh := expect_le_expect (s := univ) (fun σ _ =>
    local_square hs (fun i => g (σ * swap a i) - m) (by simpa only [sub_sub_sub_cancel_right] using h σ))
  rw [resample hs a (fun σ => ‖g σ - m‖^2), expect_add_distrib, Fintype.expect_const] at hh
  simp only [expect_sub_distrib, expect_const hs] at hh
  unfold P at hp ⊢
  rw [Nat.cast_succ]
  linarith only [hp, hh]

#check upper_tail
#print axioms upper_tail
#print axioms squared_deviation

end
end PachSelection.PlusPerm

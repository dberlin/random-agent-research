module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MixedMargin.Budget

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A restricted sum divided by the size of the entire population. -/
def mean (s : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ s, f i) / Fintype.card ι

def fraction (s : Finset ι) : ℝ := (s.card : ℝ) / Fintype.card ι

private theorem mean_one (s : Finset ι) : mean s (fun _ => 1) = fraction s := by
  simp [mean, fraction]

private theorem mean_nonneg {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ mean s f := div_nonneg (Finset.sum_nonneg hf) (Nat.cast_nonneg _)

private theorem cauchy (s : Finset ι) (r f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (he : ∀ i ∈ s, r i ^ 2 = f i * g i) : mean s r ^ 2 ≤ mean s f * mean s g := by
  unfold mean
  rw [div_pow, div_mul_div_comm, sq (Fintype.card ι : ℝ)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg fun i hi => (he i hi).le)
    (by positivity)

private theorem secondMoment (s : Finset ι) (f : ι → ℝ) :
    mean s f ^ 2 ≤ fraction s * mean s (fun i => f i ^ 2) := by
  rw [← mean_one]
  exact cauchy s f _ _ (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _)
    (fun _ _ => (one_mul _).symm)

/-- Cauchy on `u` and `1/u`, then on `1/u` and the constant function. -/
private theorem retained (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 < u i)
    (hs : 0 < fraction s) :
    fraction s ^ 3 ≤ mean s u ^ 2 * mean s (fun i => (u i)⁻¹ ^ 2) := by
  have h := cauchy s (fun _ => 1) u (fun i => (u i)⁻¹)
    (fun i _ => (hu i).le) (fun i _ => (inv_pos.mpr (hu i)).le)
    (fun i _ => by rw [one_pow, mul_inv_cancel₀ (hu i).ne'])
  rw [mean_one] at h
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = (fraction s ^ 2) ^ 2 := by ring
    _ ≤ (mean s u * mean s (fun i => (u i)⁻¹)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ = _ := mul_pow _ _ 2
    _ ≤ mean s u ^ 2 * (fraction s * mean s (fun i => (u i)⁻¹ ^ 2)) :=
      mul_le_mul_of_nonneg_left (secondMoment s _) (sq_nonneg _)
    _ = _ := by ring

/-- Scalar data supplied by one side of the rectangle. -/
structure Bounds (x b c h k : ℝ) : Prop where
  b_nonneg : 0 ≤ b
  b_lt : b < 1
  c_nonneg : 0 ≤ c
  c_le : c ≤ x
  spent : b ^ 2 < c ∨ b = 0 ∧ c = 0
  h_nonneg : 0 ≤ h
  k_nonneg : 0 ≤ k
  correction : k ^ 2 ≤ (1 - b) * (x - c)
  leverage : (1 - b) ^ 3 ≤ h ^ 2 * (1 - b ^ 2 / c)

section

variable [Nonempty ι] [DecidableEq ι]

/-- Charge exceptional rows to their actual squared weights. The empty exceptional
set is included: when `c = 0` the quotient `b ^ 2 / c` evaluates to zero. -/
theorem oneSide (E : Finset ι) (u z : ι → ℝ) {x : ℝ}
    (hu : ∀ i, 0 < u i) (hz : ∀ i ∈ Eᶜ, 0 ≤ z i)
    (hnorm : mean Finset.univ (fun i => (u i)⁻¹ ^ 2) = 1)
    (hx : x < 1) (hc : mean E (fun i => u i ^ 2) ≤ x)
    (hz₂ : mean Eᶜ (fun i => z i ^ 2) ≤ x - mean E (fun i => u i ^ 2)) :
    Bounds x (fraction E) (mean E (fun i => u i ^ 2)) (mean Eᶜ u) (mean Eᶜ z) := by
  let b := fraction E
  let c := mean E (fun i => u i ^ 2)
  let v := fun i => (u i)⁻¹ ^ 2
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc₀ : 0 ≤ c := mean_nonneg fun _ _ => sq_nonneg _
  have hsplit : mean E v + mean Eᶜ v = 1 := by
    unfold mean
    rw [← add_div, Finset.sum_add_sum_compl]
    exact hnorm
  have hgood : 0 ≤ mean Eᶜ v := mean_nonneg fun _ _ => sq_nonneg _
  have hbad : b ^ 2 ≤ c * mean E v := by
    have he := cauchy E (fun _ => 1) (fun i => u i ^ 2) v
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      (fun i _ => by dsimp [v]; rw [← mul_pow, mul_inv_cancel₀ (hu i).ne'])
    rw [mean_one] at he
    exact he
  have hbc : b ^ 2 ≤ c := hbad.trans (mul_le_of_le_one_right hc₀ (by linarith))
  have hb₁ : b < 1 := by nlinarith only [hbc, show c ≤ x from hc, hx, sq_nonneg (b - 1)]
  have hfrac : fraction Eᶜ = 1 - b := by
    apply eq_sub_of_add_eq
    unfold b fraction
    rw [← add_div, add_comm, ← Nat.cast_add, Finset.card_add_card_compl]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have ha : 0 < 1 - b := sub_pos.mpr hb₁
  have hret := retained Eᶜ u hu (hfrac.symm ▸ ha)
  rw [hfrac] at hret
  have hv : 0 < mean Eᶜ v := by
    by_contra! h
    exact (pow_pos ha 3).not_ge (hret.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
  have hcost : b ^ 2 / c ≤ mean E v := by
    rcases hc₀.eq_or_lt with h | h
    · rw [← h, div_zero]
      exact mean_nonneg fun _ _ => sq_nonneg _
    · exact (div_le_iff₀ h).mpr (by rw [mul_comm]; exact hbad)
  refine ⟨hb, hb₁, hc₀, hc, ?_, mean_nonneg (fun i _ => (hu i).le), mean_nonneg hz, ?_, ?_⟩
  · rcases hc₀.eq_or_lt with h | h
    · exact Or.inr ⟨by change b = 0; nlinarith only [hbc, h], h.symm⟩
    · exact Or.inl (hbad.trans_lt (mul_lt_of_lt_one_right h (by linarith)))
  · have hk := secondMoment Eᶜ z
    rw [hfrac] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left hz₂ ha.le)
  · exact hret.trans (mul_le_mul_of_nonneg_left
      (show mean Eᶜ v ≤ 1 - b ^ 2 / c by linarith only [hsplit, hcost]) (sq_nonneg _))

end

/-- Sum an entrywise margin bound over the retained rectangle, normalizing by
its ambient area rather than by the number of retained pairs. -/
theorem pairing (s : Finset ι) (t : Finset κ) (u z : ι → ℝ) (v w : κ → ℝ)
    (P : ι → κ → ℝ) (hp : ∀ i ∈ s, ∀ j ∈ t, u i * v j - z i * w j ≤ P i j) :
    mean s u * mean t v - mean s z * mean t w ≤
      (∑ i ∈ s, ∑ j ∈ t, P i j) / ((Fintype.card ι : ℝ) * Fintype.card κ) := by
  unfold mean
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, Finset.sum_mul_sum, Finset.sum_mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (hp i hi)

end

end MixedMargin.Budget

module

public import MarginProjection

@[expose] public section

namespace MixedMargin.Dual

open Budget Envelope Projection Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι] {Q : ι → ι → ℝ}

private theorem adjoint (h : IsProjection Q) (b : ι → ℝ) (Y : ι → κ → ℝ) (j : κ) :
    ∑ i, b i * project Q Y i j = ∑ i, (∑ k, Q i k * b k) * Y i j := by
  simp only [project, mul_sum, sum_mul, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [h.symm k i, mul_comm (b k)]

private theorem residual (h : IsProjection Q) (b : ι → ℝ) :
    ∑ i, (b i - ∑ k, Q i k * b k) ^ 2 ≤ ∑ i, b i ^ 2 := by
  let p := fun i => ∑ k, Q i k * b k
  have hp : ∑ i, b i * p i = ∑ i, p i * p i := by
    have e := adjoint h b (project Q (fun i (_ : Unit) => b i)) ()
    simp only [h.fixed] at e
    exact e
  change ∑ i, (b i - p i) ^ 2 ≤ _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp]
  simp only [sq]
  have hn : 0 ≤ ∑ i, p i * p i := sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

variable [Fintype κ] [DecidableEq κ] {D d : ℝ} {w u : ι → ℝ} {v : κ → ℝ} {M : ι → κ → ℝ}

/-- Column deletion, orthogonal residual and row damping are contractions. -/
theorem witness_operator (h : IsProjection Q) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (hop : ∀ a : ι → ℝ, ∑ j, (∑ i, a i * scaled u v M i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2) (a : ι → ℝ) :
    ∑ j, (∑ i, a i * witness D Q w u v M i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2 := by
  let b := fun i => a i * w i
  refine le_trans ?_ ((hop (fun i => b i - ∑ k, Q i k * b k)).trans
    (mul_le_mul_of_nonneg_left ((residual h b).trans ?_) (by positivity)))
  · refine sum_le_sum fun j _ => ?_
    unfold witness Certificate.entry
    split_ifs with hj
    · simp only [mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · apply le_of_eq
      simp only [sub_mul, sum_sub_distrib, ← adjoint h b, ← mul_assoc (a _) (w _)]
      simp only [b, scaled, mul_sub, sum_sub_distrib]
  · refine sum_le_sum fun i _ => ?_
    unfold b
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hw i) (hw' i))

def normalized (D : ℝ) (Q : ι → ι → ℝ) (w u : ι → ℝ) (v : κ → ℝ) (M : ι → κ → ℝ)
    (i : ι) (j : κ) : ℝ :=
  D / √((Fintype.card ι : ℝ) * Fintype.card κ) * witness D Q w u v M i j

variable [Nonempty ι] [Nonempty κ] [DecidableEq ι] {E : Finset ι}

/-- One unit operator test works simultaneously for every admissible X and A. -/
theorem normalized_dual (h : IsProjection Q) (hD : 0 < D) (hx : d / D < 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (he : ∀ i ∈ Eᶜ, w i = 1)
    (hu : ∀ i, 0 < u i) (hnu : mean univ (fun i => (u i)⁻¹ ^ 2) = 1)
    (hc : ∀ i, Q i i ≤ D * u i ^ 2 / Fintype.card ι)
    (hb : (∑ i ∈ E, D * u i ^ 2 / Fintype.card ι) + (∑ i ∈ Eᶜ, Q i i) ≤ d)
    (hv : ∀ j, 0 < v j) (hnv : mean univ (fun j => (v j)⁻¹ ^ 2) = 1)
    (S : ι → κ → ℝ) (hs : ∀ i j, |S i j| = 1) (hM : ∀ i j, 1 ≤ S i j * M i j)
    (hop : ∀ a : ι → ℝ, ∑ j, (∑ i, a i * scaled u v M i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2) :
    (∀ a : ι → ℝ, ∑ j, (∑ i, a i * normalized D Q w u v M i j) ^ 2 ≤ ∑ i, a i ^ 2) ∧
    ∀ X A : ι → κ → ℝ, (∀ i j, 1 ≤ S i j * X i j) →
      (∀ j k, ∑ i, Q k i * (w i * A i j) = w k * A k j) →
      D * √((Fintype.card ι : ℝ) * Fintype.card κ) * R2 (d / D) ≤
        ∑ i, ∑ j, (X i j - A i j) * normalized D Q w u v M i j := by
  let N := (Fintype.card ι : ℝ) * Fintype.card κ
  have hn : 0 < N := by unfold N; positivity
  have hr := Real.sq_sqrt hn.le
  have factor (x : ℝ) (i : ι) (j : κ) :
      x * normalized D Q w u v M i j = D / √N * (x * witness D Q w u v M i j) :=
    mul_left_comm _ _ _
  constructor
  · intro a
    simp only [factor, ← mul_sum, mul_pow]
    refine (mul_le_mul_of_nonneg_left (witness_operator h hw hw' hop a)
      (sq_nonneg (D / √N))).trans_eq ?_
    rw [div_pow, hr]
    change D ^ 2 / N * (N / D ^ 2 * _) = _
    field_simp
  · intro X A hX hA
    have hp := (le_div_iff₀ hn).mp (h.pairing hD hx w hw he hu hnu hc hb v hv hnv S M X hs hM hop hX)
    have ha : ∑ i, ∑ j, A i j * witness D Q w u v M i j = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun j _ => h.witness_annihilate D w u v M (fun i => A i j) (hA j) j
    simp only [factor, ← mul_sum]
    simp only [sub_mul, sum_sub_distrib, ha, sub_zero]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ D / √N))
    change D * √N * _ = _
    have hsqrt : 0 < √N := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hsqrt.ne']
    linear_combination D * R2 (d / D) * hr

end

end MixedMargin.Dual

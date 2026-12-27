module

public import MarginCertificate

@[expose] public section

namespace MixedMargin.Projection

open Budget Certificate Envelope Finset

noncomputable section

variable {ι κ : Type*} [Fintype ι]

structure IsProjection (Q : ι → ι → ℝ) : Prop where
  symm : ∀ i k, Q i k = Q k i
  idem : ∀ i k, ∑ r, Q i r * Q r k = Q i k

/-- Both the input and its projection are in units of √(mn). -/
def scaled (u : ι → ℝ) (v : κ → ℝ) (M : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  u i * v j * M i j

def project (Q : ι → ι → ℝ) (Y : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  ∑ r, Q i r * Y r j

def rowCharge (D : ℝ) (Q : ι → ι → ℝ) (i : ι) : ℝ :=
  √((Fintype.card ι : ℝ) * Q i i / D)

def colCharge (D : ℝ) (C : ι → κ → ℝ) (j : κ) : ℝ :=
  √(D / Fintype.card ι) * √(∑ i, C i j ^ 2)

variable {Q : ι → ι → ℝ} {D d : ℝ}

theorem IsProjection.row_sq (h : IsProjection Q) (i : ι) :
    ∑ r, Q i r ^ 2 = Q i i := by
  refine Eq.trans (sum_congr rfl fun r _ => ?_) (h.idem i i)
  rw [sq, h.symm r i]

theorem IsProjection.diag_nonneg (h : IsProjection Q) (i : ι) : 0 ≤ Q i i := by
  rw [← h.row_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem IsProjection.fixed (h : IsProjection Q) (Y : ι → κ → ℝ) (i : ι) (j : κ) :
    project Q (project Q Y) i j = project Q Y i j := by
  simp only [project, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h.idem]

theorem colCharge_sq (hD : 0 < D) (C : ι → κ → ℝ) (j : κ) :
    colCharge D C j ^ 2 = D / Fintype.card ι * ∑ i, C i j ^ 2 := by
  rw [colCharge, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

/-- Apply Cauchy to the projected column itself, not the original column. -/
theorem IsProjection.correction (h : IsProjection Q) (hD : 0 < D)
    (Y : ι → κ → ℝ) (i : ι) (j : κ) :
    |project Q Y i j| ≤ rowCharge D Q i * colCharge D (project Q Y) j := by
  have : Nonempty ι := ⟨i⟩
  have hm : 0 < (Fintype.card ι : ℝ) := by positivity
  have hc := sum_mul_sq_le_sq_mul_sq univ (Q i) (fun r => project Q Y r j)
  rw [h.row_sq] at hc
  apply (sq_le_sq₀ (abs_nonneg _) (by unfold rowCharge colCharge; positivity)).mp
  rw [sq_abs, mul_pow, colCharge_sq hD, rowCharge,
    Real.sq_sqrt (div_nonneg (mul_nonneg hm.le (h.diag_nonneg i)) hD.le)]
  calc
    _ = project Q (project Q Y) i j ^ 2 := by rw [h.fixed]
    _ ≤ Q i i * ∑ r, project Q Y r j ^ 2 := hc
    _ = _ := by field_simp

variable [DecidableEq κ]

/-- Orthogonality holds for every column selector, even if some weights vanish. -/
theorem IsProjection.annihilate (h : IsProjection Q) (J : Finset κ) (w u : ι → ℝ)
    (v : κ → ℝ) (M : ι → κ → ℝ) (f : ι → ℝ)
    (hf : ∀ k, ∑ i, Q k i * (w i * f i) = w k * f k) (j : κ) :
    ∑ i, f i * entry J w u v M (project Q (scaled u v M)) i j = 0 := by
  by_cases hj : j ∈ J
  · simp [entry, hj]
  have hp (Y : ι → κ → ℝ) :
      ∑ i, w i * f i * project Q Y i j = ∑ k, w k * f k * Y k j := by
    simp only [project, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul]
    congr 1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hf k)
    rw [h.symm i k, mul_comm]
  simp only [entry, ite_eq_right hj, ← mul_assoc (f _) (w _), mul_comm (f _) (w _),
    mul_sub, sum_sub_distrib]
  exact sub_eq_zero.mpr (hp (scaled u v M)).symm

variable [Fintype κ]

/-- The discarded columns are selected using the actual projected lengths. -/
def witness (D : ℝ) (Q : ι → ι → ℝ) (w u : ι → ℝ) (v : κ → ℝ) (M : ι → κ → ℝ) :
    ι → κ → ℝ :=
  let C := project Q (scaled u v M)
  entry (univ.filter fun j => v j < colCharge D C j) w u v M C

theorem IsProjection.witness_annihilate (h : IsProjection Q) (D : ℝ) (w u : ι → ℝ)
    (v : κ → ℝ) (M : ι → κ → ℝ) (f : ι → ℝ)
    (hf : ∀ k, ∑ i, Q k i * (w i * f i) = w k * f k) (j : κ) :
    ∑ i, f i * witness D Q w u v M i j = 0 :=
  h.annihilate _ w u v M f hf j

variable [Nonempty ι] [Nonempty κ]

omit [DecidableEq κ] in
/-- The squared operator bound applied to rows of Q controls the column budget. -/
theorem IsProjection.column_budget (h : IsProjection Q) (hD : 0 < D)
    (ht : ∑ i, Q i i ≤ d) (Y : ι → κ → ℝ)
    (hop : ∀ a : ι → ℝ, ∑ j, (∑ i, a i * Y i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2) :
    mean univ (fun j => colCharge D (project Q Y) j ^ 2) ≤ d / D := by
  have hm : 0 < (Fintype.card ι : ℝ) := by positivity
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  simp only [mean, colCharge_sq hD, ← mul_sum]
  rw [sum_comm]
  calc
    _ ≤ D / Fintype.card ι * ((Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * d) /
        Fintype.card κ := by
      apply div_le_div_of_nonneg_right _ hn.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
      rw [mul_sum]
      exact sum_le_sum fun i _ => by simpa only [project, h.row_sq] using hop (Q i)
    _ = _ := by field_simp

variable [DecidableEq ι] {E : Finset ι} {u : ι → ℝ}

/-- Convert the unnormalized diagonal budget into a row certificate and a
pointwise cap, including on rows where the weight changed. -/
theorem IsProjection.rows (h : IsProjection Q) (hD : 0 < D)
    (hu : ∀ i, 0 < u i) (hn : mean univ (fun i => (u i)⁻¹ ^ 2) = 1)
    (hc : ∀ i, Q i i ≤ D * u i ^ 2 / Fintype.card ι)
    (hb : (∑ i ∈ E, D * u i ^ 2 / Fintype.card ι) + (∑ i ∈ Eᶜ, Q i i) ≤ d) :
    Side E u (rowCharge D Q) (d / D) ∧ (∀ i, rowCharge D Q i ≤ u i) ∧
      ∑ i, Q i i ≤ d := by
  have hm : 0 < (Fintype.card ι : ℝ) := by positivity
  have hz (i : ι) : rowCharge D Q i ≤ u i := by
    refine Real.sqrt_le_iff.mpr ⟨(hu i).le, ?_⟩
    rw [div_le_iff₀ hD, mul_comm, mul_comm (u i ^ 2)]
    exact (le_div_iff₀ hm).mp (hc i)
  refine ⟨⟨hu, hn, fun _ => Real.sqrt_nonneg _, fun i _ => hz i, ?_⟩, hz, ?_⟩
  · rw [← mul_le_mul_iff_right₀ hD, mul_div_cancel₀ _ hD.ne', mul_add]
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) hb
    · simp only [mean, div_eq_mul_inv, ← mul_assoc, sum_mul, mul_sum]
    · unfold mean
      rw [← mul_div_assoc, div_eq_mul_inv, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [rowCharge, Real.sq_sqrt (div_nonneg (mul_nonneg hm.le (h.diag_nonneg i)) hD.le)]
      field_simp
  · rw [← sum_add_sum_compl E (fun i => Q i i)]
    exact (add_le_add (sum_le_sum fun i _ => hc i) (le_refl _)).trans hb

/-- A single projected witness gives the normalized pairing for every X with
unit signed margins. Only the diagonal budget and the input operator bound
are needed; neither a projection error estimate nor a trace bound is assumed. -/
theorem IsProjection.pairing (h : IsProjection Q) (hD : 0 < D) (hx : d / D < 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (he : ∀ i ∈ Eᶜ, w i = 1)
    (hu : ∀ i, 0 < u i) (hnu : mean univ (fun i => (u i)⁻¹ ^ 2) = 1)
    (hc : ∀ i, Q i i ≤ D * u i ^ 2 / Fintype.card ι)
    (hb : (∑ i ∈ E, D * u i ^ 2 / Fintype.card ι) + (∑ i ∈ Eᶜ, Q i i) ≤ d)
    (v : κ → ℝ) (hv : ∀ j, 0 < v j) (hnv : mean univ (fun j => (v j)⁻¹ ^ 2) = 1)
    (S M X : ι → κ → ℝ) (hs : ∀ i j, |S i j| = 1) (hM : ∀ i j, 1 ≤ S i j * M i j)
    (hop : ∀ a : ι → ℝ, ∑ j, (∑ i, a i * scaled u v M i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2)
    (hX : ∀ i j, 1 ≤ S i j * X i j) :
    R2 (d / D) ≤ (∑ i, ∑ j, X i j * witness D Q w u v M i j) /
      ((Fintype.card ι : ℝ) * Fintype.card κ) := by
  obtain ⟨a, hz, ht⟩ := h.rows hD hu hnu hc hb
  have b := discard hv hnv (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (h.column_budget hD ht (scaled u v M) hop)
  exact Certificate.witness a b hx w hw he hz S M _ X hs hM (h.correction hD _) hX

end

end MixedMargin.Projection

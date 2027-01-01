module

public import FaceSignedLift

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A A₀ S : Matrix ι ι ℝ}

/-- Scaled Gram determinant at a given trial vector; the section functional
is its maximum. -/
def trial (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  A.det * (∏ i, v i^2) / ((v ⬝ᵥ A *ᵥ v) / (Fintype.card ι : ℝ))^(Fintype.card ι)

omit [DecidableEq ι] in
lemma energy_pos (ha : A.PosDef) {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i) : 0 < u ⬝ᵥ A *ᵥ u := by
  have hn : u ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro hz
    have hi := hu i
    rw [hz,Pi.zero_apply] at hi
    exact (not_le_of_gt zero_lt_one) hi
  simpa only [star_trivial] using ha.dotProduct_mulVec_pos hn

lemma trial_pos (ha : A.PosDef) {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i) : 0 < trial A u := by
  exact div_pos (mul_pos ha.det_pos (prod_pos fun i _ => sq_pos_of_pos
    (zero_lt_one.trans_le (hu i)))) (pow_pos (div_pos (energy_pos ha hu) (by positivity)) _)

lemma trial_log (ha : A.PosDef) {u : ι → ℝ} (hu : ∀ i, 1 ≤ u i) :
    log (trial A u) = log A.det + log (∏ i, u i^2) - (Fintype.card ι : ℝ) *
      log ((u ⬝ᵥ A *ᵥ u) / (Fintype.card ι : ℝ)) := by
  have hp : 0 < ∏ i, u i^2 := prod_pos fun i _ => sq_pos_of_pos (zero_lt_one.trans_le (hu i))
  have he := energy_pos ha hu
  rw [trial,Real.log_div (mul_pos ha.det_pos hp).ne' (by positivity),
    Real.log_mul ha.det_pos.ne' hp.ne',Real.log_pow]

lemma tangent {q u r : ℝ} (hq : 0 < q) (hu : 0 < u) (hr : 0 < r) :
    (q*r-u)/r ≤ q*log r - q*log (u/q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hu hq) hr)
  rw [Real.log_div (div_pos hu hq).ne' hr.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub,mul_sub,mul_one,← mul_div_assoc,mul_div_cancel₀ _ hq.ne'] at h'
  rw [sub_div,mul_div_cancel_right₀ _ hr.ne']
  linarith only [h']

/-- Simultaneous lift (12), stated directly as the existence of positive
trial lengths and with the actual regular determinant in the denominator.
No lower spectral cutoff for `A` is required. -/
theorem trial_lift (ha : A.PosDef) (ha₀ : A₀.PosDef) (hd : ∀ i, A₀ i i = 1)
    (hn : ∀ i j, i ≠ j → A i j ≤ 0) (hs : S.PosSemidef)
    {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) {r : ℝ} (hr : 0 < r)
    (he : (1 : ι → ℝ) ⬝ᵥ A₀ *ᵥ (1 : ι → ℝ) = (Fintype.card ι : ℝ)*r) :
    ∃ u : ι → ℝ, (∀ i, t i ≤ u i) ∧
      ((Fintype.card ι : ℝ)*r - t ⬝ᵥ A *ᵥ t)/r + log A.det +
        log (diagonal (fun i => t i^2) + S).det - (A*S).trace/r ≤
      log (trial A u / trial A₀ 1) := by
  obtain ⟨u,hu,hE,hD⟩ := lift hn hs ht
  have h₁ (i : ι) : 1 ≤ u i := (ht i).trans (hu i)
  have h₂ (i : ι) : 1 ≤ (1 : ι → ℝ) i := le_rfl
  have hq : 0 < (Fintype.card ι : ℝ) := by positivity
  have htd : (diagonal (fun i => t i^2)).PosDef :=
    Matrix.PosDef.diagonal (fun i => sq_pos_of_pos (zero_lt_one.trans_le (ht i)))
  have hlog := Real.log_le_log (htd.add_posSemidef hs).det_pos hD
  have hreg := Real.log_nonpos ha₀.det_pos.le (det_unit ha₀.posSemidef hd)
  have htan := tangent hq (energy_pos ha h₁) hr
  refine ⟨u,hu,?_⟩
  rw [Real.log_div (trial_pos ha h₁).ne' (trial_pos ha₀ h₂).ne',trial_log ha h₁,
    trial_log ha₀ h₂,he,mul_div_cancel_left₀ _ hq.ne']
  simp only [Pi.one_apply,one_pow,prod_const_one,Real.log_one]
  rw [sub_div] at htan ⊢
  have hE' := div_le_div_of_nonneg_right hE hr.le
  rw [add_div] at hE'
  linarith only [hlog,hreg,htan,hE']

end PachSelection.GramLift

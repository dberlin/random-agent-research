module

public import ExteriorConeBackwardError

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward.Cleared
open Finset Set

local notation "I" => Icc (-2.25:ℝ) 3.25

def D (R τ : ℝ) := R*(1-τ)

def E (R τ T : ℝ) := (8*(R^2-1)*T - 4*D R τ)/11

/-- Left minus right in the recurrence, cleared of both variable divisors.
The stored entry at offset `k-1` is `b k`, for `1 ≤ k ≤ n`. -/
def residual (R τ T : ℝ) (c b : ℕ → ℝ) (k : ℕ) :=
  D R τ*(b k - c k + b (k+2)) - E R τ T*b (k+1)

variable {n : ℕ} {R τ T x lower : ℝ} {c b e err extra : ℕ → ℝ}

lemma coefficient (hd : 0 < D R τ) (T : ℝ) :
    D R τ * (2*(((R-1/R)*T/(1-τ)-0.5)/2.75)) = E R τ T := by
  obtain ⟨hr,ht⟩ := mul_ne_zero_iff.mp hd.ne'
  unfold E D
  field_simp
  ring

/-- `Backward.defect` uses right minus left, so the sign reverses. -/
lemma residual_eq (hd : 0 < D R τ) (T : ℝ) (c b : ℕ → ℝ) (k : ℕ) :
    residual R τ T c b k = -(D R τ * defect ((R-1/R)*T/(1-τ)) c b k) := by
  rw [residual, ← coefficient hd, defect]
  ring

lemma abs_residual (hd : 0 < D R τ) (T : ℝ) (c b : ℕ → ℝ) (k : ℕ) :
    |residual R τ T c b k| = D R τ * |defect ((R-1/R)*T/(1-τ)) c b k| := by
  rw [residual_eq hd, abs_neg, abs_mul, abs_of_pos hd]

/-- No record of the rounded operations that produced the sweep is required. -/
structure Bound (n : ℕ) (R τ T : ℝ) (c b err : ℕ → ℝ) : Prop where
  end₁ : b (n+1) = 0
  end₂ : b (n+2) = 0
  step : ∀ k, 1 ≤ k → k ≤ n → |residual R τ T c b k| ≤ err k

lemma Bound.defect_le (h : Bound n R τ T c b err) (hl : 0 < lower) (hd : lower ≤ D R τ)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    |defect ((R-1/R)*T/(1-τ)) c b k| ≤ err k / lower := by
  rw [le_div_iff₀ hl, mul_comm]
  have hs := h.step k hk hkn
  rw [abs_residual (hl.trans_le hd)] at hs
  exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hs

private lemma weighted (h : Bound n R τ T c b err) (hl : 0 < lower) (hd : lower ≤ D R τ)
    (w : ℕ → ℝ) (hw : ∀ k, 1 ≤ k → 0 ≤ w k) :
    (∑ k ∈ range n, |defect ((R-1/R)*T/(1-τ)) c b (k+1)| * w (k+1)) ≤
      (∑ k ∈ range n, err (k+1) * w (k+1)) / lower := by
  rw [sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [mul_div_right_comm (err (k+1))]
  exact mul_le_mul_of_nonneg_right (h.defect_le hl hd (k+1) (by omega) (mem_range.mp hk))
    (hw (k+1) (by omega))

theorem first_error (h : Bound n R τ T c b err) (hl : 0 < lower) (hd : lower ≤ D R τ)
    (ha : (R-1/R)*T/(1-τ) ∈ I) (hx : x ∈ I) (hne : x ≠ (R-1/R)*T/(1-τ)) :
    |diffAt ((R-1/R)*T/(1-τ)) (series n c) x - reduced n b x / 2.75| ≤
      (∑ k ∈ range n, err (k+1) * (((k+1:ℕ):ℝ)^2 / 2.75)) / lower := by
  exact (Backward.first_error c h.end₁ h.end₂ ha hx hne).trans
    (weighted h hl hd (fun k => (k:ℝ)^2 / 2.75) (fun _ _ => by positivity))

/-- The second sweep reads twice the shifted first sweep. Its residual
acts through a first difference, with a second factor of `1/2.75` from
normalizing the first sweep. -/
theorem second_error (h : Bound n R τ T c b err)
    (he : Bound n R τ T (fun j => 2*b (j+1)) e extra)
    (hl : 0 < lower) (hd : lower ≤ D R τ) (ha : (R-1/R)*T/(1-τ) ∈ I)
    (hx : x ∈ I) (hne : x ≠ (R-1/R)*T/(1-τ)) :
    |diffAt ((R-1/R)*T/(1-τ)) (diffAt ((R-1/R)*T/(1-τ)) (series n c)) x -
      reduced n e x / 2.75^2| ≤
      ((∑ k ∈ range n, err (k+1) *
        (((k+1:ℕ):ℝ)^2 * (((k+1:ℕ):ℝ)^2-1) / (6*2.75^2))) +
        ∑ k ∈ range n, extra (k+1) * (((k+1:ℕ):ℝ)^2 / 2.75^2)) / lower := by
  rw [add_div]
  refine (Backward.second_error c h.end₁ h.end₂ he.end₁ he.end₂ ha hx hne).trans
    (add_le_add (weighted h hl hd (fun k => (k:ℝ)^2 * ((k:ℝ)^2-1) / (6*2.75^2)) ?_)
      (weighted he hl hd (fun k => (k:ℝ)^2 / 2.75^2) (fun _ _ => by positivity)))
  intro k hk
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ := sub_nonneg.mpr (one_le_pow₀ h₁ (n := 2))
  positivity

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Backward.Cleared

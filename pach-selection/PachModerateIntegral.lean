module

public import PachDeficitBounds
public import PachRegularDeficit

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real Finset FacetWeights

/-- Deficit at the normalization of the paper's four-coordinate calculation. -/
def dropAt {ι : Type} [DecidableEq ι] (I : Finset ι) (A : ArrayOn ι) := π/2 * (1 - ratio I A)

lemma dropAt_eq {ι : Type} [DecidableEq ι] {I : Finset ι} (hc : I.card = 4) (A : ArrayOn ι) :
    dropAt I A = deficit (probability I A) := by
  rw [dropAt, ratio, hc, deficit]
  ring

lemma dropAt_deriv {ι : Type} [DecidableEq ι] (hP : Plackett ι) {I : Finset ι}
    {A B : ArrayOn ι} (ha : Positive I A) (hb : Positive I B) (hd : ∀ i ∈ I, A i i = B i i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun u => dropAt I (segment A B u)) (-edgeSum I A B (segment A B t)/2) t := by
  have h := ((hP I A B ha hb hd t ht).const_sub 1).const_mul (π/2)
  rw [show -edgeSum I A B (segment A B t)/2 = π/2 * (-(edgeSum I A B (segment A B t)/π)) by
    field_simp]
  exact h

/-- Integrate the derivative lower bound on a positive definite segment.
Using an explicit primitive avoids any integrability premise on derivatives. -/
theorem dropAt_compare {ι : Type} [DecidableEq ι] (hP : Plackett ι) {I : Finset ι}
    {A B : ArrayOn ι} (ha : Positive I A) (hb : Positive I B) (hd : ∀ i ∈ I, A i i = B i i)
    {f : ℝ → ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ d : ℝ, HasDerivAt f d t ∧
      d ≤ -edgeSum I A B (segment A B t)/2) :
    f 1 - f 0 ≤ dropAt I B - dropAt I A := by
  have h₀ : segment A B 0 = A := by funext i j; simp [segment]
  have h₁ : segment A B 1 = B := by funext i j; simp [segment]
  have hcmp : (dropAt I (segment A B 0) - f 0) ≤ (dropAt I (segment A B 1) - f 1) := by
    apply endpoint_comparison (f := fun u => dropAt I (segment A B u) - f u) zero_le_one
    intro t ht
    obtain ⟨d,hf,hbnd⟩ := h t ht
    exact ⟨_, sub_nonneg.mpr hbnd, (dropAt_deriv hP ha hb hd t ht).sub hf⟩
  rw [h₀,h₁] at hcmp
  linarith only [hcmp]

/-- Integrated loss from the triangle phase. Combining it with the independent
star estimate yields the numerical gap over the regular comparator. -/
theorem moderate_integral {ι : Type} [DecidableEq ι] (hP : Plackett ι) {I : Finset ι}
    {A B : ArrayOn ι} (ha : Positive I A) (hb : Positive I B) (hd : ∀ i ∈ I, A i i = B i i)
    {m : ℝ} (hm : 0.051 ≤ m) (hm' : m ≤ 0.275) (hstar : -0.2*m^3 ≤ dropAt I A)
    (hder : ∀ t ∈ Set.Icc (0:ℝ) 1,
      m * (1 - 2/π * (adverseSum m - 5*(m / D₀ m)*(t*m/(1+t*m)))) ≤
        -edgeSum I A B (segment A B t)/2) : 0.0433 < dropAt I B := by
  let f (t : ℝ) := m * (t - 2/π * (t*adverseSum m - improvement m t))
  have H : f 1 - f 0 ≤ dropAt I B - dropAt I A := by
    apply dropAt_compare hP ha hb hd
    intro t ht
    have h := (hasDerivAt_id' t)
    have h₁ := ((((h.pow 2).const_mul m).div_const 2).sub
      (((h.pow 3).const_mul (m^2)).div_const 3)).const_mul (5*(m / D₀ m))
    have h₂ := (h.sub (((h.mul_const (adverseSum m)).sub h₁).const_mul (2/π))).const_mul m
    refine ⟨_, h₂, le_trans ?_ (hder t ht)⟩
    have hm₀ : 0 ≤ m := by linarith
    have ht₀ := ht.1
    have he : t*m - (t*m)^2 ≤ t*m/(1+t*m) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [pow_nonneg (mul_nonneg ht₀ hm₀) 3]
    apply mul_le_mul_of_nonneg_left _ hm₀
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ 2/π)
    rw [one_mul]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ (by unfold D₀; positivity : 0 ≤ 5*(m/D₀ m))
    norm_num
    linarith only [he]
  have h₀ : f 0 = 0 := by simp [f, improvement]
  have h₁ : f 1 = m * (1 - 2/π * (adverseSum m - improvement m 1)) := by simp [f]
  rw [h₀,h₁] at H
  linarith only [moderate_endpoint hm hm', H, hstar]

end PachSelection.Orthant

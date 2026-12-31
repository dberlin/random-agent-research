module

public import TiltDual

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Tilt
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {w b : I → ℝ} {d : ℝ}

lemma walsh_low {J : Finset I} (h : ∑ i ∈ J, w i ≤ d) : walsh J ∈ low w d := by
  intro K k
  have ne : J ≠ K := fun eq => k.not_ge (eq ▸ h)
  rw [walshCoeff,walsh_orthog,ite_eq_right ne]

lemma cutoff {g : Cube I → ℝ}
    (ann : ∀ f ∈ low w d, (∑ x, g x*f x) = 0) :
    ∃ D, d+D < totalW w ∧ HasWeightedDeg w D (fun x => walsh univ x*g x) := by
  let cost (J : Finset I) := ∑ i ∈ J, w i
  let good := (univ : Finset (Finset I)).filter fun J => d+cost J < totalW w
  obtain ⟨D,hD,top⟩ : ∃ D, d+D < totalW w ∧ ∀ J ∈ good, cost J ≤ D := by
    by_cases h : good.Nonempty
    · obtain ⟨J,hJ,max⟩ := exists_max_image good cost h
      exact ⟨cost J,(mem_filter.mp hJ).2,max⟩
    exact ⟨totalW w-d-1,by linarith,fun J hJ => (h ⟨J,hJ⟩).elim⟩
  refine ⟨D,hD,fun J h => ?_⟩
  have hi : ¬d+cost J < totalW w := fun le => h.not_ge (top J (mem_filter.mpr ⟨mem_univ _,le⟩))
  have opp : (∑ i ∈ Jᶜ, w i) ≤ d := by
    have hsum : (∑ i ∈ Jᶜ, w i) + cost J = totalW w := sum_compl_add_sum _ _
    linarith only [hi,hsum]
  have mul (x : Cube I) : walsh univ x*g x*walsh J x = g x*walsh Jᶜ x := by
    rw [mul_comm _ (g x),mul_assoc,walsh_mul,show symmDiff univ J = Jᶜ by
      ext i; simp [mem_symmDiff]]
  unfold walshCoeff unifAvg
  simp_rw [mul,ann _ (walsh_low opp),smul_zero]

theorem dual (w b : I → ℝ) (d : ℝ) :
    ∃ D, d+D < totalW w ∧ approxError .unconstrained w b d ≤ capacity w b D := by
  rcases le_or_gt (approxError .unconstrained w b d) 0 with trivial|positive
  · refine ⟨totalW w-d-1,by linarith,trivial.trans ?_⟩
    exact (maximum _ _ _).2 ⟨_,zero_test _ _,by simp [value,unifAvg]⟩
  let n : ℝ := Fintype.card (Cube I)
  have hn : 0 < n := card_cube_pos I
  have h (f) (hf : f ∈ low w d) :
      n * approxError .unconstrained w b d ≤ ∑ x, |f x-prodDensity b x| := by
    exact (le_inv_mul_iff₀ hn).mp (by
      simpa only [unifAvg,smul_eq_mul,n] using approxError_le_of_feasible
        (w := w) (b := b) (d := d) (conv := .unconstrained) (f := f) ⟨hf,trivial⟩)
  obtain ⟨g,bound,ann,big⟩ := normalize (low w d) (prodDensity b) (mul_pos hn positive) h
  obtain ⟨D,hd,deg⟩ := cutoff ann
  refine ⟨D,hd,le_trans ?_ ((maximum _ _ _).2 ⟨_,⟨?_,deg⟩,rfl⟩)⟩
  · have cancel (x : Cube I) : prodDensity b x*walsh univ x*(walsh univ x*g x) =
        g x*prodDensity b x := by
      rw [← mul_assoc,mul_assoc (prodDensity b x),← sq,walsh_sq,mul_one,mul_comm]
    unfold value unifAvg
    simp_rw [cancel,smul_eq_mul]
    exact (le_inv_mul_iff₀ hn).mpr big
  · intro x
    rw [abs_mul,abs_walsh,one_mul]
    exact bound x

end PartialComposition.ProductLaw.Tilt

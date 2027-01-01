module

public import PachRefineMomentRestart

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x f l τ b s A u : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}

theorem Lists.orthogonal (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (tiny : 20*exp (-x) ≤ 1) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (sn : 0 ≤ s) (gap : 1/8 ≤ b-s/2) (hx : 688 ≤ x) (cheap : 10*exp (-x)^2 ≤ exp (-s*x)/2)
    (margin : Margin x s f l b A u) :
    ∃ (J : Finset (Fin d)) (r : ℝ), 0 ≤ r ∧ stopped (average Q L) T (-2*d*b*x) r J ∧
      Slice y x f (A*x*r+u^2*x*((narrow y (exp (-x)) l).card+(J.card:ℝ))-2*x*(d*exp (-s*x))) := by
  obtain ⟨J,j,jn,count,stop,resume,first,second⟩ := h.both hd w tiny tp metric sn gap hx cheap
  let E := narrow y (exp (-x)) l
  let m := (E.card:ℝ)
  let p := ((narrow y (exp (-x)) f).card:ℝ)
  let t := (d:ℝ)*exp (-s*x)
  have pn : 0 ≤ p := Nat.cast_nonneg _
  have mn : 0 ≤ m := Nat.cast_nonneg _
  have tn : 0 ≤ t := by unfold t; positivity
  rcases le_total (u*m) (p+j) with low|high
  · refine ⟨J,p+j+t,by positivity,stop,first.weaken ?_⟩
    rw [count]
    exact margin.first_payment pn jn tn low
  exact ⟨E,p+2*j+t,by positivity,resume,second.weaken (margin.second_payment pn jn mn tn high)⟩

end PachSelection.Refine

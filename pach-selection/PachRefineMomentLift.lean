module

public import PachRefineMomentOrthogonal
public import PachLift

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Finset WithLp
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ}
  {x f l τ b s A u : ℝ} {H T M : Fin d → Mat d} {P : Fin d → Map d}

lemma Slice.retain (h : Lists Q y L (exp (-x))) (tiny : 10*exp (-x)^2 < 1)
    {credit : ℝ} (slice : Slice y x f credit) (a : ℝ) :
    ∃ (I : Finset (Fin d)) (v : Fin d → Vec d), (∀ i, toLp 2 (v i) ∈ body y i) ∧
      (∀ i ∉ I, v i = 0) ∧ exp (2*(paidLog y (exp (-x)) f + credit) +
        2*(1-a)*(d-I.card : ℕ)*x - 2*d*exp (-a*x)) ≤ (rowGram v I).det := by
  obtain ⟨S,Y,lt,pick,pos,pay⟩ := slice
  have hy (i) (hi : i ∈ S) : Y i ∈ body y i := by
    obtain ⟨j,e⟩ := pick i hi
    rw [e]; exact body_atom y i j
  obtain ⟨X,hX,hdet⟩ := exists_lifted_matrix (body y) (body_compact y) (fun _ => convex_convexHull _ _)
    (h.body_zero tiny) S Y lt hy (span_dim Y S pos) pos pay
  exact minor X a (h.body_zero tiny) hX hdet

structure Retained (Q : ∀ i, κ i → Mat d) (y : ∀ i, κ i → Vec d) (L : ∀ i, κ i → ℝ)
    (T : Fin d → Mat d) (x f l a b A u s : ℝ) (J I : Finset (Fin d)) (r : ℝ) (v : Fin d → Vec d) : Prop where
  rn : 0 ≤ r
  stop : stopped (average Q L) T (-2*d*b*x) r J
  hull : ∀ i, toLp 2 (v i) ∈ body y i
  zero : ∀ i ∉ I, v i = 0
  gain : exp (2*(paidLog y (exp (-x)) f + (A*x*r+u^2*x*((narrow y (exp (-x)) l).card+(J.card:ℝ))-
      2*x*(d*exp (-s*x))))+2*(1-a)*(d-I.card:ℕ)*x-2*d*exp (-a*x)) ≤ (rowGram v I).det

lemma Lists.retain (h : Lists Q y L (exp (-x))) (hd : 0 < d) (w : Window y x f l)
    (tiny : 20*exp (-x) ≤ 1) (tp : exp (-x) ≤ τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (sn : 0 ≤ s) (gap : 1/8 ≤ b-s/2) (hx : 688 ≤ x) (cheap : 10*exp (-x)^2 ≤ exp (-s*x)/2)
    (margin : Margin x s f l b A u) (a : ℝ) :
    ∃ J I r v, Retained Q y L T x f l a b A u s J I r v := by
  obtain ⟨J,r,rn,stop,slice⟩ := h.orthogonal hd w tiny tp metric sn gap hx cheap margin
  obtain ⟨I,v,body,zero,gain⟩ := slice.retain h (by nlinarith only [tiny,exp_pos (-x)]) a
  exact ⟨J,I,r,v,rn,stop,body,zero,gain⟩

end PachSelection.Refine

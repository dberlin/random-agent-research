module

public import PachRefineMomentPolicy

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Matrix Finset
variable {d : ℕ} {x f l a b s u c beta τ r G : ℝ} {H B T M : Fin d → Mat d}
  {v : Fin d → Vec d} {E J I : Finset (Fin d)} {q z w : Vec d}

lemma Policy.combine (p : Policy d x f l a b s u c beta τ)
    (data : Assets H B v E I (exp (-a*x)) beta c G z w) (eq : q = rate (exp (-a*x)) E J I)
    (clip : ∀ i, Clip (ridge (H i) (exp (-x))) (T i) (M i) τ)
    (rn : 0 ≤ r) (stop : stopped B T (-2*d*b*x) r J)
    (base : ∀ {A : Mat d} (h : A.IsHermitian),
      -2*l*d*x-4*d ≤ ∑ j, log (min 1 (meanDiag h H Eᶜ w j+exp (-x)^2))) :
    let lam := exp (-a*x)
    let A := capital H B v q z
    0 < A.det ∧ net d E.card G lam beta c + (d-I.card:ℕ)*(5*log lam+log τ)+
      2*log lam*(r/c) ≤ balancePrice A z := by
  let lam := exp (-a*x)
  have tp := (exp_pos _).trans_le p.tp
  by_cases high : 2*l*d*x+6*d ≤ ∑ i, deficit τ (lam^2) (z i)
  · have cost : 0 ≤ 1.5*x+2*log lam+log τ := by rw [show lam = exp (-a*x) from rfl,log_exp]; exact p.bottom
    obtain ⟨pos,h⟩ := data.high eq p.xp.le tp p.tu cost high base
    refine ⟨pos,le_trans ?_ h⟩
    have neg := log_nonpos data.lp.le data.lu
    have lost := log_nonpos tp.le p.tu
    have fee := mul_nonpos_of_nonpos_of_nonneg neg (div_nonneg rn p.cp.le)
    have extra := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (d-I.card))
      (by linarith only [neg,lost] : 2*log (exp (-a*x))+log τ ≤ 0)
    linarith only [fee,extra]
  have ridge_le : exp (-x)^2 ≤ τ := by
    rw [sq]; exact (mul_le_of_le_one_right (exp_pos _).le p.du).trans p.tp
  refine data.low eq p.dim tp p.tu ridge_le clip stop ?_
  unfold lam at high
  linarith only [not_le.mp high,mul_le_mul_of_nonneg_left p.room (Nat.cast_nonneg (α := ℝ) d)]

variable {κ : Fin d → Type*} [∀ i, Fintype (κ i)] {Q : ∀ i, κ i → Mat d}
  {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {P : Fin d → Map d}

lemma Lists.assets (h : Lists Q y L (exp (-x))) (p : Policy d x f l a b s u c beta τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (hull : ∀ i, WithLp.toLp 2 (v i) ∈ body y i) (pos : exp G ≤ (rowGram v I).det)
    (cl : Clipping E (exp (-a*x)) beta z w) :
    Assets H (average Q L) v E I (exp (-a*x)) beta c G z w := by
  refine ⟨fun i => (metric i).psd,h.base_psd,h.iso,h.base_trace,?_,p.cp,p.cu,exp_pos _,p.lu,
    p.bp,p.bu.trans (by norm_num),fun i => h.body_unit _ _ (hull i),pos,cl⟩
  rw [p.identity,sub_sub_cancel]
  exact h.deficit

lemma Retained.balance (h : Lists Q y L (exp (-x))) (p : Policy d x f l a b s u c beta τ)
    (metric : ∀ i, BodyMetric (body y i) (exp (-x)) τ (H i) (T i) (M i) (P i))
    (paid : Retained Q y L T x f l a b (a/c) u s J I r v)
    (cl : Clipping (narrow y (exp (-x)) l) (exp (-a*x)) beta z w) :
    let E := narrow y (exp (-x)) l
    let lam := exp (-a*x)
    let q := rate lam E J I
    let A := capital H (average Q L) v q z
    0 < A.det ∧ 2*(paidLog y (exp (-x)) f+(u^2/2*E.card*x-7*d*lam))+3*(∑ i, q i) ≤ balancePrice A z := by
  intro E lam q A
  have data := h.assets p metric paid.hull paid.gain cl
  obtain ⟨pos,cap⟩ := p.combine data (show q = rate (exp (-a*x)) E J I from rfl)
    (fun i => (metric i).clip) paid.rn paid.stop
    (fun ha => h.nonnarrow_log p.dim p.xp.le p.small metric ha cl.wp cl.mass)
  refine ⟨pos,le_trans ?_ cap⟩
  refine le_trans ?_ (p.payment (m := E.card) (j := J.card) (t := d-I.card) (paidLog y (exp (-x)) f) r)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rate_sum (exp_pos _) E J I) (by norm_num))

end PachSelection.Refine

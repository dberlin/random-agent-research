module

public import TransportGenerator
public import TransportIncrement
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
namespace TransportPin
open Finset JumpCharge SignedPairing SpectralThinning TransportLaw
open scoped BigOperators

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Cube I → E} {d : ℕ}

private theorem prob_diff (x : State I) : Differentiable ℝ (fun t => prob t x) := by
  have h := TransportLaw.differentiable (fun y : State I => if x = y then 1 else 0)
  simpa [mean] using h

/-- Product rule for a moving observable and a moving product law. -/
private theorem chain_mean (g : ℝ → Test I) (a : ℝ)
    (hg : ∀ x, DifferentiableAt ℝ (fun t => g t x) a) :
    HasDerivAt (fun t => mean t (g t))
      (deriv (fun t => mean t (g a)) a + mean a (fun x => deriv (fun t => g t x) a)) a := by
  have h0 := HasDerivAt.fun_sum (u := (univ : Finset (State I))) fun x _ =>
    ((prob_diff x a).hasDerivAt.mul_const (g a x))
  have h1 := HasDerivAt.fun_sum (u := (univ : Finset (State I))) fun x _ =>
    ((prob_diff x a).hasDerivAt.mul (hg x).hasDerivAt)
  unfold mean
  rw [h0.deriv, ← sum_add_distrib]
  exact h1

theorem smooth_diff (hp : Poly univ d P) {v : ℝ} (hv : 0 ≤ v) (x : State I) :
    DifferentiableAt ℝ (fun t => smoothed P t x) v := by
  simp only [smoothed, test_score hp]
  let c := spectrum P x
  let r (j : ℕ) : ℝ := j * (1+v)^(j-1)
  have h (j : ℕ) : HasDerivAt (fun t => gen t j) (r j) v := by
    simpa [gen, r] using ((((hasDerivAt_id' v).const_add 1).pow j).sub_const 1)
  have ht : HasDerivAt (fun t => score univ (SpectralThinning.energy c) (gen t))
      (score univ (SpectralThinning.energy c) r) v := by
    exact (HasDerivAt.fun_sum (u := univ.powerset) fun S _ =>
      HasDerivAt.const_mul (SpectralThinning.energy c S) (h S.card)).div_const
        (SpectralThinning.mass univ (SpectralThinning.energy c))
  have hn : 1 + score univ (SpectralThinning.energy c) (gen v) ≠ 0 := by
    have := gen_nonneg univ c hv
    positivity
  exact (ht.div (ht.const_add 1) hn).differentiableAt

/-- Logarithmic derivative on a hyperbola of constant rate times parameter. -/
theorem along_product (hp : Poly univ d P) {t b : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ b) :
    DifferentiableAt ℝ (fun s => U P s (b/s)) t ∧
    mean t (correction P (smoothed P (b/t))) ≤ t * deriv (fun s => U P s (b/s)) t := by
  let g := fun s => smoothed P (b/s)
  have hv := div_nonneg hb ht.le
  have hg (x : State I) : HasDerivAt (fun s => g s x)
      (deriv (fun v => smoothed P v x) (b/t) * (-(b/t)/t)) t := by
    have hd : HasDerivAt (fun s => b/s) (-(b/t)/t) t := by
      convert (hasDerivAt_const t b).div (hasDerivAt_id' t) ht.ne' using 1
      ring
    exact (smooth_diff hp hv x).hasDerivAt.comp t hd
  have h := chain_mean g t (fun x => (hg x).differentiableAt)
  refine ⟨h.differentiableAt, ?_⟩
  change _ ≤ t * deriv (fun s => mean s (g s)) t
  rw [h.deriv, mul_add]
  have he : t * mean t (fun x => deriv (fun s => g s x) t) =
      -(mean t (fun x => b/t * deriv (fun v => smoothed P v x) (b/t))) := by
    unfold mean
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    simp only [(hg x).deriv]
    field_simp
  rw [he, ← sub_eq_add_neg, le_sub_iff_add_le, add_comm]
  exact smooth_rate hp ht.le ht' hv

/-- Integrate the moving-parameter comparison. Only the signed tilt error is
external to this lemma, evaluated at the actual smoothed polynomial statistic. -/
theorem smooth_increment (hp : Poly univ d P) {C h v : ℝ} (hc : 0 ≤ C) (hh : 0 < h)
    (hh' : h ≤ 1/2) (hv : 0 ≤ v)
    (err : ∀ a w, 0 < a → a ≤ 1/2 → 0 ≤ w →
      |mean a (correction P (smoothed P w))| ≤ C * Real.sqrt a) :
    U P ((1-1/4)*h) v ≤ U P h ((1-1/4)*v) + C * Real.sqrt h / 2 := by
  let a := (1-1/4)*h
  have ha : 0 < a := by unfold a; linarith
  have hi := TransportIncrement.integrate hc hh (fun t => U P t (a*v/t)) (by
    intro t ht
    have ht' := ha.trans_le ht.1
    have ht'' := ht.2.trans hh'
    have hb := mul_nonneg ha.le hv
    obtain ⟨hd,hl⟩ := along_product hp ht' (by linarith) hb
    exact ⟨hd, (abs_le.mp (err t _ ht' ht'' (div_nonneg hb ht'.le))).1.trans hl⟩)
  change U P a (a*v/a) ≤ _ at hi
  rw [mul_div_cancel_left₀ _ ha.ne', show a*v/h = (1-1/4)*v by unfold a; field_simp] at hi
  exact hi

theorem first_increment (hp : Poly univ d P) {C h : ℝ} (hc : 0 ≤ C) (hh : 0 < h) (hh' : h ≤ 1/2)
    (err : ∀ a, 0 < a → a ≤ 1/2 → |mean a (correction P (test P (first d)))| ≤ C * Real.sqrt a) :
    J P d ((1-1/4)*h) ≤ (1-1/4)*J P d h + C * Real.sqrt h / 2 := by
  apply TransportIncrement.first hc hh (J P d) (TransportLaw.differentiable _)
  intro t ht ht'
  rw [first_rate hp]
  linarith only [(abs_le.mp (err t ht (ht'.trans hh'))).1]

end TransportPin

#print axioms TransportPin.along_product
#print axioms TransportPin.smooth_increment
#print axioms TransportPin.first_increment

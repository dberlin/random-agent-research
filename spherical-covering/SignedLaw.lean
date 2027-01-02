module

public import SignedKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedScore
open MeasureTheory Finset

variable {E : Type*} [MeasurableSpace E] {n : ℕ} {ν Z σ : ℝ} {μ : Measure E}

private theorem tangent (hν : 0 ≤ ν) (x b : ℝ) :
    2*b*x^2 ≤ b^2*loss ν x + (2*x^2+ν*|x|^3) := by
  have hs : 0 ≤ x^2 * (b-(2+ν*|x|))^2 := by positivity
  rw [pow_succ |x| 2, sq_abs, loss]
  field_simp
  linarith only [hs]

/-- The supporting quadratic at the third-moment budget also works for
zero variance; no division by the variance is used. -/
theorem variance (hν : 0 ≤ ν) (hσ : 0 ≤ σ) (f : E → ℝ)
    (hi : Integrable (fun x => loss ν (f x)) μ)
    (hi₂ : Integrable (fun x => (f x)^2) μ) (hi₃ : Integrable (fun x => |f x|^3) μ)
    (h₂ : (∫ x, (f x)^2 ∂μ) = σ^2) (h₃ : (∫ x, |f x|^3 ∂μ) ≤ 2.67*σ^3) :
    σ^2 ≤ (∫ x, loss ν (f x) ∂μ)*(2+2.67*ν*σ) := by
  let b := 2+2.67*ν*σ
  have hb : 0 < b := by unfold b; positivity
  have ht := integral_mono (hi₂.const_mul (2*b))
    ((hi.const_mul (b^2)).add ((hi₂.const_mul 2).add (hi₃.const_mul ν)))
    (fun x => tangent hν (f x) b)
  have hsum := integral_add (hi.const_mul (b^2)) ((hi₂.const_mul 2).add (hi₃.const_mul ν))
  have hsum' := integral_add (hi₂.const_mul 2) (hi₃.const_mul ν)
  replace ht := ht.trans_eq (hsum.trans (congrArg (fun z => _ + z) hsum'))
  simp only [integral_const_mul, h₂] at ht
  apply le_of_mul_le_mul_left _ hb
  unfold b at *
  linarith only [ht,mul_le_mul_of_nonneg_left h₃ hν]

def diff (Y : Fin n → E → ℝ) (i : Fin n × Fin n) (x : E) := Y i.1 x - Y i.2 x

structure PairLaw (μ : Measure E) (Y : Fin n → E → ℝ) (ν : ℝ)
    (ψ σ : Fin n × Fin n → ℝ) : Prop where
  pairs : ∀ i, Integrable (fun x => loss ν (diff Y i x)) μ
  pair : ∀ i, ψ i = ∫ x, loss ν (diff Y i x) ∂μ
  squares : ∀ i, Integrable (fun x => (diff Y i x)^2) μ
  cubes : ∀ i, Integrable (fun x => |diff Y i x|^3) μ
  nonneg : ∀ i, 0 ≤ σ i
  second : ∀ i, (∫ x, (diff Y i x)^2 ∂μ) = (σ i)^2
  third : ∀ i, (∫ x, |diff Y i x|^3 ∂μ) ≤ 2.67*(σ i)^3

/-- The same centered rows govern both the single-row estimate and all
ordered pairs, including the diagonal. -/
structure RowLaw (μ : Measure E) (Y : Fin n → E → ℝ) (ν Z : ℝ)
    (ψ σ : Fin n × Fin n → ℝ) : Prop extends PairLaw μ Y ν ψ σ where
  rows : ∀ i, Integrable (fun x => loss ν (Y i x)) μ
  row : ∑ i, (∫ x, loss ν (Y i x) ∂μ) ≤ n*Z

variable {Y : Fin n → E → ℝ} {ψ s : Fin n × Fin n → ℝ}

theorem RowLaw.bounds (h : RowLaw μ Y ν Z ψ s) (hν : 0 ≤ ν) (hn : 0 < n) :
    (∑ i, ((n:ℝ)^2)⁻¹ * ψ i) ≤ 2*Z ∧ (∀ i, 0 ≤ ψ i) ∧
      ∀ i, s i ^ 2 ≤ ψ i * (2 + 2.67*ν*s i) := by
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · have hi := integrable_finsetSum (Finset.univ : Finset (Fin n × Fin n))
      (fun i _ => h.pairs i)
    have hj := integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => h.rows i)
    have ht := integral_mono hi (hj.const_mul (2*n)) (fun x => by
      simpa only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_fin, diff] using
        pair_loss hν Finset.univ (fun i => Y i x))
    rw [integral_finsetSum _ (fun i _ => h.pairs i), integral_const_mul,
      integral_finsetSum _ (fun i _ => h.rows i)] at ht
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)]
    simp_rw [h.pair]
    exact ht.trans ((mul_le_mul_of_nonneg_left h.row (by positivity)).trans_eq (by ring))
  · rw [h.pair]
    exact integral_nonneg (fun _ => loss_nonneg hν _)
  · rw [h.pair]
    exact variance hν (h.nonneg i) _ (h.pairs i) (h.squares i) (h.cubes i) (h.second i) (h.third i)

end SphericalCovering.SignedScore

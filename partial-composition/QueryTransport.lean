module

public import QueryBounds

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I Y X : Type} [Fintype I] [Fintype Y] [Fintype X]

/-- Transfer of real amplitudes by a signed kernel. The row input may have
    many names (for example, the same word in different event rows). -/
def mix (K : Y → X → ℝ) (f : X → ℝ) (y : Y) := ∑ x, K y x * f x

def sq (μ : X → ℝ) (f : X → ℝ) := ∑ x, μ x * (f x)^2

def comm (K : Y → Cube I → ℝ) (word : Y → Cube I) (i : I) (f : Cube I → ℝ) (y : Y) :=
  bit i (word y) * mix K f y - mix K (fun x => bit i x * f x) y

/-- All bounds are on scalar functions. No hypothesis about algorithms,
    their final states or their output probabilities is part of this data. -/
structure Transfer (I Y : Type) [Fintype I] [Fintype Y] (μ : Cube I → ℝ) (δ : ℝ) where
  word : Y → Cube I
  row : Y → ℝ
  nonneg : ∀ y, 0 ≤ row y
  kernel : Y → Cube I → ℝ
  constant : ∀ y, (∑ x, kernel y x) = 1
  contract : ∀ f, sq row (mix kernel f) ≤ sq μ f
  shift : ∀ i f, sq row (comm kernel word i f) ≤ δ * sq μ f

def send (K : Y → X → ℝ) (f : X → ℂ) (y : Y) := ∑ x, (K y x:ℂ) * f x

def norm (μ : X → ℝ) (f : X → ℂ) := ∑ x, μ x * Complex.normSq (f x)

omit [Fintype Y] in
lemma send_re (K : Y → X → ℝ) (f : X → ℂ) (y : Y) :
    (send K f y).re = mix K (fun x => (f x).re) y := by
  simp [send,mix,Complex.re_sum]

omit [Fintype Y] in
lemma send_im (K : Y → X → ℝ) (f : X → ℂ) (y : Y) :
    (send K f y).im = mix K (fun x => (f x).im) y := by
  simp [send,mix,Complex.im_sum]

lemma split_norm (μ : X → ℝ) (f : X → ℂ) :
    norm μ f = sq μ (fun x => (f x).re) + sq μ (fun x => (f x).im) := by
  simp only [norm,sq,Complex.normSq_apply,pow_two,mul_add,sum_add_distrib]

variable {μ : Cube I → ℝ} {δ : ℝ} (T : Transfer I Y μ δ)

lemma Transfer.complex_contract (f : Cube I → ℂ) : norm T.row (send T.kernel f) ≤ norm μ f := by
  simp only [split_norm,send_re,send_im]
  exact add_le_add (T.contract _) (T.contract _)

/-- Weighted square inequality. The parameter will be the accumulated
    query horizon, so the error is quadratic rather than exponential. -/
lemma complex_add (z w : ℂ) (r : ℝ) : r * Complex.normSq (z+w) ≤
    (r+1)*Complex.normSq z + (r+1)*r*Complex.normSq w := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith only [sq_nonneg (z.re-r*w.re),sq_nonneg (z.im-r*w.im)]

end PartialComposition.Quantum.Comparison

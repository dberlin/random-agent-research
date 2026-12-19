module
public import Buffer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace CriticalMemory
noncomputable section
open Real

def freq (k : ℕ) : ℝ := π * k

def wave (k : ℕ) (h c : ℝ) := cos (freq k * (c / h))

def mode (p : Source) (k : ℕ) (h : ℝ) (n : ℕ) :=
  expect p n (fun xs => wave k h (Buffer.level p h 0 xs))

def decay (p : Source) (k : ℕ) := variance p * freq k ^ 2 / 2

def heat (p : Source) (c : ℝ) (k : ℕ) := exp (-(decay p k) / c^2)

def spectral (p : Source) (c : ℝ) :=
  ∑' k : ℕ, (4 / (π^2 * (k:ℝ)^2)) * (1 - heat p c k)

def curve (p : Source) (c : ℝ) := variance p / (2*c) + c/2 * spectral p c

/-- One-step error relative to the unbounded transition, plus the cost
of clipping. The constants may depend on a fixed mode but not on the width. -/
def StepEstimate (p : Source) (k : ℕ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 1 ≤ h → ∀ c ∈ Set.Icc (0:ℝ) h,
    |mean p (fun x => wave k h (clip h (c - z p x))) -
        (1 - decay p k / h^2) * wave k h c| ≤
      A / h^3 + A / h^2 * mean p (fun x =>
        max 0 (z p x - c)^2 + max 0 (c - z p x - h)^2)

end
end CriticalMemory

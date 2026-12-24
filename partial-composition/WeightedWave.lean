module
public import ProductEvolution
@[expose] public section
namespace PartialComposition.Spectral
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r : ι → ℕ}

/-- The truncation level may be chosen separately on every block. -/
abbrev Waves (g : (i : ι) → Promise (Cube (J i))) (r : ι → ℕ) :=
  (i : ι) → Pair (ordinary (J i)).coord (g i) (r i)

namespace Pair
variable {Ω I : Type} [Fintype Ω] {x : I → Ω → ℝ} {h : Promise Ω} {k : ℕ}
variable (B : Pair x h k)

def side (s : Bool) : V Ω := if s then B.plus else B.minus

def crossWave (s t : Bool) (z : ℂ) (y : Ω) :=
  B.wave (B.side s) z y * B.wave (B.side t) z⁻¹ y
end Pair

variable (P : Waves g r) (p : Blocks J → ℝ)

def entry (s t : Cube ι) (z : ℂ) :=
  ∑ x : Blocks J, (p x : ℂ) * ∏ i, (P i).crossWave (s i) (t i) z (x i)

def matrixCoeff (u v : Cube ι → ℝ) (z : ℂ) :=
  ∑ s, ∑ t, (u s : ℂ) * (v t : ℂ) * entry P p s t z

def average (s : Cube ι) := ∑ x : Blocks J, p x * ∏ i, (P i).selected (s i) (x i)

end
end PartialComposition.Spectral

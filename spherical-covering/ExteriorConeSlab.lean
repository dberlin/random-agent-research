module

public import ExteriorLaurentGrid
import all ExteriorLaurentGrid

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent

/-- A signed Laurent rectangle centered at `(11,15)`. The τ exponent
varies fastest; two unused lanes separate consecutive T rows. -/
structure Block where
  word : ℤ

def Block.plane (p : Block) : Laurent 25 127 :=
  source 11 15 (2^64) (8*2^49) p.word

def Block.valid (p : Block) : Bool := Plane.source 127 25 23 31 (2^64) p.word

lemma Block.budget_le (p : Block) : p.plane.data.budget ≤ 2^76 := by
  change 31*23*2^64 ≤ (2:ℕ)^76
  norm_num

variable {u v : ℂ} {τ T : ℝ}

/-- No symmetry restriction is imposed: take the real part after the
radius contraction, since all multipliers there are real. -/
theorem Block.realizes {p : Block} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hp : p.valid = true) :
    ∃ z : ℂ, Eval u v p.plane z :=
  eval_source (i := 11) (j := 15) (t := 2^64) (d := 8*2^49) (v := p.word)
    (by positivity) hu hv hp

def omt : Laurent 25 127 := affine 1 0 (-1) 162 164

def tilt : Laurent 25 127 := affine 0 1 1 2 4

lemma eval_omt (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) :
    Eval u v omt ((1-τ:ℝ):ℂ) := by
  have h := eval_affine (stride := 25) (w := 127) (x := u) (y := v)
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    1 0 (-1) 162 (d := 164) (by decide)
  rw [pow_one, pow_zero, mul_one, he] at h
  unfold omt
  convert h using 1
  norm_num
  ring

lemma eval_tilt (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huT : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ)) :
    Eval u v tilt (T:ℂ) := by
  have h := eval_affine (stride := 25) (w := 127) (x := u) (y := v)
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
    0 1 1 2 (d := 4) (by decide)
  rw [pow_zero, pow_one, one_mul, huT] at h
  unfold tilt
  convert h using 1
  norm_num
  ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab

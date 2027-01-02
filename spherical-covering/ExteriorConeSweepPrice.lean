module

public import ExteriorConeBandSweep
public import ExteriorConeSweepTransfer

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab.SweepPrice
open Backward

def lower (s : Strip) : ℚ :=
  (match s with | .first => 1 | .second => 141/100 | .third => 2) * (40/41)

def first (s : Strip) (c b : Table) := Pass.first.cost s c b / lower s

def A (s : Strip) (U bU eU C bC : Table) :=
  (Pass.second.cost s U bU + Pass.correction.cost s bU eU + Pass.first.cost s C bC) / lower s

lemma lower_eq (s : Strip) : (lower s:ℝ) = Middle.low s * (40/41) := by
  cases s <;> norm_num [lower, Middle.low]

lemma first_eq (s : Strip) (c b : Table) :
    (first s c b:ℝ) = Sweep.firstCost 31 (Middle.low s * (40/41))
      (fun k => (Pass.first.error s c b k:ℝ)) := by
  rw [first, Rat.cast_div, lower_eq, Pass.cost_eq, Sweep.firstCost]
  simp only [Pass.weight, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    show ((2.75:ℚ):ℝ) = 2.75 by norm_num]

lemma A_eq (s : Strip) (U bU eU C bC : Table) :
    (A s U bU eU C bC:ℝ) = Sweep.secondCost 31 (Middle.low s * (40/41))
      (fun k => (Pass.second.error s U bU k:ℝ)) (fun k => (Pass.correction.error s bU eU k:ℝ)) +
      Sweep.firstCost 31 (Middle.low s * (40/41)) (fun k => (Pass.first.error s C bC k:ℝ)) := by
  rw [A, add_div, Rat.cast_add, ← first_eq, first, Rat.cast_div, Rat.cast_add, lower_eq,
    Pass.cost_eq, Pass.cost_eq, Sweep.secondCost]
  simp only [Pass.weight, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_one, Rat.cast_ofNat, show ((2.75:ℚ):ℝ) = 2.75 by norm_num]

variable {s : Strip} {R τ T x : ℝ} {u v : ℂ}
    (H : Sweep.Point R τ T x (Middle.low s * (40/41)))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hr : |xCoord s R| ≤ 1)

include H hu hv he ht hr
local notation "axis" => (R-1/R)*T/(1-τ)
local notation "Reads" => Decodes u v (xCoord s R)

theorem A_error {U bU eU C bC : Table} {f b e g c : ℕ → ℂ}
    (hU : Reads U f) (hbU : Reads bU b) (heU : Reads eU e) (hC : Reads C g) (hbC : Reads bC c)
    (lbU : bU.length = 31) (leU : eU.length = 31) (lbC : bC.length = 31) :
    |Sweep.A 31 (sweep e) (sweep c) x -
      (diffAt axis (diffAt axis (poly f)) x - diffAt axis (poly g) x)| ≤ (A s U bU eU C bC:ℝ) := by
  rw [A_eq]
  exact H.A_error (Pass.second.bound hu hv he ht hr hU hbU lbU)
    (Pass.correction_bound hu hv he ht hr hbU heU leU)
    (Pass.first.bound hu hv he ht hr hC hbC lbC)

theorem J_error {Aux bAux : Table} {f b : ℕ → ℂ} (hAux : Reads Aux f) (hbAux : Reads bAux b)
    (lbAux : bAux.length = 31) (column : ℕ → ℂ) (θ : ℝ) :
    |Sweep.J 31 (sweep b) (fun k => (column k).re) θ x -
      (diffAt axis (poly f) x + θ*poly column x)| ≤ (first s Aux bAux:ℝ) := by
  rw [first_eq]
  exact H.J_error (Pass.first.bound hu hv he ht hr hAux hbAux lbAux) (fun k => (column k).re) θ

theorem D_error {M bM : Table} {f b : ℕ → ℂ} (hM : Reads M f) (hbM : Reads bM b)
    (lbM : bM.length = 31) :
    |Sweep.D 31 (sweep b) x - diffAt axis (poly f) x| ≤ (first s M bM:ℝ) := by
  rw [first_eq]
  exact H.D_error (Pass.first.bound hu hv he ht hr hM hbM lbM)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab.SweepPrice

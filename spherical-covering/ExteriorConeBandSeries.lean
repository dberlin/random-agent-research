module

public import ExteriorConeBandInput
public import ExteriorConeSeriesError
import all ExteriorConeBandInput

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Finset

structure Decodes (u v : ℂ) (X : ℝ) (b : Table) (z : ℕ → ℂ) : Prop where
  eval : ∀ i, Realizes u v X 9 (b.band i) (z i)
  endrow : ∀ i ≥ b.length, z i = 0

variable {u v : ℂ} {X x : ℝ} {z w : ℕ → ℂ}

theorem Table.decode {b : Table} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (X : ℝ) (hb : b.valid = true) :
    ∃ z, Decodes u v X b z := by
  have hall := (Bool.and_eq_true_iff.mp hb).2
  obtain ⟨z,he,hs⟩ := supported (l := b) (n := b.length) (valid := Row.valid)
    (by simp [hall]) (fun t y => Realizes u v X 9 (t.getD []).band y)
    (Realizes.zero u v X 9) (fun _ => Row.realizes hu hv X)
  exact ⟨z,he,hs⟩

def poly (z : ℕ → ℂ) := Backward.series 31 (fun k => (z k).re)

theorem poly_error {n : ℕ} {b a : ℕ → Band}
    (hz : ∀ i, Realizes u v X n (b i) (z i)) (hw : ∀ i, Realizes u v X n (a i) (w i))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hX : |X| ≤ 1) (hx : x ∈ Set.Icc (-2.25:ℝ) 3.25) :
    |poly z x - poly w x| ≤ ∑ k ∈ range 32, (charge n (b k - a k):ℝ) := by
  refine (Backward.series_value_error 31 (fun k => (z k).re) (fun k => (w k).re) hx).trans ?_
  refine sum_le_sum fun k _ => ?_
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (((hz k).sub (hw k)).bound hu hv hX)

theorem Decodes.poly_error {b a : Table} (hz : Decodes u v X b z) (hw : Decodes u v X a w)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hX : |X| ≤ 1) (hx : x ∈ Set.Icc (-2.25:ℝ) 3.25) :
    |poly z x - poly w x| ≤ ∑ k ∈ range 32, (charge 9 (b.band k - a.band k):ℝ) :=
  Slab.poly_error hz.eval hw.eval hu hv hX hx

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab

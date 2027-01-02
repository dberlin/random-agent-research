module

public import ExteriorPlaneOps

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Ops.Models
open Polynomial Finset PackedSigns

variable {stride w : ℕ} {d : Data stride w} {p : Plane}

theorem mass_charge (h : Models d p) : Plane.mass p ≤ (d.charge : ℤ) := by
  unfold Data.charge
  dsimp only
  split
  · rename_i hc
    split
    · rename_i he
      rw [h.word] at he ⊢
      refine Plane.check_mass ⟨h.box.hy, fun j hj => (h.box.hx j hj).trans_le hc.1⟩ ?_ he
      intro j _ i _
      apply lt_of_le_of_lt (add_le_add le_rfl ((Plane.coeff_le_mass p j i).trans h.mass))
      exact_mod_cast hc.2
    · exact h.mass
  · exact h.mass

private lemma eval_range {R : Type*} [CommRing R] (φ : R →+* ℂ) (z : ℂ)
    {q : Polynomial R} {n : ℕ} (hq : q.natDegree < n) :
    eval₂RingHom φ z q = ∑ i ∈ range n, φ (q.coeff i) * z ^ i := by
  change q.eval₂ φ z = _
  rw [eval₂_eq_sum]
  exact q.sum_over_range' (fun _ => by simp) n hq

theorem eval_sum (h : Models d p) (x y : ℂ) :
    Plane.atXY x y p = ∑ j ∈ range d.rows, ∑ i ∈ range d.cols,
      (((p.coeff j).coeff i : ℤ) : ℂ) * x ^ i * y ^ j := by
  rw [Plane.atXY, eval_range _ _ h.box.hy]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_range _ _ (h.box.hx j (mem_range.mp hj))]
  exact sum_mul _ _ _

theorem abs_sum (h : Models d p) :
    (∑ j ∈ range d.rows, ∑ i ∈ range d.cols, |(((p.coeff j).coeff i : ℤ) : ℝ)|) ≤
      (d.charge : ℝ) := by
  have hm := h.mass_charge
  have he : Plane.mass p = ∑ j ∈ range d.rows, ∑ i ∈ range d.cols,
      |(p.coeff j).coeff i| := by
    rw [Plane.mass_eq_sum h.box, Plane.blocks]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
    rw [Plane.lane_eq p (mem_range.mp hi)]
  rw [he] at hm
  exact_mod_cast hm

end SphericalCovering.AngularLoss.Exterior.C16.Ops.Models

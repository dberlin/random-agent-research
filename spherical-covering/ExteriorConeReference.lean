module

public import ExteriorConeReferenceGrid
public import ExteriorConePackedProduct
import all ExteriorConePackedProduct

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Reference
open Finset Polynomial Ops Contraction

variable {a : Grid} {d i j k : ℕ} {u v : ℂ} {X Y T : ℝ}
  {b : ℕ → ℕ → Data 53 223} {t : Slab.Table} {z : ℕ → ℂ}

private lemma row_eq (hu : u ≠ 0) (hb : Plane.Box (asPlane a j i) 53 36) (k : ℕ) :
    row (asPlane a j i) u 26 k = if k < 32 then value u (line a j i k) else 0 := by
  rw [row_eval hb le_rfl]
  have hc : (asPlane a j i).coeff k =
      if k < 32 then polyLine (line a j i k) * Polynomial.X^15 else 0 := by
    simp only [asPlane, C_mul_X_pow_eq_monomial]
    simp [Finsupp.single_apply]
  rw [hc]
  split
  · rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, value]
    field_simp
    rfl
  · simp

lemma spatial_eq (hu : u ≠ 0) (hb : Plane.Box (asPlane a j i) 53 36) (x : ℝ) :
    spatial (asPlane a j i) u 26 x =
      ∑ k ∈ range 32, (value u (line a j i k)).re * cheb ((x-0.5)/2.75) k := by
  simp only [spatial, chebSum]
  rw [← sum_subset (s₁ := range 32) (s₂ := range 36) (range_mono (by decide : 32 ≤ 36))]
  · refine sum_congr rfl fun k hk => ?_
    rw [row_eq hu hb, ite_eq_left (mem_range.mp hk)]
  · intro k _ hk
    rw [row_eq hu hb, ite_eq_right (mt mem_range.mpr hk)]
    simp

private lemma old_eq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : v+v⁻¹ = 2*(Y:ℂ))
    (hz : Slab.Decodes u v X t z) (ho : ∀ i < 10, checkOld a d t k i = true) :
    (z k).re = ∑ i ∈ range 14, cheb X i * (modes a d i k u Y).re := by
  obtain ⟨c,hc,_,he⟩ := hz.eval k
  have h (i : ℕ) (hi : i < 10) := eval_eq hu hv ht (ho i hi) (hc i)
  have hmore : (∑ i ∈ range 10, cheb X i * (modes a d i k u Y).re) =
      ∑ i ∈ range 14, cheb X i * (modes a d i k u Y).re := by
    apply sum_subset (range_mono (by decide : 10 ≤ 14))
    intro i _ hi
    simp [modes, value, line, mt mem_range.mpr hi, polyLine]
  rw [← hmore, ← he, Outer.eval, Complex.add_re, show (2:ℂ) = ((2:ℝ):ℂ) by simp,
    Complex.re_ofReal_mul, Complex.re_sum]
  conv_rhs => rw [sum_range_succ']
  rw [h 0 (by decide)]
  simp only [radial, ite_true, Int.cast_ofNat, cheb, one_mul]
  have hpair : 2 * (∑ i ∈ range 9, (c (i+1) * (cheb X (i+1):ℂ)).re) =
      ∑ i ∈ range 9, cheb X (i+1) * (modes a d (i+1) k u Y).re := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h _ (Nat.succ_lt_succ (mem_range.mp hi))]
    simp [radial]
    ring
  linarith

/-- A check against the signed slab and the packed reference requires no
assumption about which witnesses `Slab.Decodes` chose for the table. -/
theorem sound (ho : ∀ k < 32, ∀ i < 10, checkOld a d t k i = true)
    (hn : ∀ j ≤ d, ∀ i < 14, checkNew a b j i = true)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ht : v+v⁻¹ = 2*((2*T-1:ℝ):ℂ))
    (hz : Slab.Decodes u v X t z) :
    ∃ p : ℕ → ℕ → Plane,
      (∀ j ≤ d, ∀ i < 14, Models (b j i) (p j i) ∧ Plane.Box (p j i) 53 36) ∧
      ∀ x, Slab.poly z x = ∑ j ∈ range (d+1), ∑ i ∈ range 14,
        cheb X i * cheb (2*T-1) j * (spatial (p j i) u 26 x / 2^50) := by
  refine ⟨asPlane a, fun j hj i hi => models (hn j hj i hi), fun x => ?_⟩
  have hsum : Slab.poly z x = ∑ k ∈ range 32, (z k).re * cheb ((x-0.5)/2.75) k := by
    conv_rhs => rw [sum_range_succ', add_comm]
    rw [Slab.poly, Backward.series]
    simp only [Hermite.mode_eq, cheb, mul_one]
  have hv' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rw [hsum, sum_comm (s := range (d+1))]
  calc
    _ = ∑ k ∈ range 32, ∑ i ∈ range 14, ∑ j ∈ range (d+1),
        cheb X i * cheb (2*T-1) j *
          ((value u (line a j i k)).re * cheb ((x-0.5)/2.75) k / 2^50) := by
      refine sum_congr rfl fun k hk => ?_
      rw [old_eq hu hv ht hz (ho k (mem_range.mp hk)), sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [modes, Complex.re_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [show (2:ℂ)^50 = ((2^50:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_re,
        Complex.re_ofReal_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [spatial_eq hv' (models (hn j (Nat.le_of_lt_succ (mem_range.mp hj)) i (mem_range.mp hi))).2,
        sum_div, mul_sum]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Reference

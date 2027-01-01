module
public import Recovery
public import SmallAccuracy

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical
open Complex

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)}
  {r n D k j : ℕ} {ε : ℝ}

private theorem annulus {w : ℂ} (l : 0 < n) (near : w ∈ Metric.ball (1:ℂ) (1/(4*n))) :
    (radius n)⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ radius n := by
  rw [Metric.mem_ball,dist_eq_norm] at near
  have v := abs_le.mp ((abs_norm_sub_norm_le w 1).trans near.le)
  rw [norm_one] at v
  have lower : (radius n)⁻¹ ≤ 1-1/(4*n) := by
    rw [inv_le_iff_one_le_mul₀ (by unfold radius; positivity)]
    unfold radius
    have hn : (1:ℝ) ≤ n := by exact_mod_cast l
    field_simp
    nlinarith
  have upper : 1/(4*(n:ℝ)) ≤ 1/(2*n) := by field_simp; linarith
  exact ⟨by linarith,by unfold radius; linarith⟩

private theorem rate_control {a : ℝ} (scale : 16384 * 2^k * n ≤ r) (l : 0 < n)
    (rate : 5*(r:ℝ)/128 ≤ a) {t : ℂ} (q : ‖t‖ ≤ 128 * (2:ℝ)^k) :
    ‖t‖ / (2*a) ≤ (1/(4*n))/2 := by
  have base : 0 < 16384 * 2^k * n := by positivity
  have pos : 0 < (r:ℝ) := by exact_mod_cast base.trans_le scale
  have hi : 16384 * (2:ℝ)^k * n ≤ r := by exact_mod_cast scale
  have ha : 0 < a := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α:=ℝ) n)]

/-- Pay a factor 2^k in the inner scale to make the disk radius 128·2^k.
The annulus bound still charges only the degree of the composed approximant. -/
theorem lift_scaled (P : System g r) (p : Blocks J → ℝ) (d : Deg (blocks J).coord D p)
    (b : ∀ x, |p x| ≤ 1) (l : 0 < n) (scale : 16384 * 2^k * n ≤ r)
    (z : Cube ι) (t : ℂ) (q : ‖t‖ ≤ 128 * (2:ℝ)^k) :
    ‖Form.line (Spectral.lift P p) bit z 0 t‖ ≤ radius n ^ D := by
  have pos : 0 < r := lt_of_lt_of_le (by positivity) scale
  let L : ℝ := 1/(4*n)
  have hl : 0 < L := by unfold L; positivity
  let c := fun i => t*sgn (z i)*I/(2*(P i).rate)
  have small (i : ι) : ‖c i‖ ≤ L/2 := by
    have hi := (P i).bound
    have pr : 0 < (r:ℝ) := Nat.cast_pos.mpr pos
    have ha : 0 < (P i).rate := by linarith only [pr,hi]
    unfold c
    rw [norm_div,norm_mul,norm_I,mul_one,norm_mul,norm_real,Real.norm_eq_abs,abs_sgn,mul_one,
      norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact rate_control scale l hi q
  have est := substitute (fun x => (p x:ℂ)) (fun i w x => (P i).law w (x i))
    (fun i x => (P i).changeAt (x i)) c small hl (fun i x => (P i).derivative (x i)) (by
      intro i x w v
      have nz : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by unfold radius; positivity) (annulus l v).1)
      exact ((P i).regular (x i) w nz).differentiableWithinAt)
    (fun u h => annulus_bound P p d b (R:=radius n) (by unfold radius; simp) u (fun i => annulus l (h i)))
  simp only [c,Pair.affine _ _ _ _ pos] at est
  simpa only [Form.line,Spectral.lift,Pi.zero_apply,zero_add,bit,mix,mul_comm t] using est

end PartialComposition.SmallError

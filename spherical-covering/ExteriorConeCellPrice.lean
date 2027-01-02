module

public import ExteriorConeControl
import all ExteriorConeCorners

public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Real Set SignedTangent ConeTransfer

variable {n : ℕ} {s : Strip} {K T d Bm Bp Cm Cp Cd : ℝ} {k : ℕ} {φ : Fields}

theorem mass (hn : 41 ≤ (n:ℝ)) : angularM n 0 ≤ 3/2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have h₃ : 3 < (n:ℝ) := by linarith
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hw : 0 < angularTailWeight n 0 := by
    have hr : 0 < rad n 0 := by simpa [rad] using hp
    exact mul_pos (div_pos hr hp) (f_pos hp h₀)
  have hj : J n n 0 = angularTailWeight n 0 * √(n:ℝ) := by
    rw [J,tilt h₃ (by simp [rad] : 0 ≤ rad n 0),angularTailWeight]
    simp only [rad,zero_pow (by decide : 2 ≠ 0),sub_zero]
    ring
  let a := (1-1/(n:ℝ))*angularM n 0
  have hr : a ≤ angularN n 0 := by
    have ht := negative_tilt h₃ h₀ le_rfl
    rw [← angular_tail_mass h₃ h₀] at ht
    rw [Axis.retained_eq h₃ h₀,SignedTangent.R,hj,le_div_iff₀ (mul_pos hw (sqrt_pos.mpr hp))]
    apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr hp)).mp
    unfold a
    rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left ht (sqrt_nonneg (n:ℝ)),
      congrArg (fun z => z*q n n 0) (sq_sqrt hp.le)]
  have hm := mass_pos_ray h₃ h₀
  have hd : 40/41*angularM n 0 ≤ a := mul_le_mul_of_nonneg_right
    (by linarith [one_div_le_one_div_of_le (by norm_num) hn]) hm.le
  have he := C14.initial_product (n := n) (by linarith)
  rw [Diagonal.base,Diagonal.retained] at he
  have hb : a*a ≤ π/2 := (mul_le_mul_of_nonneg_left hr
    (le_trans (by positivity) hd)).trans_eq he
  nlinarith [Real.pi_lt_four]

theorem Cell.corners (c : Cell s k K) (u : ℝ)
    (hc : ∀ l ∈ ({0,(span s k:ℝ)} : Set ℝ), ∀ m ∈ ({0,(span s k:ℝ)} : Set ℝ),
      corner s n K T d Bm Bp Cm Cp Cd φ l m u) :
    ∀ l ∈ ({0,limit s K} : Set ℝ), ∀ m ∈ ({0,limit s K} : Set ℝ),
      corner s n K T d Bm Bp Cm Cp Cd φ l m u := by
  have h : ({0,limit s K} : Set ℝ) ⊆ Icc 0 (span s k:ℝ) := by
    rintro z (rfl|hz)
    · exact ⟨le_rfl,c.span_bound.1.trans c.span_bound.2⟩
    · rw [mem_singleton_iff] at hz
      exact hz.symm ▸ c.span_bound
  exact fun _ hl _ hm => corner_box (h hl) (h hm) hc

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left

module

public import AngularRootExitBounds
public import AngularRootCell
public import ExteriorConeLeftFinish

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior Exterior.Diagonal Exterior.C16.Cone ConeTransfer

/-- The probability tilt only increases the magnitude of the negative exit.
The comparison with the weight uses no bound on the location of the root. -/
theorem negative_scale {T x : ℝ} (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46)
    (hx₀ : x ≤ -3.5) :
    let s := exitScale 46 6.5 x
    8.75 ≤ s ∧ T/((-x)*√6.5) ∈ Icc (0:ℝ) (T/8.75) ∧
    7*s*angularM 46 x ≤ proposal.weight 46 6.5 0.75 x ∧
    |rayV 46 6.5 T x*angularN 46 x| ≤ 1.65*s*angularM 46 x ∧
    0 ≤ tangentValue 46 (proposal.c 46) x := by
  intro s
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  obtain ⟨h₁,h₂⟩ := negative_ratio (n := 46) (by norm_num) hx (by linarith)
  have hz := h₁.trans h₂
  have hR : 2.5 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  have he : 8.75 ≤ -x*√6.5 := by
    linarith only [mul_le_mul (show 3.5 ≤ -x by linarith) hR (by norm_num) (by linarith)]
  have hs : 8.75 ≤ s := he.trans (le_mul_of_one_le_right (by linarith) hz)
  have hs' : s * angularM 46 x = -x*√6.5*angularN 46 x := by
    unfold s exitScale
    rw [mul_assoc,div_mul_cancel₀ _ hm.ne']
  have hL : 0 < proposal.L := by norm_num [proposal,price,scale]
  refine ⟨hs,⟨div_nonneg ht.1 (by linarith),div_le_div_of_nonneg_left ht.1 (by norm_num) he⟩,?_,?_,?_⟩
  · have h : 7*s*angularM 46 x ≤ 1.1*√6.5*((6.5-1)/(1-1/((46:ℕ):ℝ))-6.5*x*angularN 46 x)-angularM 46 x := by
      push_cast
      linarith only [hs',mul_le_mul_of_nonneg_right hs hm.le,hR,hm]
    exact h.trans (proposal.linear_le_weight (R := .initial) (by norm_num [Band.Covers,Band.row]) hx
      hL (by norm_num) (by norm_num) le_rfl (by positivity) le_rfl
      ((mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hm.le).trans h))
  · have hn : 0 ≤ angularN 46 x := hm.le.trans (by simpa using (le_div_iff₀ hm).mp hz)
    have hv : rayV 46 6.5 T x = √6.5*x-(253/45)*T := by
      rw [rayV,mul_sub,← mul_assoc, mul_div_cancel₀ _ (by positivity : √6.5 ≠ 0)]
      norm_num [regularA]
    have hv₀ : √6.5*x-(253/45)*T ≤ 0 := by linarith only [he,ht.1]
    rw [hv,abs_mul,abs_of_nonpos hv₀,abs_of_nonneg hn,mul_assoc,hs',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,ht.2]) hn
  · apply nonneg_of_mul_nonneg_right _ hm
    rw [tangent_exact (by norm_num) hx,proposal.scale (by norm_num)]
    have hp : 0 < 1-x^2/((46:ℕ):ℝ) := sub_pos.mpr ((div_lt_one (by norm_num)).mpr
      (sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)))
    unfold angularG₀
    positivity

end SphericalCovering.AngularLoss.AngularRoot.Cell

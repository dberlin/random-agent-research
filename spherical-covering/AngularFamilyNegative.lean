module

public import AngularFamilyTail
public import AngularFamilyB
public import AngularFamilyH
public import AngularFamilyExit
public import AngularRootTiltMean
import all AngularBands
import all ExteriorConeLeftAux

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open Real Set AngularBands Exterior Exterior.Diagonal Exterior.C16.Cone ConeTransfer

variable {K T x β : ℝ}

/-- Use the same exit scale for the displacement, price and auxiliary
columns. In the weight minorant only the coefficient of `x*N` needs the
lower endpoint `6`; the outer square root is kept at the actual K. -/
theorem negative_scale (hk : K ∈ Icc (6:ℝ) 7) (hβ : 0.55 ≤ β)
    (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5) :
    let p := family.data 46 K
    let s := exitScale 46 K x
    8.57 ≤ s ∧ T/((-x)*√K) ∈ Icc (0:ℝ) (T/8.57) ∧
    6.48*s*angularM 46 x ≤ p.weight 46 K β x ∧
    |rayV 46 K T x*angularN 46 x| ≤ 1.72*s*angularM 46 x ∧
    0 ≤ tangentValue 46 (p.c 46) x := by
  intro p s
  have hm := mass_pos_ray (n := 46) (by norm_num) hx
  obtain ⟨h₁,h₂⟩ := negative_ratio (n := 46) (by norm_num) hx (by linarith)
  have hz := h₁.trans h₂
  have hp : 0 < K := by linarith only [hk.1]
  have hR : 2.449 ≤ √K := le_sqrt_of_sq_le (by linarith only [hk.1])
  have he : 8.57 ≤ -x*√K := by
    linarith only [mul_le_mul (show 3.5 ≤ -x by linarith) hR (by norm_num) (by linarith)]
  have hs : 8.57 ≤ s := he.trans (le_mul_of_one_le_right (by linarith) hz)
  have hs' : s * angularM 46 x = -x*√K*angularN 46 x := by
    unfold s exitScale
    rw [mul_assoc,div_mul_cancel₀ _ hm.ne']
  have hL : 0 < p.L := L_pos hk
  refine ⟨hs,⟨div_nonneg ht.1 (by linarith),div_le_div_of_nonneg_left ht.1 (by norm_num) he⟩,?_,?_,?_⟩
  · have h : 6.48*s*angularM 46 x ≤
        1.1*√K*((6-1)/(1-1/((46:ℕ):ℝ))-6*x*angularN 46 x)-angularM 46 x := by
      push_cast
      linarith only [hs',mul_le_mul_of_nonneg_right hs hm.le,hR,hm]
    exact h.trans (p.linear_le_weight (covers hk) hx hL hβ (by norm_num) hk.1 (by positivity) le_rfl
      ((mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hm.le).trans h))
  · have hn : 0 ≤ angularN 46 x := hm.le.trans (by simpa using (le_div_iff₀ hm).mp hz)
    have ha := amplitude_mem hk
    have hv₀ : √K*x-amplitude K*T ≤ 0 := by
      linarith only [he,mul_nonneg ha.1 ht.1]
    rw [rayV_eq hp,abs_mul,abs_of_nonpos hv₀,abs_of_nonneg hn,mul_assoc,hs',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,mul_le_of_le_one_right ha.1 ht.2,ha.2]) hn
  · apply nonneg_of_mul_nonneg_right _ hm
    rw [tangent_exact (by norm_num) hx,p.scale (by norm_num)]
    have h : 0 < 1-x^2/((46:ℕ):ℝ) := sub_pos.mpr ((div_lt_one (by norm_num)).mpr
      (sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)))
    unfold angularG₀
    positivity

/-- The tail estimate retains the same tilted C mean in both scalar
inequalities. In particular we never maximize their two costs separately. -/
theorem negative (hk : K ∈ Icc (6:ℝ) 7) (hβ : 0.55 ≤ β)
    (hb : (family.data 46 K).Budgets 46 K) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5)
    (hf : T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46))) :
    Nonempty ((family.data 46 K).RayBounds (covers hk) hb β T x) := by
  let p := family.data 46 K
  let φ := p.fields (covers hk) hb
  let q := zMean 46 x (fun y => value p.degree p.C (rayS 46 K T x y))
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  have hK : K ∈ Icc (0:ℝ) 46 := ⟨by linarith only [hk.1],by linarith only [hk.2]⟩
  have hS (y : ℝ) (hy : 0 < y) : rayS 46 K T x y ∈ Icc (0:ℝ) 1 :=
    AngularRoot.Cell.rayS_mem hK ht hx hf hy.le
  obtain ⟨hs,hm,hw,hv,hf₀⟩ := negative_scale hk hβ ht hx hx₀
  obtain ⟨h₁,h₂⟩ := negative_ratio hn hx (by linarith)
  have hz := h₁.trans h₂
  have hh := zMean_ray_lower hn hx hz ht.1 (by norm_num : (0:ℝ) ≤ 0.5)
    (value_continuous p.degree p.H) hS (fun _ hu => H_lower hk hu)
  have hc : q ∈ Icc (-0.18:ℝ) 1.082 :=
    zMean_mem hn hx (zero_lt_one.trans_le hz) (.rayS hn hx (value_continuous p.degree p.C))
      (fun y hy => C_bounds hk (hS y hy))
  have hH := signed_column hK ht hx (by linarith only [hx₀]) hf (a := p.H)
    (fun _ hu => H_bounds hk hu) (d := 19.91)
    (fun _ hu => ⟨le_trans (by norm_num) (H_slope hk hu).1,(H_slope hk hu).2⟩) (by norm_num)
  have hX := le_trans (by have := (Tail.mean_bound hx hx₀).1; positivity : (0:ℝ) ≤ _) hH.1
  have hY := Tail.paired_C hk ht hx hx₀ hf
  obtain ⟨hp,hj⟩ := exit_rays (T := T) p (covers hk) hb hx hx₀
  obtain ⟨ha,ha'⟩ := Tail.squares hc
  refine ⟨⟨exitScale 46 K x,q+0.29,6.48,1.72,max 0.267 (0.78*q+0.272),
    by linarith,by linarith [hc.1],by norm_num,?_,hw,hv,?_,ha,ha'⟩⟩
  · rw [hp]
    refine Tail.price ht hs hm (amplitude_mem hk) hh hc.1 ?_ ?_ hX hf₀
    · exact (φ.bg T ht).trans (by norm_num [eps])
    have hu := (φ.bf T ht).2
    unfold eps at hu ⊢
    linarith only [hu]
  · rw [hj]
    refine Tail.aux ht.2 hs hm (amplitude_mem hk) hc.1 hY ?_ ((φ.bj T ht).trans (by norm_num [eps]))
    exact b_average (n := 46) (φ := p.profile (covers hk) hb) hn hx hS
      (fun _ hu => ⟨(B_bounds hk hu).1.le,(B_bounds hk hu).2.le⟩)

/-- All three negative cone comparisons, including the join at `−3.5`.
The diagonal cannot occur since the radial axis is nonnegative. -/
theorem negative_cones (hk : K ∈ Icc (6:ℝ) 7) (hβ : 0.55 ≤ β)
    (hb : (family.data 46 K).Budgets 46 K) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5)
    (hf : T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46))) :
    let p := family.data 46 K
    0 ≤ p.D 46 K T x ∧
      K * angularN 46 x ^ 2 ≤ 500 * p.weight 46 K β x * p.D 46 K T x ∧
      p.E 46 K T x ^ 2 ≤ (18/100) * p.weight 46 K β x * p.D 46 K T x := by
  obtain ⟨b⟩ := negative hk hβ hb ht hx hx₀ hf
  exact b.sound ht hx (by linarith only [hx₀,(Family.axis_initial (covers hk) ht).1])

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

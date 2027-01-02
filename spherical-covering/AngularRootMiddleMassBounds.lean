module

public import ExteriorAxis
public import ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set SignedTangent Exterior.Axis Exterior.C16.Cone

local notation "I" => Icc (-3.5 : ℝ) 3.5
variable {m x r : ℝ} {F : ℝ → ℝ}

private lemma inside (hx : x ∈ I) : x ∈ band (↑(46:ℕ):ℝ) := by
  have h : 3.5 < √(↑(46:ℕ):ℝ) := lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨(neg_lt_neg h).trans_le hx.1,hx.2.trans_lt h⟩

/-- The two mass functions have the same normalized ODE, with `m` equal
respectively to 45 and 46. The closed middle interval is strictly inside
the open spherical band even at its endpoints. -/
theorem middle_ode (hm : m ∈ Icc (45:ℝ) 46)
    (hf : ∀ y ∈ band (↑(46:ℕ):ℝ), F y = SignedTangent.R 46 m y/(m/46))
    (hx : x ∈ I) (hb : |F x| ≤ 6000) :
    (DifferentiableAt ℝ F x ∧ |deriv F x| ≤ 1000000) ∧
    (DifferentiableAt ℝ (deriv F) x ∧ |deriv (deriv F) x| ≤ 1000000) := by
  have hm' : 2 < m := by linarith only [hm.1]
  have hp : 0 < m := by linarith only [hm']
  have he (y : ℝ) (hy : y ∈ band (↑(46:ℕ):ℝ)) :
      F y = SignedTangent.R (↑(46:ℕ):ℝ) m y/(m/(↑(46:ℕ):ℝ)) := by simpa using hf y hy
  have hd := first (n := 46) (by norm_num) hm' he (inside hx)
  have hdd := second (n := 46) (by norm_num) hm' he (inside hx)
  have hR : |SignedTangent.R 46 m x| ≤ 6000 := by
    rw [hf x (inside hx),abs_div,abs_of_pos (by positivity : 0 < m/46),
      div_le_iff₀ (by positivity)] at hb
    linarith only [hb,hm.2]
  have hx' : |x| ≤ 3.5 := abs_le.mpr hx
  have hx₂ : x^2 ≤ 13 := by nlinarith only [sq_le_sq.mpr (hx'.trans_eq (abs_of_pos (by norm_num : (0:ℝ) < 3.5)).symm)]
  have hr : 33 ≤ rad 46 x := by unfold rad; linarith only [hx₂]
  have hr' : 0 < rad 46 x := by linarith only [hr]
  refine ⟨⟨hd.differentiableAt,?_⟩,⟨hdd.differentiableAt,?_⟩⟩
  · rw [hd.deriv,Nat.cast_ofNat,rate,Rp,abs_div,abs_div,abs_mul,
      abs_of_pos hp,abs_of_pos hr',abs_of_pos (by positivity : 0 < m/46),
      div_le_iff₀ (by positivity),div_le_iff₀ hr']
    have hn : |x*SignedTangent.R 46 m x-1| ≤ 3.5*6000+1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_one]
      exact add_le_add (mul_le_mul hx' hR (abs_nonneg _) (by norm_num)) le_rfl
    linarith only [mul_le_mul_of_nonneg_left hn hp.le,mul_le_mul_of_nonneg_left hr hp.le,hp]
  · rw [hdd.deriv,Nat.cast_ofNat,bend,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 46),
      abs_of_pos (sq_pos_of_pos hr'),div_le_iff₀ (sq_pos_of_pos hr')]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 46)).trans
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 46+(m+1)*x^2),
      abs_of_pos (by positivity : 0 < m+2)]
    have ha : 46+(m+1)*x^2 ≤ 46+47*13 := by
      nlinarith only [mul_le_mul_of_nonneg_right hm.2 (sq_nonneg x),hx₂]
    linarith only [mul_le_mul ha hR (abs_nonneg _) (by norm_num),
      mul_le_mul (add_le_add_left hm.2 2) hx' (abs_nonneg _) (by norm_num),
      pow_le_pow_left₀ (by norm_num) hr 2]

/-- The inner secant is a first derivative at an intermediate point;
its distance to the base point cannot exceed the original spacing. -/
theorem middle_secants {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ y ∈ I, (DifferentiableAt ℝ F y ∧ |deriv F y| ≤ B) ∧
      (DifferentiableAt ℝ (deriv F) y ∧ |deriv (deriv F) y| ≤ B))
    (hr : r ∈ I) (hx : x ∈ I) (hne : x ≠ r) :
    |diffAt r F x| ≤ B ∧ |diffAt r (diffAt r F) x| ≤ B := by
  have mean (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
      ∃ y ∈ Ioo u v, deriv F y = (F v-F u)/(v-u) := by
    have hs := Icc_subset_Icc hu.1 hv.2
    exact exists_hasDerivAt_eq_slope F (deriv F) huv
      (fun y hy => (hd y (hs hy)).1.1.continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hs (Ioo_subset_Icc_self hy))).1.1.hasDerivAt)
  have hm : ∃ y ∈ uIcc r x, diffAt r F x = deriv F y := by
    rw [diffAt,ite_eq_right hne]
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨y,hy,he⟩ := mean x r hx hr h
      refine ⟨y,by rw [uIcc_comm,uIcc_of_le h.le]; exact Ioo_subset_Icc_self hy,?_⟩
      rw [he,← neg_div_neg_eq,neg_sub,neg_sub]
    obtain ⟨y,hy,he⟩ := mean r x hr hx h
    exact ⟨y,by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hy,he.symm⟩
  obtain ⟨y,hy,he⟩ := hm
  have hy' := uIcc_subset_Icc hr hx hy
  refine ⟨he.symm ▸ (hd y hy').1.2,?_⟩
  have h := (convex_Icc (-3.5:ℝ) 3.5).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv F) (f' := deriv (deriv F))
    (fun u hu => (hd u hu).2.1.hasDerivAt.hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (hd u hu).2.2) hr hy'
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  rw [diffAt,ite_eq_right hne,he,show diffAt r F r = deriv F r by simp [diffAt],
    abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hB)

end SphericalCovering.AngularLoss.AngularRoot.Cell

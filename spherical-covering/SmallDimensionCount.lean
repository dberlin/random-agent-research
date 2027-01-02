module

public import ChartMass
public import RegularMono
public import SiteCount
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The first integer step above the orthoplex. Work with the difference of
normalized masses rather than differentiating a quotient. In the Schläfli
recursion the dimension drops by two and the excess increases by four. -/

namespace SphericalCovering
open Real Set Module
noncomputable section
namespace SmallDimensionCount
open ChartGaussian.Moments.Mass

variable {m n : ℕ} {a c : ℝ}

private def gap (n : ℕ) (c a : ℝ) :=
  2^n * ((2*(n:ℝ)+c)*Y n false a - Y n true a)

private def rate (n : ℕ) := (n:ℝ)*((n:ℝ)-1)/π

private lemma initial (n : ℕ) (c : ℝ) : gap n c 0 = c := by
  simp only [gap,Y_zero,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

private lemma valid (ha : a ∈ Icc (0:ℝ) (1/4)) (n : ℕ) : Valid n a := by
  refine ⟨by linarith [ha.2],?_⟩
  unfold B
  linarith only [ha.2,mul_nonneg (Nat.cast_nonneg n) ha.1]

private lemma diff (ha : a ∈ Icc (0:ℝ) (1/4)) (m : ℕ) (c : ℝ) :
    HasDerivAt (gap (m+2) c) (-(4*kernel m a)*gap m (c+4) a) a := by
  have h := valid ha (m+2)
  convert (((Y_deriv h false).const_mul (2*((m+2:ℕ):ℝ)+c)).sub
    (Y_deriv h true)).const_mul ((2:ℝ)^(m+2)) using 1
  · rfl
  unfold gap
  push_cast
  ring

private lemma step (ha : a ∈ Ioc (0:ℝ) (1/4)) (m : ℕ) (c : ℝ) :
    ∃ x ∈ Ioo 0 a, gap (m+2) c a = c - a*(4*kernel m x)*gap m (c+4) x := by
  have h (x) (hx : x ∈ Icc 0 a) := diff (show x ∈ Icc (0:ℝ) (1/4) from
    ⟨hx.1,hx.2.trans ha.2⟩) m c
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (gap (m+2) c)
    (fun t => -(4*kernel m t)*gap m (c+4) t) ha.1
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  rw [initial,sub_zero,eq_div_iff ha.1.ne'] at he
  exact ⟨x,hx,by linarith only [he]⟩

private lemma rate_eq (m : ℕ) : rate (m+2) = ((m:ℝ)+2)*(m+1)/π := by
  unfold rate; push_cast; ring

private lemma kernel_eq (ha : a ∈ Icc (0:ℝ) (1/4)) (m : ℕ) :
    4*kernel m a = rate (m+2)/(B (m+1) a*(√(B (m+2) a)*√(B m a))) := by
  rw [kernel,rate_eq]
  have h := (valid ha m).2
  have h' := (valid ha (m+1)).2
  have h'' := (valid ha (m+2)).2
  field_simp

private lemma kernel_pos (ha : a ∈ Icc (0:ℝ) (1/4)) (m : ℕ) : 0 < 4*kernel m a := by
  rw [kernel_eq ha,rate_eq]
  have h := (valid ha m).2
  have h' := (valid ha (m+1)).2
  have h'' := (valid ha (m+2)).2
  positivity

private lemma kernel_lt (hm : 1 ≤ m) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    4*kernel m a < rate (m+2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h (k : ℕ) (hk : m ≤ k) : 1 ≤ √(B k a) := by
    apply Real.one_le_sqrt.mpr
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (hm'.trans (by exact_mod_cast hk))) ha.1.le)
  have hb : 1 < B (m+1) a := by
    simp only [B,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact lt_add_of_pos_right _ (mul_pos (by linarith) ha.1)
  rw [kernel_eq ⟨ha.1.le,ha.2⟩,rate_eq]
  exact div_lt_self (by positivity) (one_lt_mul_of_lt_of_le hb
    (one_le_mul_of_one_le_of_one_le (h _ (by omega)) (h _ le_rfl)))

private lemma kernel_upper (ha : a ∈ Ioc (0:ℝ) (1/4)) (m : ℕ) :
    4*kernel m a ≤ rate (m+2)+1/π := by
  by_cases hm : 1 ≤ m
  · exact (kernel_lt hm ha).le.trans (le_add_of_nonneg_right (by positivity))
  have h : 2/3 ≤ √(1-a) := (Real.le_sqrt (by norm_num) (by linarith [ha.2])).mpr
    (by linarith [ha.2])
  have h' : 1 ≤ √(1+a) := Real.one_le_sqrt.mpr (by linarith [ha.1])
  rw [show m = 0 by omega,kernel_eq ⟨ha.1.le,ha.2⟩,rate_eq]
  norm_num [B,← sub_eq_add_neg]
  have hp : 0 < 1-a := by linarith [ha.2]
  have ha' := ha.1
  field_simp
  linarith only [mul_le_mul h' h (by norm_num) (by positivity)]

private lemma rate_mono (hm : m ≤ n) : rate m ≤ rate n := by
  have h : (m:ℝ) ≤ n := by exact_mod_cast hm
  apply div_le_div_of_nonneg_right _ pi_pos.le
  rcases m with _|m
  · cases n <;> simp
    positivity
  · push_cast at *
    exact mul_le_mul h (by linarith) (by linarith) (by positivity)

/-- Uniform control of every lower-dimensional gap appearing in the first step. -/
private lemma lower_steps (hm : m+2 ≤ n) (hc : 5 ≤ c) (ha : a ∈ Icc (0:ℝ) (1/4))
    (ht : a*rate n ≤ 1/3) :
    c - a*(rate m+1/π)*(c+4) ≤ gap m c a ∧ gap m c a ≤ c ∧ 0 ≤ gap m c a := by
  induction m using Nat.strong_induction_on generalizing c a with
  | ind m ih =>
    have hp : 0 ≤ rate m+1/π := by
      have h : 0 ≤ rate m := by simpa [rate] using rate_mono (Nat.zero_le m)
      positivity
    have hc' : 0 ≤ c+4 := by linarith
    have ha' := ha.1
    by_cases h : m ≤ 1
    · have he : gap m c a = c := by
        simp only [gap,Y_small h (show 0 < 1-a by linarith [ha.2]),ite_true,
          Bool.false_eq_true,ite_false]
        field_simp
        ring
      rw [he]
      exact ⟨sub_le_self _ (by positivity),le_rfl,by linarith⟩
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
    rcases ha'.eq_or_lt with he|he
    · subst a; simp [initial,show 0 ≤ c by linarith]
    obtain ⟨x,hx,e⟩ := step ⟨he,ha.2⟩ k c
    have hx' : x ∈ Icc (0:ℝ) (1/4) := ⟨hx.1.le,hx.2.le.trans ha.2⟩
    have hr : rate (k+2)+1/π ≤ rate n := by
      refine le_trans ?_ (rate_mono hm)
      rw [rate_eq,rate_eq (k+2)]
      push_cast
      field_simp
      linarith
    have hn : 0 ≤ rate n := by linarith only [hp,hr]
    obtain ⟨_,hu,hl⟩ := ih k (by omega) (by omega) (by linarith : 5 ≤ c+4) hx'
      ((mul_le_mul_of_nonneg_right hx.2.le hn).trans ht)
    have hk := kernel_pos hx' k
    have hb := mul_le_mul (mul_le_mul_of_nonneg_left (kernel_upper ⟨hx.1,hx'.2⟩ k) ha')
      hu hl (mul_nonneg ha' hp)
    rw [e]
    refine ⟨sub_le_sub_left hb _,sub_le_self _ (by positivity),?_⟩
    have hq := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr ha').trans ht) hc'
    linarith only [hb,hq,hc]

private lemma kernel_lower (ha : a ∈ Icc (0:ℝ) (1/4)) (m : ℕ) :
    rate (m+2)*(1-2*m*a) ≤ 4*kernel m a := by
  have h := (valid ha m).2
  have h' := (valid ha (m+1)).2
  have h'' := (valid ha (m+2)).2
  have hg : √(B (m+2) a)*√(B m a) ≤ B (m+1) a := by
    have e : B (m+2) a+B m a = 2*B (m+1) a := by unfold B; push_cast; ring
    nlinarith only [e,sq_nonneg (√(B (m+2) a)-√(B m a)),sq_sqrt h.le,sq_sqrt h''.le]
  rw [kernel_eq ha,rate_eq]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hg h'.le))
  rw [le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  have hx := ha.1
  simp only [B,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  linarith only [show 0 ≤ ((m:ℝ)*a)^2*(3+2*m*a) by positivity]

private lemma slope_bound (hm : 1 ≤ m) (ha : a ∈ Icc (0:ℝ) (1/4))
    (ht : a*rate (m+2) ≤ 1/3) :
    rate (m+2)*(5-9*(a*rate (m+2))) ≤ 4*kernel m a*gap m 5 a := by
  obtain ⟨hl,hu,hg⟩ := lower_steps (m := m) le_rfl (by norm_num : (5:ℝ) ≤ 5) ha ht
  have hr : 0 < rate (m+2) := by rw [rate_eq]; positivity
  have hx := ha.1
  have hc : 9*(rate m+1/π)+10*m ≤ 9*rate (m+2) := by
    rw [rate_eq,rate]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (show π ≤ 3.6 by linarith [pi_lt_d4])
      (Nat.cast_nonneg (α := ℝ) m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kernel_lower ha m) hg)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  linarith only [hl,mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (m:ℝ)*a by positivity)]

private lemma negative (hm : 1 ≤ m) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : a*rate (m+2) = 4/15) : gap (m+2) 1 a < 0 := by
  let R := rate (m+2)
  have hr : 0 < R := by unfold R; rw [rate_eq]; positivity
  let f := fun x : ℝ => gap (m+2) 1 x + 5*(x*R)-(9/2)*(x*R)^2
  have d (x) (hx : x ∈ Icc 0 a) : HasDerivAt f
      (-(4*kernel m x)*gap m 5 x + R*(5-9*(x*R))) x := by
    have hd := (hasDerivAt_id' x).mul_const R
    convert ((diff ⟨hx.1,hx.2.trans ha.2⟩ m 1).add
      (hd.const_mul 5)).sub ((hd.pow 2).const_mul (9/2)) using 1
    norm_num
    ring
  have hf : AntitoneOn f (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hi : x ∈ Icc 0 a := interior_subset hx
    rw [(d x hi).deriv]
    have hb := slope_bound hm ⟨hi.1,hi.2.trans ha.2⟩
      ((mul_le_mul_of_nonneg_right hi.2 hr.le).trans (by linarith only [ht]))
    unfold R
    linarith only [hb]
  have h := hf (left_mem_Icc.mpr ha.1.le) (right_mem_Icc.mpr ha.1.le) ha.1.le
  simp only [f,R,ht,initial,zero_mul] at h
  linarith only [h]

private lemma positive (hm : 1 ≤ m) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (ht : a*rate (m+2) ≤ 1/5) : 0 < gap (m+2) 1 a := by
  obtain ⟨x,hx,e⟩ := step ha m 1
  have hr : 0 < rate (m+2) := by rw [rate_eq]; positivity
  have hx' : x ∈ Ioc (0:ℝ) (1/4) := ⟨hx.1,hx.2.le.trans ha.2⟩
  have hu := (lower_steps (m := m) le_rfl (by norm_num : (5:ℝ) ≤ 1+4) ⟨hx.1.le,hx'.2⟩
    ((mul_le_mul_of_nonneg_right hx.2.le hr.le).trans (by linarith only [ht]))).2.1
  have hp := kernel_pos ⟨hx.1.le,hx'.2⟩ m
  linarith only [e,ht,mul_lt_mul_of_pos_left (kernel_lt hm hx') ha.1,
    mul_le_mul_of_nonneg_left hu (mul_pos ha.1 hp).le]

theorem root (hn : 3 ≤ n) :
    ∃ K ∈ Ioo (1+π/(5*n)) (1+4*π/(15*n)), regularPrice n K = 2*n+1 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hr : 0 < rate n := by unfold rate; positivity
  let l := (1/5)/rate n
  let u := (4/15)/rate n
  have hl : 0 < l := by unfold l; positivity
  have hlu : l < u := div_lt_div_of_pos_right (by norm_num) hr
  have hu : u ≤ 1/4 := by
    rw [show u = (4/15)/rate n by rfl,div_le_iff₀ hr,rate]
    field_simp
    nlinarith only [hn',pi_lt_four,sq_nonneg ((n:ℝ)-3)]
  have gl : 0 < gap n 1 l := by
    have h : l*rate n = 1/5 := div_mul_cancel₀ _ hr.ne'
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact positive (by omega) ⟨hl,hlu.le.trans hu⟩ h.le
  have gu : gap n 1 u < 0 := by
    have h : u*rate n = 4/15 := div_mul_cancel₀ _ hr.ne'
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact negative (by omega) ⟨hl.trans hlu,hu⟩ h
  have hc : ContinuousOn (gap n 1) (Icc l u) := by
    intro x hx
    have hi : x ∈ Icc (0:ℝ) (1/4) := ⟨hl.le.trans hx.1,hx.2.trans hu⟩
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    exact (diff hi m 1).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc' hlu.le hc
    (show (0:ℝ) ∈ Icc (gap n 1 u) (gap n 1 l) from ⟨gu.le,gl.le⟩)
  have hxl : l < x := hx.1.lt_of_ne (by intro h; rw [← h] at hg; exact gl.ne' hg)
  have hxu : x < u := hx.2.lt_of_ne (by intro h; rw [h] at hg; exact gu.ne hg)
  have hB : B n l = 1+π/(5*n) := by unfold B l rate; field_simp
  have hU : B n u = 1+4*π/(15*n) := by unfold B u rate; field_simp
  refine ⟨B n x,⟨hB ▸ add_lt_add_right (mul_lt_mul_of_pos_left hxl hn₁) 1,
    hU ▸ add_lt_add_right (mul_lt_mul_of_pos_left hxu hn₁) 1⟩,?_⟩
  have hv := valid (show x ∈ Icc (0:ℝ) (1/4) from ⟨hl.le.trans hx.1,hx.2.trans hu⟩) n
  have he : (B n x-1)/((n:ℝ)-1) = x := by
    rw [B,add_sub_cancel_left,mul_div_cancel_left₀ _ hn₁.ne']
  have hb : B n x < n := by unfold B; linarith only [mul_pos hn₁ hv.1]
  have hp : 0 < rawMass n false x := by
    have h := density_mass_pos (regular_integrable (by omega : 1 < n) hv.2 hb)
    change 0 < rawMass n false ((B n x-1)/((n:ℝ)-1)) at h
    rwa [he] at h
  have hF : 0 < factor n x := by have := hv.1; unfold factor; positivity
  have hY := sqrt_pos.mpr hv.2
  simp only [gap,Y,X,link,Bool.false_eq_true,ite_false,ite_true,add_zero] at hg
  have hz : (2*(n:ℝ)+1)*rawMass n false x = rawMass n true x+n*rawMass n false x := by
    apply mul_left_cancel₀ (show (2:ℝ)^n*√(B n x)*factor n x ≠ 0 by positivity)
    linarith only [hg]
  change (n:ℝ)+rawMass n true ((B n x-1)/((n:ℝ)-1)) /
    rawMass n false ((B n x-1)/((n:ℝ)-1)) = _
  rw [he]
  field_simp
  linarith only [hz]

end SmallDimensionCount

variable {n : ℕ} {K : ℝ}

/-- Parameter at which the regular price first uses up the extra site
forced by integrality above the orthoplex. -/
def firstCountCut (hn : 3 ≤ n) : ℝ := (SmallDimensionCount.root hn).choose

theorem firstCountCut_bounds (hn : 3 ≤ n) :
    firstCountCut hn ∈ Ioo (1+π/(5*n)) (1+4*π/(15*n)) :=
  (SmallDimensionCount.root hn).choose_spec.1

theorem firstCountCut_price (hn : 3 ≤ n) :
    regularPrice n (firstCountCut hn) = 2*n+1 :=
  (SmallDimensionCount.root hn).choose_spec.2

theorem firstCountCut_mem (hn : 3 ≤ n) : firstCountCut hn ∈ Ioo 1 (n:ℝ) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨hl,hu⟩ := firstCountCut_bounds hn
  refine ⟨lt_trans (lt_add_of_pos_right _ (by positivity)) hl,hu.trans ?_⟩
  field_simp
  nlinarith only [hn',pi_lt_four,sq_nonneg ((n:ℝ)-3)]

/-- The exact limit of a strict comparison based on the integer `2n+1` alone. -/
theorem regularPrice_lt_first_count_iff (hn : 3 ≤ n) (hk : K ∈ Ioo (0:ℝ) n) :
    regularPrice n K < 2*n+1 ↔ K < firstCountCut hn := by
  obtain ⟨hl,hu⟩ := firstCountCut_mem hn
  rw [← firstCountCut_price hn]
  exact (regularPrice_strictMonoOn hn).lt_iff_lt hk ⟨zero_lt_one.trans hl,hu⟩

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ}

/-- Integrality gains one site as soon as the orthoplex radius is crossed. -/
theorem UnitCapCover.first_count (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 0 < n) (hr : r ∈ Ioo 0 (π/2)) (hk : 1 < capParameter n r) :
    2*n+1 ≤ Fintype.card ι := by
  have hne := Module.nontrivial_of_finrank_pos (hd.symm ▸ hn : 0 < finrank ℝ E)
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  have hp := norm_pos_iff.mpr hx
  have hi : Nonempty ι := by
    obtain ⟨i,_⟩ := hc.2 (‖x‖⁻¹ • x) (Metric.mem_sphere.mpr (by
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']))
    exact ⟨i⟩
  have h : 2*(n:ℝ) < Fintype.card ι := by
    linarith only [(hc.site_count hd hn hr).1,mul_lt_mul_of_pos_left hk
      (show 0 < (n:ℝ) by exact_mod_cast hn)]
  exact Nat.succ_le_of_lt (by exact_mod_cast h)

/-- Strict throughout the open first step, in every dimension from three up. -/
theorem UnitCapCover.first_count_strict (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π/2)) (hk : 1 < capParameter n r)
    (hu : capParameter n r < firstCountCut hn) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  have h := hc.first_count hd (by omega) hr hk
  exact ((regularPrice_lt_first_count_iff hn (capParameter_bounds (by omega) hr)).mpr hu).trans_le
    (by exact_mod_cast h)

/-- Closed explicit subinterval: strict even at the stated right endpoint. -/
theorem UnitCapCover.above_orthoplex_strict (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π/2)) (hk : 1 < capParameter n r)
    (hu : capParameter n r ≤ 1+π/(5*n)) :
    regularPrice n (capParameter n r) < Fintype.card ι :=
  hc.first_count_strict hd hn hr hk (hu.trans_lt (firstCountCut_bounds hn).1)

/-- At the exact cutoff the bound is weak, with equality precisely for
a list of `2n+1` sites; no existence of such a cover is asserted. -/
theorem UnitCapCover.first_count_endpoint (hc : UnitCapCover v r) (hd : finrank ℝ E = n)
    (hn : 3 ≤ n) (hr : r ∈ Ioo 0 (π/2)) (he : capParameter n r = firstCountCut hn) :
    regularPrice n (capParameter n r) ≤ Fintype.card ι ∧
      (regularPrice n (capParameter n r) = Fintype.card ι ↔ Fintype.card ι = 2*n+1) := by
  have h := hc.first_count hd (by omega) hr (he.symm ▸ (firstCountCut_mem hn).1)
  rw [he,firstCountCut_price hn]
  refine ⟨by exact_mod_cast h,?_⟩
  rw [eq_comm]
  norm_cast

end
end SphericalCovering

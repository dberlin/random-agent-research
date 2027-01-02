module

public import SignedFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedIntensityBounds
open Real MeasureTheory Set SignedIntensity SignedPerpLaw SignedPair
open SignedTangent hiding J

/-! Endpoint tests on unit coordinates. Integer-dimensional cap masses are
computed by a two-step recurrence, including the even-dimensional arcsine
case. In particular cell weights are exact cap differences, and the mesh
can follow the scale of the tilted mass. -/

variable {n j : ℕ} {a P d t h l r s x y b u v : ℝ}

/-- Unnormalized cap on the sphere in dimension `j+2`. -/
def primitive : ℕ → ℝ → ℝ
  | 0, x => π/2 - arcsin x
  | 1, x => 1-x
  | j+2, x => (((j:ℝ)+1)*primitive j x - x*f 1 (j+3) x)/(j+2)

private lemma rad_mem (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ 1-x^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

private lemma rad_in (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

private lemma f_step (j : ℕ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    f 1 (j+3) x = (1-x^2) * f 1 (j+1) x := by
  unfold f rad
  rw [show ((j:ℝ)+3-2)/2 = 1+((j:ℝ)+1-2)/2 by ring,
    Real.rpow_add (rad_in hx),Real.rpow_one]

lemma primitive_deriv (j : ℕ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (primitive j) (-f 1 (j+1) x) x := by
  induction j using Nat.twoStepInduction with
  | zero =>
    refine ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_sub (π/2)).congr_deriv ?_
    simp only [Nat.cast_zero,zero_add,f,rad,show ((1:ℝ)-2)/2 = -(1/2) by norm_num,
      Real.rpow_neg (rad_in hx).le,Real.sqrt_eq_rpow,one_div]
  | one =>
    refine ((hasDerivAt_id' x).const_sub 1).congr_deriv ?_
    norm_num [f]
  | more j ih _ =>
    have hx' : x ∈ band 1 := by simpa [band] using hx
    have hf := f_deriv zero_lt_one hx' ((j:ℝ)+3)
    refine (((ih.const_mul ((j:ℝ)+1)).fun_sub ((hasDerivAt_id' x).fun_mul hf)).div_const
      ((j:ℝ)+2)).congr_deriv ?_
    rw [Nat.cast_add,Nat.cast_ofNat,show (j:ℝ)+2+1 = j+3 by ring,f_step j hx,rad]
    have := rad_in hx
    field_simp
    ring

lemma primitive_cont (j : ℕ) : Continuous (primitive j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact continuous_const.sub continuous_arcsin
  | one => exact continuous_const.sub continuous_id'
  | more j ih _ =>
    have hc := f_cont 1 (show 2 < (j:ℝ)+3 by linarith [Nat.cast_nonneg (α := ℝ) j])
    exact ((continuous_const.mul ih).sub (continuous_id'.mul hc)).div_const _

lemma primitive_one (j : ℕ) : primitive j 1 = 0 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [primitive]
  | one => simp [primitive]
  | more j ih _ =>
    have hp : 0 < ((j:ℝ)+3-2)/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simp [primitive,ih,f,rad,zero_rpow hp.ne']

lemma primitive_half (j : ℕ) : primitive j 0 = primitive j (-1) / 2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [primitive]
  | one => norm_num [primitive]
  | more j ih _ =>
    have hp : 0 < ((j:ℝ)+3-2)/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    simp [primitive,ih,f,rad,zero_rpow hp.ne']
    ring

lemma primitive_eq (hj : 2 < (j:ℝ)+1) (hx : x ∈ Icc (-1:ℝ) 1) :
    primitive j x = q 1 (j+1) x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => -primitive j y)
    hx.2 (primitive_cont j).neg.continuousOn (fun y hy =>
      (primitive_deriv j (show y ∈ Ioo (-1:ℝ) 1 from ⟨hx.1.trans_lt hy.1,hy.2⟩)).neg.congr_deriv
        (by rw [neg_neg])) ((f_cont 1 hj).intervalIntegrable _ _)
  rw [q,sqrt_one,he,primitive_one]
  ring

/-- Endpoint evaluation of the upper cap and its density in dimension n. -/
def cap (n : ℕ) (x : ℝ) := primitive (n-2) (min 1 (max (-1) x)) / primitive (n-2) (-1)
def pdf (n : ℕ) (x : ℝ) := f 1 (n-1) x / primitive (n-2) (-1)

private lemma dim (hn : 3 < (n:ℝ)) : ((n-2:ℕ):ℝ)+1 = n-1 := by
  rw [Nat.cast_sub (by exact_mod_cast (show (2:ℝ) ≤ n by linarith)),Nat.cast_ofNat]
  ring

private lemma norm_eq (hn : 3 < (n:ℝ)) : primitive (n-2) (-1) = q 1 (n-1) (-1) := by
  rw [primitive_eq (by rw [dim hn]; linarith) (left_mem_Icc.mpr (by norm_num)),dim hn]

theorem cap_eq (hn : 3 < (n:ℝ)) (x : ℝ) : cap n x = tail n x := by
  have hx : min 1 (max (-1) x) ∈ Icc (-1:ℝ) 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  rw [cap,norm_eq hn,primitive_eq (by rw [dim hn]; linarith) hx,dim hn,tail]

theorem pdf_eq (hn : 3 < (n:ℝ)) (x : ℝ) : pdf n x = dens n x := by
  rw [pdf,norm_eq hn,dens]

private lemma norm_pos (hn : 3 < (n:ℝ)) : 0 < primitive (n-2) (-1) := by
  rw [norm_eq hn]
  exact normalizer (by linarith)

lemma cap_zero (hn : 3 < (n:ℝ)) : cap n 0 = 1/2 := by
  rw [cap,max_eq_right (by norm_num : (-1:ℝ) ≤ 0),min_eq_right zero_le_one,primitive_half]
  have := norm_pos hn
  field_simp

lemma cap_one (n : ℕ) : cap n 1 = 0 := by simp [cap,primitive_one]

lemma cap_anti (hn : 3 < (n:ℝ)) : Antitone (cap n) := by
  have hq : AntitoneOn (primitive (n-2)) (Icc (-1:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (primitive_cont _).continuousOn
    · rw [interior_Icc]
      exact fun _ hx => (primitive_deriv _ hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz
    rw [(primitive_deriv _ hz).deriv]
    exact neg_nonpos.mpr (Real.rpow_nonneg (rad_in hz).le _)
  have hc (x : ℝ) : min 1 (max (-1) x) ∈ Icc (-1:ℝ) 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  intro x y hxy
  exact div_le_div_of_nonneg_right (hq (hc x) (hc y) (by gcongr)) (norm_pos hn).le

lemma cap_nonneg (hn : 3 < (n:ℝ)) (x : ℝ) : 0 ≤ cap n x := by
  rcases le_total x 1 with h|h
  · exact (cap_one n).symm.le.trans (cap_anti hn h)
  simp [cap,max_eq_right (by linarith : -1 ≤ x),min_eq_left h,primitive_one]

lemma density_nonneg (hn : 3 < (n:ℝ)) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ dens n x :=
  div_nonneg (rpow_nonneg (rad_mem hx) _) (normalizer (by linarith)).le

lemma density_anti (hn : 3 < (n:ℝ)) : AntitoneOn (dens n) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right (rpow_le_rpow (rad_mem ⟨by linarith [hy.1],hy.2⟩)
    (sub_le_sub_left (pow_le_pow_left₀ hx.1 hxy 2) _) (by linarith)) (normalizer (by linarith)).le

lemma interval_mass (hn : 3 < (n:ℝ)) (hx : -1 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    ∫ z in x..y, dens n z = cap n x - cap n y := by
  have step (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : (∫ t in z..1, dens n t) = cap n z := by
    rw [cap_eq hn,tail,min_eq_right (max_le (by norm_num) hz.2),max_eq_right hz.1,q,sqrt_one]
    simp only [dens,intervalIntegral.integral_div]
  have hc : Continuous (dens n) := (f_cont _ (by linarith)).div_const _
  rw [← step x ⟨hx,hxy.trans hy⟩,← step y ⟨hx.trans hxy,hy⟩]
  exact eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable x y) (hc.intervalIntegrable y 1))

/-! Uniform pair coefficient. The maximum is at the reciprocal square
root of `n-4`; its value does not depend on the transverse quantile. -/

def peak (n : ℕ) := √(1/((n:ℝ)-4))
def pairCoeff (n : ℕ) := peak n * pdf (n-2) (peak n) / ((n:ℝ)-4)

variable (hn : 6 < (n:ℝ))
include hn

private lemma prev : ((n-1:ℕ):ℝ) = n-1 := by
  rw [Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ n by linarith)),Nat.cast_one]

private lemma prev₂ : ((n-2:ℕ):ℝ) = n-2 := by
  rw [Nat.cast_sub (by exact_mod_cast (show (2:ℝ) ≤ n by linarith)),Nat.cast_ofNat]

private lemma large : 3 < (n:ℝ) := by linarith
private lemma large₁ : 3 < ((n-1:ℕ):ℝ) := by rw [prev hn]; linarith
private lemma large₂ : 3 < ((n-2:ℕ):ℝ) := by rw [prev₂ hn]; linarith

private lemma peak_mem : peak n ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < (n:ℝ)-4 := by linarith
  exact ⟨sqrt_pos.mpr (by positivity),(sqrt_lt (by positivity) zero_lt_one.le).mpr
    (by rw [one_pow]; exact (div_lt_one hp).mpr (by linarith))⟩

private lemma peak_bound (hs : s ∈ Ioo (0:ℝ) 1) :
    s*f 1 ((n:ℝ)-3) s ≤ peak n * f 1 ((n:ℝ)-3) (peak n) := by
  let m := (n:ℝ)-3
  let g := fun z => z*f 1 m z
  have hm : 2 < m := by unfold m; linarith
  have hp : 0 < (n:ℝ)-4 := by linarith
  have hpeak := peak_mem hn
  have he : ((n:ℝ)-4)*peak n^2 = 1 := by
    rw [peak,sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  have derv (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g ((1-((n:ℝ)-4)*x^2)*(f 1 m x/rad 1 x)) x := by
    have hb : x ∈ band 1 := by rw [band,sqrt_one]; exact ⟨by linarith [hx.1],hx.2⟩
    have hr := rad_pos zero_lt_one hb
    refine ((hasDerivAt_id' x).fun_mul (f_deriv zero_lt_one hb m)).congr_deriv ?_
    field_simp
    unfold rad m
    ring
  have hf (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ f 1 m x / rad 1 x := by
    have hb : x ∈ band 1 := by rw [band,sqrt_one]; exact ⟨by linarith [hx.1],hx.2⟩
    exact (div_pos (f_pos zero_lt_one hb) (rad_pos zero_lt_one hb)).le
  have hc : Continuous g := continuous_id'.fun_mul (f_cont _ hm)
  rcases le_total s (peak n) with hu|hu
  · have hh (x : ℝ) (hx : x ∈ interior (Icc s (peak n))) : x ∈ Ioo (0:ℝ) 1 :=
      ⟨hs.1.trans_le (interior_subset hx).1,(interior_subset hx).2.trans_lt hpeak.2⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc s (peak n)) hc.continuousOn
      (fun x hx => (derv x (hh x hx)).differentiableAt.differentiableWithinAt) _
      (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    intro x hx
    rw [(derv x (hh x hx)).deriv]
    exact mul_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hh x hx).1.le (interior_subset hx).2 _) hp.le).trans_eq he)) (hf x (hh x hx))
  have hh (x : ℝ) (hx : x ∈ interior (Icc (peak n) s)) : x ∈ Ioo (0:ℝ) 1 :=
    ⟨hpeak.1.trans_le (interior_subset hx).1,(interior_subset hx).2.trans_lt hs.2⟩
  apply antitoneOn_of_deriv_nonpos (convex_Icc (peak n) s) hc.continuousOn
    (fun x hx => (derv x (hh x hx)).differentiableAt.differentiableWithinAt) _
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  intro x hx
  rw [(derv x (hh x hx)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he.symm.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpeak.1.le (interior_subset hx).1 _) hp.le)))
    (hf x (hh x hx))

theorem cost_bound (hs : s ∈ Ioo (0:ℝ) 1) : SignedPerp.cost ((n:ℝ)-1) s ≤ pairCoeff n := by
  rw [pairCoeff,pdf_eq (large₂ hn),SignedPerp.cost,SignedPerp.norm,dens,prev₂ hn,
    show (n:ℝ)-1-1 = n-2 by ring,show (n:ℝ)-1-3 = n-4 by ring,
    show (n:ℝ)-1-2 = n-3 by ring,show (n:ℝ)-2-1 = n-3 by ring,
    ← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (peak_bound hn hs)
    (normalizer (by linarith)).le) (by linarith)

private lemma pairCoeff_nonneg : 0 ≤ pairCoeff n :=
  (SignedPerp.cost_nonneg (by linarith : 5 < (n:ℝ)-1) (peak_mem hn)).trans
    (cost_bound hn (peak_mem hn))

omit hn

/-- The cap argument, extended monotonically to the poles. -/
def arg (l r t x : ℝ) :=
  if x ≤ -1 then 1 else if 1 ≤ x then -1 else min 1 (max (-1) (threshold l r t x))

private lemma arg_in (l r t x : ℝ) : arg l r t x ∈ Icc (-1:ℝ) 1 := by
  unfold arg
  split_ifs
  · exact right_mem_Icc.mpr (by norm_num)
  · exact left_mem_Icc.mpr (by norm_num)
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

private lemma arg_eq (hx : x ∈ Ioo (-1:ℝ) 1) (l r t : ℝ) :
    arg l r t x = min 1 (max (-1) (threshold l r t x)) := by
  rw [arg,ite_eq_right (not_le.mpr hx.1),ite_eq_right (not_le.mpr hx.2)]

lemma arg_anti (hr : 0 < r) (ht : 0 ≤ t) (htl : t ≤ l) :
    Antitone (arg l r t) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (threshold l r t) ((t*x-l)/(r*(√(1-x^2))^3)) x := by
    have hi := hasDerivAt_id' x
    have hp := rad_in hx
    have hq := sqrt_pos.mpr hp
    have hh : HasDerivAt (fun z => √(1-z^2)) (-(2*x)/(2*√(1-x^2))) x := by
      refine (((hi.pow 2).const_sub 1).sqrt hp.ne').congr_deriv ?_
      simp only [Pi.pow_apply]
      norm_num
    refine (((hi.const_mul l).const_sub t).fun_div (hh.const_mul r) (by positivity)).congr_deriv ?_
    field_simp
    rw [sq_sqrt hp.le]
    ring
  have hm : AntitoneOn (threshold l r t) (Ioo (-1:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((mul_le_of_le_one_right ht (interior_subset hx).2.le).trans htl)) (by positivity)
  intro x y hxy
  by_cases h₁ : x ≤ -1
  · rw [show arg l r t x = 1 by simp [arg,h₁]]
    exact (arg_in _ _ _ _).2
  by_cases h₂ : 1 ≤ y
  · rw [show arg l r t y = -1 by simp [arg,h₂,show ¬ y ≤ -1 by linarith]]
    exact (arg_in _ _ _ _).1
  have hx : x ∈ Ioo (-1:ℝ) 1 := ⟨not_le.mp h₁,hxy.trans_lt (not_le.mp h₂)⟩
  have hy : y ∈ Ioo (-1:ℝ) 1 := ⟨hx.1.trans_le hxy,not_le.mp h₂⟩
  rw [arg_eq hx,arg_eq hy]
  exact min_le_min le_rfl (max_le_max le_rfl (hm hx hy hxy))

include hn in
lemma prob_eq (hx : x ∈ Ioo (-1:ℝ) 1) (l r t : ℝ) :
    prob n l r t x = cap (n-1) (arg l r t x) := by
  rw [cap_eq (large₁ hn),prev hn,prob,tail,tail,arg_eq hx]
  have hu := arg_in l r t x
  rw [arg_eq hx] at hu
  rw [max_eq_right hu.1,min_eq_right hu.2]

/-- Exact cell weight: multiplication by the attenuation increases
the ambient dimension by two. -/
def cellMass (n : ℕ) (d u v : ℝ) :=
  (primitive n (-1)/(d*primitive (n-2) (-1))) * (cap (n+2) u - cap (n+2) v)

structure Mesh (u v : ℝ) where
  size : ℕ
  node : ℕ → ℝ
  left : node 0 = u
  right : node size = v
  mono : Monotone node

def Mesh.sum (m : Mesh u v) (n : ℕ) (d : ℝ) (z : ℝ → ℝ → ℝ) :=
  ∑ i ∈ Finset.range m.size, z (m.node i) (m.node (i+1)) *
    cellMass n d (m.node i) (m.node (i+1))

private lemma Mesh.inside (m : Mesh u v) {i : ℕ} (hi : i < m.size) :
    u ≤ m.node i ∧ m.node i ≤ m.node (i+1) ∧ m.node (i+1) ≤ v :=
  ⟨m.left.symm.le.trans (m.mono (Nat.zero_le _)),m.mono (Nat.le_succ _),
    (m.mono hi).trans_eq m.right⟩

private lemma Mesh.decompose (m : Mesh u v) {g : ℝ → ℝ} (hi : IntegrableOn g (Ioo u v)) :
    (∫ x in Ioo u v, g x) = ∑ i ∈ Finset.range m.size, ∫ x in Ioo (m.node i) (m.node (i+1)), g x := by
  have hs (i : ℕ) (h : i < m.size) : IntervalIntegrable g volume (m.node i) (m.node (i+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (m.inside h).2.1).mpr
      (hi.mono_set (Ioo_subset_Ioo (m.inside h).1 (m.inside h).2.2))
  have ht : u ≤ v := m.left.symm.le.trans ((m.mono (Nat.zero_le _)).trans_eq m.right)
  have he := intervalIntegral.sum_integral_adjacent_intervals hs
  rw [m.left,m.right,intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo] at he
  rw [← he]
  exact Finset.sum_congr rfl fun i hi => by
    rw [intervalIntegral.integral_of_le (m.inside (Finset.mem_range.mp hi)).2.1,
      integral_Ioc_eq_integral_Ioo]

include hn

private lemma density_cont : Continuous (dens n) :=
  (f_cont _ (by linarith)).div_const _

private lemma scaled_integrable {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (-1:ℝ) 1)) :
    IntegrableOn (fun x => g x * dens n x) (Ioo u v) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (density_cont hn).continuousOn
  have hsub := Ioo_subset_Ioo hu hv
  exact (hg.mono_set hsub).mul_bdd (density_cont hn).aestronglyMeasurable
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun _ hx =>
      hM _ (Ioo_subset_Icc_self (hsub hx)))

private lemma cell_integrable (d z u v : ℝ) :
    IntegrableOn (fun x => z*(weight d x * dens n x)) (Ioo u v) := by
  have hc := density_cont hn
  exact (show Continuous (fun x => z*(weight d x * dens n x)) by unfold weight; fun_prop)
    |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma cell_mass (hd : 0 < d) (hu : -1 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) (z : ℝ) :
    (∫ x in Ioo u v, z*(weight d x*dens n x)) = z*cellMass n d u v := by
  have hn' : 3 < ((n+2:ℕ):ℝ) := by push_cast; linarith
  rw [cellMass,← interval_mass hn' hu hv huv,intervalIntegral.integral_of_le huv,
    integral_Ioc_eq_integral_Ioo,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩
  dsimp only
  rw [← pdf_eq (large hn),← pdf_eq hn',pdf,pdf,weight,Nat.add_sub_cancel]
  have he : f 1 (((n+2:ℕ):ℝ)-1) x = (1-x^2)*f 1 (n-1) x := by
    have hs := f_step (n-2) hx'
    rwa [prev₂ hn,show (n:ℝ)-2+3 = ((n+2:ℕ):ℝ)-1 by push_cast; ring,
      show (n:ℝ)-2+1 = n-1 by ring] at hs
  rw [he]
  have hp := norm_pos (large hn)
  have hp' := norm_pos hn'
  rw [Nat.add_sub_cancel] at hp'
  field_simp

private lemma mesh_lower (m : Mesh u v) (hd : 0 < d) (hu : -1 ≤ u) (hv : v ≤ 1)
    {g : ℝ → ℝ} (hi : IntegrableOn (fun x => g x * dens n x) (Ioo u v))
    (z : ℝ → ℝ → ℝ)
    (hl : ∀ y b, u ≤ y → b ≤ v → ∀ x ∈ Ioo y b, z y b * weight d x ≤ g x) :
    m.sum n d z ≤ ∫ x in Ioo u v, g x * dens n x := by
  rw [m.decompose hi]
  apply Finset.sum_le_sum
  intro i hmem
  obtain ⟨h₁,h₂,h₃⟩ := m.inside (Finset.mem_range.mp hmem)
  rw [← cell_mass hn hd (hu.trans h₁) (h₃.trans hv) h₂]
  apply setIntegral_mono_on (cell_integrable hn _ _ _ _) (hi.mono_set
    (Ioo_subset_Ioo h₁ h₃)) measurableSet_Ioo
  intro x hx
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hl _ _ h₁ h₃ x hx) (density_nonneg (large hn)
    ⟨hu.trans (h₁.trans hx.1.le),hx.2.le.trans (h₃.trans hv)⟩)

private lemma mesh_upper (m : Mesh u v) (hd : 0 < d) (hu : -1 ≤ u) (hv : v ≤ 1)
    {g : ℝ → ℝ} (hi : IntegrableOn (fun x => g x * dens n x) (Ioo u v))
    (z : ℝ → ℝ → ℝ)
    (hl : ∀ y b, u ≤ y → b ≤ v → ∀ x ∈ Ioo y b, g x ≤ z y b * weight d x) :
    (∫ x in Ioo u v, g x * dens n x) ≤ m.sum n d z := by
  have hn' : IntegrableOn (fun x => -g x * dens n x) (Ioo u v) := by
    simp only [neg_mul]
    exact hi.neg
  have he := mesh_lower hn m hd hu hv hn' (fun y b => -z y b)
    (fun y b hy hb x hx => by rw [neg_mul]; exact neg_le_neg (hl y b hy hb x hx))
  simpa only [Mesh.sum,neg_mul,Finset.sum_neg_distrib,integral_neg,neg_le_neg_iff] using he

omit hn

/-- Monotone conditional probability at an endpoint, including the two poles. -/
def chance (n : ℕ) (l r t x : ℝ) := cap (n-1) (arg l r t x)

/-- Two branches of the diagonal receive opposite endpoint bounds. -/
def diagCell (n : ℕ) (d t a P l r y b : ℝ) :=
  min 1 (weight d b) * envelope a
    (min ((1-P)*chance n l r t y) (P*(1/2-chance n l r t b)))

def costCell (n : ℕ) (l r t y b : ℝ) :=
  pairCoeff n * max 0 (arg l r t y) * pdf (n-1) (max 0 (arg l r t b))

def traceCell (n : ℕ) (l r t : ℝ) (_ b : ℝ) := chance n l r t b

private lemma attenuate {C C₀ w w₀ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C₀) (hle : C₀ ≤ C)
    (hw₀ : 0 ≤ w₀) (hw : w₀ ≤ w) : min 1 w₀ * envelope a C₀ * w ≤ gain a C w := by
  have hp := hw₀.trans hw
  have he : 0 ≤ envelope a C₀ := by
    unfold envelope
    split
    · exact hc
    rename_i h
    have hpos : 0 < C₀ := by linarith
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le ha,sq_nonneg a]
  rcases le_total w 1 with hh|hh
  · refine le_trans ?_ (gain_lower ha hle hc le_rfl ⟨hp,hh⟩ (one_mul w).le)
    rw [one_mul,pow_two,mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hw) hp) he
  refine le_trans ?_ (gain_lower ha hle hc hh (right_mem_Icc.mpr zero_le_one) (mul_one w).le)
  rw [one_pow,mul_one,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp (min_le_left _ _)) he

/-- All coordinates are unit-sphere coordinates, including t and h. -/
structure Parameters (d t h a P l r : ℝ) : Prop where
  scale : 0 < d
  start : 0 ≤ t
  stop : h < 1
  clip : t ≤ h
  sign : 0 ≤ a
  prob : P ∈ Ioo (0:ℝ) 1
  left : 0 < l
  right : 0 < r
  circle : l^2+r^2 = 1
  level : t = l*h

variable (z : Parameters d t h a P l r)
include z

private lemma anti : Antitone (arg l r t) := by
  apply arg_anti z.right z.start
  exact z.level.le.trans (mul_le_of_le_one_right z.left.le z.stop.le)

include hn

private lemma chance_mono : Monotone (chance n l r t) :=
  fun _ _ hx => cap_anti (large₁ hn) (anti z hx)

private lemma diag_lower (hy : t ≤ y) (hb : b ≤ h) (hx : x ∈ Ioo y b) :
    diagCell n d t a P l r y b * weight d x ≤ diag n d t a P l r x := by
  have hx₀ := z.start.trans (hy.trans hx.1.le)
  have hb₀ := hx₀.trans hx.2.le
  have hb₁ := hb.trans_lt z.stop
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hx.2.trans hb₁⟩
  have hb' : b ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,hb₁⟩
  have hu : 0 ≤ arg l r t b := by
    rw [arg_eq hb']
    exact le_min zero_le_one (le_max_of_le_right (div_nonneg (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left hb z.left.le).trans_eq z.level.symm))
      (mul_nonneg z.right.le (sqrt_nonneg _))))
  have hp := z.prob.1.le
  have hp' := sub_nonneg.mpr z.prob.2.le
  have hc : 0 ≤ 1/2 - chance n l r t b := sub_nonneg.mpr
    ((cap_anti (large₁ hn) hu).trans_eq (cap_zero (large₁ hn)))
  have hw : weight d b ≤ weight d x := div_le_div_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_left₀ hx₀ hx.2.le 2) 1) z.scale.le
  unfold diagCell diag
  rw [prob_eq hn hx']
  exact attenuate z.sign (le_min
    (mul_nonneg hp' (cap_nonneg (large₁ hn) _)) (mul_nonneg hp hc))
    (min_le_min (mul_le_mul_of_nonneg_left (chance_mono hn z hx.1.le) hp')
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (chance_mono hn z hx.2.le) _) hp))
    (div_nonneg (rad_in hb').le z.scale.le) hw

private lemma cost_upper (hs : s ∈ Ioo (0:ℝ) 1) (hy : -1 ≤ y) (hb : b ≤ h)
    (hx : x ∈ Ioo y b) :
    pairError n d t l r s x ≤ costCell n l r t y b * weight d x := by
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨hy.trans_lt hx.1,hx.2.trans (hb.trans_lt z.stop)⟩
  have h₀ : max 0 (arg l r t b) ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (arg_in _ _ _ _).2⟩
  have hc := pairCoeff_nonneg hn
  unfold pairError costCell
  rw [pdf_eq (large₁ hn),prev hn]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (rad_in hx').le z.scale.le)
  unfold SignedUnit.error
  split
  · rename_i hh
    have he : arg l r t x = threshold l r t x := by
      rw [arg_eq hx',max_eq_right (by linarith [hh.1]),min_eq_right hh.2.le]
    have hl : max 0 (arg l r t b) ≤ threshold l r t x :=
      max_le hh.1.le ((anti z hx.2.le).trans_eq he)
    have hu : threshold l r t x ≤ max 0 (arg l r t y) :=
      he.symm.le.trans ((anti z hx.1.le).trans (le_max_right _ _))
    have ha := density_anti (large₁ hn) h₀ (Ioo_subset_Icc_self hh) hl
    have hp := density_nonneg (large₁ hn) (x := threshold l r t x)
      ⟨by linarith [hh.1],hh.2.le⟩
    rw [prev hn] at ha hp
    exact mul_le_mul (mul_le_mul (cost_bound hn hs) hu hh.1.le hc) ha hp
      (mul_nonneg hc (le_max_left _ _))
  have hp := density_nonneg (large₁ hn) (x := max 0 (arg l r t b))
    ⟨by linarith [h₀.1],h₀.2⟩
  rw [prev hn] at hp
  exact mul_nonneg (mul_nonneg hc (le_max_left _ _)) hp

private lemma trace_upper (hy : -1 ≤ y) (hb : b ≤ 1) (hx : x ∈ Ioo y b) :
    trace n d t l r x ≤ traceCell n l r t y b * weight d x := by
  have hx' : x ∈ Ioo (-1:ℝ) 1 := ⟨hy.trans_lt hx.1,hx.2.trans_le hb⟩
  rw [trace,prob_eq hn hx']
  exact mul_le_mul_of_nonneg_right (chance_mono hn z hx.2.le)
    (div_nonneg (rad_in hx').le z.scale.le)

private lemma pieces (s : ℝ) :
    IntegrableOn (diag n d t a P l r) (Ioo (-1:ℝ) 1) ∧
    IntegrableOn (pairError n d t l r s) (Ioo (-1:ℝ) 1) ∧
    IntegrableOn (trace n d t l r) (Ioo (-1:ℝ) 1) := by
  obtain ⟨hi,_,hj,hk⟩ := parts (by linarith : 4 < (n:ℝ)) z.sign d t P l r s
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1:ℝ)) (b := 1)))
  exact ⟨hi,hj,hk⟩

theorem diagonal_sum (m : Mesh t h) :
    m.sum n d (diagCell n d t a P l r) ≤ J n d t h a P l r := by
  have ht : -1 ≤ t := by linarith [z.start]
  exact mesh_lower hn m z.scale ht z.stop.le
    (scaled_integrable hn ht z.stop.le (pieces hn z 0).1)
    _ (fun _ _ hy hb _ hx => diag_lower hn z hy hb hx)

theorem cost_sum (m : Mesh (-1) h) (hs : s ∈ Ioo (0:ℝ) 1) :
    cost n d t l r s ≤ m.sum n d (costCell n l r t) := by
  rw [cost_eq z.level z.left z.right z.stop.le]
  exact mesh_upper hn m z.scale le_rfl z.stop.le
    (scaled_integrable hn le_rfl z.stop.le (pieces hn z s).2.1)
    _ (fun _ _ hy hb _ hx => cost_upper hn z hs hy hb hx)

theorem projected_sum (m : Mesh (-1) 1) :
    projected n d t l r ≤ m.sum n d (traceCell n l r t) :=
  mesh_upper hn m z.scale le_rfl le_rfl
    (scaled_integrable hn le_rfl le_rfl (pieces hn z 0).2.2)
    _ (fun _ _ hy hb _ hx => trace_upper hn z hy hb hx)

def secondCap (n : ℕ) (x : ℝ) := (cap n x + x*(1-x^2)*pdf n x)/n

def clipValue (n : ℕ) (d t h : ℝ) :=
  (1/d-1)*(cap n t-cap n h) - (secondCap n t-secondCap n h)/d

theorem clip_value : clip n d t h = clipValue n d t h := by
  rw [clip_eq (large hn) z.start z.clip z.stop]
  simp only [clipValue,secondCap,second,cap_eq (large hn),pdf_eq (large hn)]

/-- Dimension-independent format for finite and unbounded ranges. The
two cost meshes need not coincide with the positive diagonal mesh. -/
structure Check (n : ℕ) (d t h a P l r R penalty : ℝ) where
  diagonalMesh : Mesh t h
  costMesh : Mesh (-1) h
  traceMesh : Mesh (-1) 1
  Jf : ℝ
  Lc : ℝ
  Cf : ℝ
  Tf : ℝ
  benefit : Jf*cap n t ≤ diagonalMesh.sum n d (diagCell n d t a P l r)
  clipping : cap n t + n*clipValue n d t h ≤ Lc*cap n t
  pair : n*costMesh.sum n d (costCell n l r t) ≤ Cf*cap n t
  trace : n*traceMesh.sum n d (traceCell n l r t) - (n-1:ℝ)*cap n t ≤ Tf*cap n t
  balance : (1+a)*n*R ≤ n*Jf - ((1-P)*Tf+Cf+a*Lc)
  price : 1-P+a ≤ (1+a)*penalty

variable {R penalty : ℝ}

theorem Check.intensity (c : Check n d t h a P l r R penalty) (hs : s ∈ Ioo (0:ℝ) 1) :
    SignedIntensity.Test n d t h a P l r s R penalty := by
  have hj := c.benefit.trans (diagonal_sum hn z c.diagonalMesh)
  have hl := c.clipping
  have hc := (mul_le_mul_of_nonneg_left (cost_sum hn z c.costMesh hs) (Nat.cast_nonneg n)).trans c.pair
  have ht := (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (projected_sum hn z c.traceMesh) (Nat.cast_nonneg n))
      (((n:ℝ)-1)*cap n t)).trans c.trace
  have hq := cap_nonneg (large hn) t
  rw [cap_eq (large hn)] at hj hl hc ht hq
  rw [← clip_value hn z] at hl
  exact of_budgets z.sign z.prob.2.le hq hj hl hc ht c.balance c.price

def Check.frame (c : Check n d t h a P l r R penalty) (hn : 6 < (n:ℝ))
    (z : Parameters d t h a P l r) : SignedFrame.Test n d t R penalty :=
  ⟨a,P,h,l,r,z.sign,z.prob,z.clip,z.stop.le,z.circle,z.left,z.right,z.level,
    fun _ hs _ => c.intensity hn z hs⟩

end SphericalCovering.SignedIntensityBounds

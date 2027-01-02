module

public import ExteriorDiagonal
public import AxisPolynomial
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-! Wallis enclosures for the two initial values of (C14).  Instead of a
Stirling remainder, check the sign of the step-two defect of each squared
polynomial bound; the normalization at infinity follows by squeezing the
Wallis integrals. -/
namespace SphericalCovering.AngularLoss.Exterior.C14
open Real MeasureTheory Set Filter Topology Diagonal AxisPolynomial

variable {n m k : ℕ}

noncomputable def W (k : ℕ) := ∫ x in (0:ℝ)..π/2, cos x ^ k

private lemma W_pos (k : ℕ) : 0 < W k := EulerSine.integral_cos_pow_pos k

private lemma W_le (k : ℕ) : W (k+1) ≤ W k := by
  rw [W,W,EulerSine.integral_cos_pow_eq,EulerSine.integral_cos_pow_eq]
  exact mul_le_mul_of_nonneg_left (integral_sin_pow_succ_le k) (by norm_num)

private lemma W_step (k : ℕ) : W (k+2) = ((k:ℝ)+1)/(k+2)*W k := by
  rw [W,W,integral_cos_pow]
  simp [pow_succ]

private lemma W_product (k : ℕ) : ((k:ℝ)+1)*W k*W (k+1) = π/2 := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [W_step,Nat.cast_succ,← ih]
    field_simp
    ring

private lemma atan_image : arctan '' Ioi (0:ℝ) = Ioo 0 (π/2) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨arctan_pos.mpr hx, arctan_lt_pi_div_two x⟩
  intro ht
  have he := arctan_tan ((neg_lt_zero.mpr pi_div_two_pos).trans ht.1) ht.2
  exact ⟨tan t,arctan_pos.mp (he.symm ▸ ht.1),he⟩

/-- Wallis form of both unnormalized ray masses, with `k = n+m-2`. -/
theorem wallis (hn : 0 < (n:ℝ)) (hk : n+m = k+2) :
    moment n 0 m 0 = √n * W k := by
  have hi := integral_image_eq_integral_deriv_smul_of_monotoneOn (s := Ioi (0:ℝ))
    measurableSet_Ioi (fun x _ => (hasDerivAt_arctan' x).hasDerivWithinAt)
    (fun _ _ _ _ h => tanOrderIso.symm.monotone h) (fun x => cos x ^ k)
  rw [atan_image,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le pi_div_two_pos.le] at hi
  have hs := integral_comp_mul_left_Ioi'
    (fun y => y^0 * angularZ n 0 y ^ m * angularKernel n 0 y) 0 (sqrt_pos.mpr hn)
  rw [mul_zero,smul_eq_mul] at hs
  rw [moment,← hs,W,hi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : 0 < 1+x^2 := by positivity
  have he : (1+x^2)^(-(n:ℝ)/2) = (√(1+x^2))⁻¹ ^ n := by
    rw [sqrt_eq_rpow,← Real.rpow_neg hx.le,← Real.rpow_mul_natCast hx.le]
    congr 1
    ring
  simp only [pow_zero,one_mul,angularZ,angularKernel,mul_zero,zero_mul,zero_add,
    mul_pow,sq_sqrt hn.le,mul_div_cancel_left₀ _ hn.ne',he,smul_eq_mul,cos_arctan,one_div]
  rw [mul_comm,← pow_add,hk,pow_add,inv_pow _ 2,sq_sqrt hx.le,mul_comm]

/-- Exact initial-value product used by the moment recurrence. -/
theorem initial_product (hn : (2:ℝ) ≤ n) :
    (1-1/(n:ℝ))*moment n 0 0 0 * moment n 0 1 0 = π/2 := by
  have hnat : 2 ≤ n := by exact_mod_cast hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  have h : 0 < ((j+2:ℕ):ℝ) := by positivity
  rw [wallis h (k := j) (by omega),wallis h (k := j+1) (by omega),← W_product j]
  rw [show (1-1/((j+2:ℕ):ℝ))*(√((j+2:ℕ):ℝ)*W j)*(√((j+2:ℕ):ℝ)*W (j+1)) =
    (1-1/((j+2:ℕ):ℝ))*(√((j+2:ℕ):ℝ))^2*W j*W (j+1) by ring,sq_sqrt h.le]
  push_cast
  field_simp
  ring

/-! The degree-19 polynomials are in ascending order, omitting the common
constant coefficient. Their common denominator is `2^54`. -/
def den : ℤ := 18014398509481984

def coeff₀ : List ℤ :=
  [13510798882111488,14073748835532800,14777436277309440,14592718323843072,
   13715308044877824,13954176946012160,16656570368655360,15938286480523264,
   520748141641728,4526958276771840,145461821099212800,109360091910635520,
   -1777881571240181760,-1298433480172339200,33527453994007142400,
   24722664157672145280,-822508548069051375840,-608939994774316390900,
   25666434874389019071075]

def coeff₁ : List ℤ :=
  [4503599627370496,562949953421312,-703687441776640,-184717953466368,
   877410278965248,238868901134336,-2702393422643200,-718283888132096,
   15417538338881536,4006210135130112,-140934862822440960,-36101729188577280,
   1887241663150817280,479448091067842560,-34825887474179481600,
   -8804789836334997120,847231212226723521120,213568553294734984940,
   -26275374869163335461975]

noncomputable def approx (p : List ℤ) (t : ℝ) :=
  √(π/2) * (1 + t * P.row t p / (den:ℝ))

noncomputable def base₀ := approx coeff₀
noncomputable def base₁ := approx coeff₁

private noncomputable def massSq (m j : ℕ) := ((j:ℝ)+2)*W (j+m)^2

private lemma massSq_pos (m j : ℕ) : 0 < massSq m j :=
  mul_pos (by positivity) (pow_pos (W_pos _) _)

private lemma massSq_limit (m : ℕ) : Tendsto (massSq m) atTop (𝓝 (π/2)) := by
  let u (j : ℕ) := ((j+m:ℕ):ℝ)+1
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    simp only [u,Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let a (j : ℕ) := (1 + (1-(m:ℝ))/u j)*(π/2)
  have ha : Tendsto a atTop (𝓝 (π/2)) := by
    have hv : Tendsto (fun j => (1-(m:ℝ))/u j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hu
    simpa only [add_zero,one_mul] using (hv.const_add 1).mul_const (π/2)
  have hb : Tendsto (fun j => a j * (1+1/u j)) atTop (𝓝 (π/2)) := by
    have hv : Tendsto (fun j => 1/u j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hu
    simpa only [add_zero,mul_one] using ha.mul (hv.const_add 1)
  have he (j : ℕ) : a j = ((j:ℝ)+2)*W (j+m)*W (j+m+1) := by
    unfold a u
    rw [← W_product (j+m),Nat.cast_add]
    field_simp
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
  · intro j
    rw [he,massSq,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (W_le _) (mul_nonneg (by positivity) (W_pos _).le)
  intro j
  have h : W (j+m) ≤ W (j+m+1)*(1+1/u j) := by
    refine le_trans (b := W (j+m+2)*(1+1/u j)) ?_
      (mul_le_mul_of_nonneg_right (W_le _) (by unfold u; positivity))
    rw [W_step]
    unfold u
    apply le_of_eq
    field_simp
    ring
  change massSq m j ≤ a j * (1+1/u j)
  rw [he,massSq,pow_two,← mul_assoc,mul_assoc _ (W (j+m+1))]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity) (W_pos _).le)

private noncomputable def trial (p : List ℤ) (s : ℤ) (t : ℝ) :=
  1 + t * P.row t p / (den:ℝ) + s*50000*t^19

private lemma trial_continuous (p : List ℤ) (s : ℤ) : Continuous (trial p s) := by
  have hr : Continuous (fun t => P.row t p) := by
    unfold P.row
    induction p with
    | nil => simp only [Dense.eval]; fun_prop
    | cons _ _ ih => simp only [Dense.eval]; fun_prop
  unfold trial
  fun_prop

private noncomputable def ratio (m : ℕ) (p : List ℤ) (s : ℤ) (j : ℕ) :=
  s * trial p s (1/((j:ℝ)+2)) ^ 2 / massSq m j

private lemma ratio_limit (m : ℕ) (p : List ℤ) (s : ℤ) :
    Tendsto (ratio m p s) atTop (𝓝 ((s:ℝ)/(π/2))) := by
  have hu : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
      (fun j => by linarith) tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun j : ℕ => trial p s (1/((j:ℝ)+2))) atTop (𝓝 1) := by
    have hz : trial p s 0 = 1 := by simp [trial]
    simpa only [hz,Function.comp_def] using (trial_continuous p s).continuousAt.tendsto.comp hu
  simpa only [one_pow,mul_one] using!
    ((ht.pow 2).const_mul (s:ℝ)).div (massSq_limit m) pi_div_two_pos.ne'

namespace Check
open AxisPolynomial.P

private def powRow (x : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | d+1 => mulRow x (powRow x d)

private def hom (x : List ℤ) (p : List ℤ) :=
  p.foldl (fun a b => addRow (mulRow x a) [b]) [den]

private def endpoint (x : List ℤ) (p : List ℤ) (s : ℤ) :=
  addRow (hom x p) [s*50000*den]

private def good (p : List ℤ) := p.all (fun a => decide (0 ≤ a))

private def part (a b c : List ℤ) :=
  mulRow (mulRow a a) (mulRow (powRow b 39) (mulRow c c))

private def test (m : ℕ) (p : List ℤ) (s : ℤ) : Bool :=
  let a := endpoint [41,1] p s
  let b := endpoint [43,1] p s
  let u := part a [43,1] [40+m,1]
  let v := part b [41,1] [41+m,1]
  good a && good (mulRow [s] (addRow u (negRow v)))

set_option maxHeartbeats 4000000 in
private lemma tests₀ : test 0 coeff₀ (-1) = true ∧ test 0 coeff₀ 1 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma tests₁ : test 1 coeff₁ (-1) = true ∧ test 1 coeff₁ 1 = true := by decide +kernel

private lemma row_single (x : ℝ) (a : ℤ) : row x [a] = a := by simp [row,Dense.eval]

private lemma row_pow (x : ℝ) (a : List ℤ) (d : ℕ) : row x (powRow a d) = row x a ^ d := by
  induction d with
  | zero => simp [powRow,row_single]
  | succ d ih => rw [powRow,row_mul,ih,pow_succ']

private lemma row_hom_aux (x : ℝ) (a q p : List ℤ) (ha : 0 < row x a) :
    row x (p.foldl (fun r b => addRow (mulRow a r) [b]) q) =
    row x a ^ p.length * (row x q + (1/row x a)*row (1/row x a) p) := by
  induction p generalizing q with
  | nil => simp [row,Dense.eval]
  | cons b p ih =>
    rw [List.foldl_cons,ih,row_add,row_mul,row_single,List.length_cons,pow_succ]
    rw [show row (1/row x a) (b::p) = b + (1/row x a)*row (1/row x a) p by rfl]
    field_simp
    ring

private lemma row_endpoint (x : ℝ) (a p : List ℤ) (s : ℤ) (hp : p.length = 19)
    (ha : 0 < row x a) :
    row x (endpoint a p s) = (den:ℝ)*row x a^19*trial p s (1/row x a) := by
  rw [endpoint,row_add,hom,row_hom_aux x a _ _ ha,hp,row_single,row_single,trial]
  push_cast
  have hd : (den:ℝ) ≠ 0 := by norm_num [den]
  field_simp

private lemma good_nonneg (x : ℝ) (hx : 0 ≤ x) (p : List ℤ) (hp : good p = true) :
    0 ≤ row x p :=
  Dense.positive (ok := fun z : ℤ => decide (0 ≤ z))
    (f := fun z : ℤ => (z:ℝ)) (fun z hz => by exact_mod_cast (of_decide_eq_true hz : 0 ≤ z)) hx p hp

private lemma row_part (x : ℝ) (a b c : List ℤ) :
    row x (part a b c) = row x a^2 * (row x b^39 * row x c^2) := by
  simp only [part,row_mul,row_pow,pow_two]

private lemma row_linear (x : ℝ) (a : ℤ) : row x [a,1] = a+x := by
  simp [row,Dense.eval]

private lemma reduce (d x y a b c e s : ℝ) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y)
    (h : 0 ≤ s * ((d*x^19*a)^2*(y^39*c^2) - (d*y^19*b)^2*(x^39*e^2))) :
    0 ≤ s*(a^2*y*c^2 - b^2*x*e^2) := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < d^2*x^38*y^38 by positivity)
  convert h using 1
  ring

private lemma step {p : List ℤ} {s : ℤ} (hp : p.length = 19) (ht : test m p s = true)
    {x : ℝ} (hx : 41 ≤ x) :
    0 ≤ trial p s (1/x) ∧
    0 ≤ s * (trial p s (1/x)^2*(x+2)*(x+m-1)^2 - trial p s (1/(x+2))^2*x*(x+m)^2) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  have ha' := good_nonneg _ (sub_nonneg.mpr hx) _ ha
  have hb' := good_nonneg _ (sub_nonneg.mpr hx) _ hb
  have hd : (0:ℝ) < den := by norm_num [den]
  have hx₁ : row (x-41) [41,1] = x := by rw [row_linear]; push_cast; ring
  have hx₂ : row (x-41) [43,1] = x+2 := by rw [row_linear]; push_cast; ring
  have hx₃ : row (x-41) [40+m,1] = x+m-1 := by rw [row_linear]; push_cast; ring
  have hx₄ : row (x-41) [41+m,1] = x+m := by rw [row_linear]; push_cast; ring
  have h₁ := row_endpoint (x-41) [41,1] p s hp (by rw [hx₁]; linarith)
  have h₂ := row_endpoint (x-41) [43,1] p s hp (by rw [hx₂]; linarith)
  rw [h₁,hx₁] at ha'
  rw [row_mul,row_single,row_add,row_neg,row_part,row_part,h₁,h₂,hx₁,hx₂,hx₃,hx₄,
    ← sub_eq_add_neg] at hb'
  have hxp : 0 < x := by linarith
  exact ⟨nonneg_of_mul_nonneg_right ha' (by positivity),
    reduce _ _ _ _ _ _ _ _ hd hxp (by positivity) hb'⟩

private lemma ratio_step {p : List ℤ} {s : ℤ} (hp : p.length = 19) (ht : test m p s = true)
    {j : ℕ} (hj : 41 ≤ (j:ℝ)+2) : ratio m p s (j+2) ≤ ratio m p s j := by
  have h := (step hp ht hj).2
  have hw := W_pos (j+m)
  rw [ratio,ratio,div_le_div_iff₀ (massSq_pos _ _) (massSq_pos _ _),massSq,massSq,
    show j+2+m = j+m+2 by omega,W_step]
  push_cast
  field_simp
  linarith only [h]

private lemma comparison {p : List ℤ} {s : ℤ} (hp : p.length = 19) (ht : test m p s = true)
    {j : ℕ} (hj : 41 ≤ (j:ℝ)+2) :
    (s:ℝ)*massSq m j ≤ s * trial p s (1/((j:ℝ)+2))^2 * (π/2) := by
  have hu : Tendsto (fun i : ℕ => j+2*i) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by change i ≤ j+2*i; omega) tendsto_id
  apply (div_le_div_iff₀ pi_div_two_pos (massSq_pos _ _)).mp
  apply le_of_tendsto' ((ratio_limit m p s).comp hu)
  intro i
  change ratio m p s (j+2*i) ≤ ratio m p s j
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (ratio_step hp ht (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])).trans ih

private lemma bounds {p : List ℤ} (hp : p.length = 19)
    (ht : test m p (-1) = true ∧ test m p 1 = true) (hn : 41 ≤ (n:ℝ)) :
    √(π/2) * trial p (-1) (1/(n:ℝ)) ≤ moment n 0 m 0 ∧
    moment n 0 m 0 ≤ √(π/2) * trial p 1 (1/(n:ℝ)) := by
  have hnat : 41 ≤ n := by exact_mod_cast hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  have h := wallis (m := m) (k := j+m) (by linarith : 0 < ((j+2:ℕ):ℝ)) (by omega)
  rw [h]
  push_cast at hn ⊢
  have h₁ := comparison hp ht.1 hn
  have h₂ := comparison hp ht.2 hn
  have hw := W_pos (j+m)
  have ht' := (step hp ht.2 hn).1
  norm_num only [Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,massSq] at h₁ h₂
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt pi_div_two_pos.le,sq_sqrt (by positivity)]
    linarith only [h₁]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt pi_div_two_pos.le,sq_sqrt (by positivity)]
  linarith only [h₂]

private lemma error {p : List ℤ} (hp : p.length = 19)
    (ht : test m p (-1) = true ∧ test m p 1 = true) (hn : 41 ≤ (n:ℝ)) :
    |moment n 0 m 0 - approx p (1/(n:ℝ))| ≤ 1/10^24 := by
  obtain ⟨hl,hu⟩ := bounds hp ht hn
  have hπ : √(π/2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_lt_four]⟩
  have hx : 1/(n:ℝ) ≤ 1/41 := one_div_le_one_div_of_le (by norm_num) hn
  have he : √(π/2) * (50000*(1/(n:ℝ))^19) ≤ 1/10^24 := by
    exact (mul_le_mul hπ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hx 19) (by norm_num)) (by positivity)
      (by norm_num)).trans (by norm_num)
  simp only [trial,Int.cast_neg,Int.cast_one] at hl hu
  rw [abs_le,approx]
  constructor <;> linarith only [hl,hu,he]

end Check

theorem error₀ (hn : (41:ℝ) ≤ n) : |moment n 0 0 0 - base₀ (1/n)| ≤ 1/10^24 :=
  Check.error (by decide) Check.tests₀ hn

theorem error₁ (hn : (41:ℝ) ≤ n) : |moment n 0 1 0 - base₁ (1/n)| ≤ 1/10^24 :=
  Check.error (by decide) Check.tests₁ hn

end SphericalCovering.AngularLoss.Exterior.C14

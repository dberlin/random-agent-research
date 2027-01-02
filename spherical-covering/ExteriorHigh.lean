module

public import ChartDirichlet
public import AngularCone
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! The finite exterior interval `1-K/n ≤ s_L(n)`. These are the two
simplex integrals at half a right angle, not the large-K comparison
which assumes `5*K ≤ n`. All weights below are the normalized uniform
simplex law of `ChartGaussian.Dirichlet`. -/

noncomputable section
namespace SphericalCovering.ExteriorHigh
open Module MeasureTheory Real Finset ChartGaussian ChartGaussian.Dirichlet
open AngularLoss (insertAt insertAt_self insertAt_other)
open scoped RealInnerProductSpace Classical

variable {n d : ℕ} {K r : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cut in the finite table is a lower bound on `K/n`, not on `s`. -/
def upper (n : ℕ) : ℝ :=
  if n < 50 then 0.620 else if n < 60 then 0.630 else if n < 80 then 0.640 else
  if n < 100 then 0.650 else if n < 150 then 0.660 else if n < 200 then 0.675 else
  if n < 300 then 0.690 else 0.700

theorem upper_iff (hn : 41 ≤ n) :
    1-K/n ≤ upper n ↔ (exteriorCut n : ℝ)*n ≤ 1000*K := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [sub_le_comm,le_div_iff₀ hp]
  unfold upper exteriorCut
  split_ifs <;> norm_num <;> constructor <;> intro h <;> linarith

private structure Quad (Q : Vec n → ℝ) : Prop where
  pos : ∀ x ≠ 0, 0 < Q x
  smul : ∀ (t : ℝ) x, Q (t • x) = Q x * t^2
  int : Integrable (density Q)

private lemma quadBasis [FiniteDimensional ℝ E] (b : Basis (Fin n) ℝ E) :
    Quad (basisForm b) := by
  refine ⟨fun x hx => pow_pos (norm_pos_iff.mpr ?_) 2,?_,basis_integrable b⟩
  · exact b.equivFun.symm.injective.ne (by simpa using hx) |>.trans_eq (map_zero _)
  intro t x
  rw [basisForm, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  rfl

private lemma quadRegular (hn : 1 < n) (hk : 1 ≤ K) (hu : K < n) : Quad (regularForm n K) := by
  refine ⟨?_,?_,regular_integrable hn (zero_lt_one.trans_le hk) hu⟩
  · obtain ⟨c,hc,h⟩ := regular_coercive hn hk hu
    intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (mul_pos hc (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩)) (h x)
  intro t x
  simp only [regularForm,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  ring

def power (n : ℕ) (x : ℝ) := x ^ (-(n:ℝ)/2)

def scale (n : ℕ) := radial n 1 / (n-1).factorial

private lemma scale_pos (hn : 0 < n) : 0 < scale n :=
  div_pos (radial_pos hn one_pos) (by positivity)

private lemma cone (hn : 0 < n) {Q : Vec n → ℝ}
    (hp : ∀ x ≠ 0, 0 < Q x) (hs : ∀ (t : ℝ) x, Q (t • x) = Q x * t^2)
    (hi : IntegrableOn (density Q) (positiveCone n)) :
    (∫ x in positiveCone n, density Q x) = scale n * uniform (fun z => power n (Q z)) := by
  rw [disintegrate hn hi,uniform,scale,← mul_assoc,div_mul_cancel₀ _ (by positivity),← angular_mul]
  apply angular_congr hn
  intro z hz
  have h := hp z (by rintro rfl; simp [total] at hz)
  have hr := radial_mul hn one_pos h
  rw [one_mul] at hr
  simpa only [radial,density,power,hs,neg_mul] using hr

/-- The factor from integrating the unbounded coordinate in a link. -/
def line := ∫ t : ℝ, exp (-t^2 / 2)

private lemma line_pos : 0 < line := by
  have he : line = ∫ t : ℝ, exp (-(1/2)*t^2) := by
    unfold line
    congr 1; funext t; congr 1; ring
  rw [he, integral_gaussian]
  positivity

private lemma link (hd : 0 < d) {Q : Vec (d+1) → ℝ} (hq : Quad Q) (i : Fin (d+1))
    {R Z : Vec d → ℝ} (hs : ∀ (u : ℝ) z, Z (u • z) = Z z * u^2)
    (he : ∀ t z, Q (insertAt i t z) = (t+R z)^2 + Z z) :
    (∫ x in freedCone i, density Q x) = line * scale d * uniform (fun z => power d (Z z)) := by
  let f := (freedCone i).indicator (density Q)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hi : Integrable f := hq.int.indicator (open_freedCone i).measurableSet
  have hm : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hc := (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hf (z : Vec d) : (∫ t, f (e (t,z))) = line * (positiveCone d).indicator (density Z) z := by
    have hz (t : ℝ) : insertAt i t z ∈ freedCone i ↔ z ∈ positiveCone d := by
      constructor
      · intro h j
        simpa using h (i.succAbove j) (Fin.succAbove_ne _ _)
      intro h j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using h k
    change (∫ t, f (insertAt i t z)) = _
    by_cases h : z ∈ positiveCone d
    · simp only [f,Set.indicator_of_mem ((hz _).mpr h),Set.indicator_of_mem h]
      have ht (t : ℝ) : density Q (insertAt i t z) = exp (-(t+R z)^2 / 2) * density Z z := by
        rw [density,he,density,← exp_add]; congr 1;ring
      simp only [ht,integral_mul_const]
      exact congrArg (· * density Z z) (integral_add_right_eq_self (fun t => exp (-t^2/2)) (R z))
    simp only [f,Set.indicator_of_notMem (mt (hz _).mp h),Set.indicator_of_notMem h,
      integral_zero,mul_zero]
  have hp (z : Vec d) (hz : z ≠ 0) : 0 < Z z := by
    have h := hq.pos (insertAt i (-R z) z) (by
      intro heq;apply hz;funext j;simpa using congrFun heq (i.succAbove j))
    simpa [he] using h
  have hr : Integrable (fun z => line * (positiveCone d).indicator (density Z) z) := by
    simp_rw [← hf]; exact hc.integral_prod_right
  have hz : IntegrableOn (density Z) (positiveCone d) := by
    rw [← integrable_indicator_iff open_positiveCone.measurableSet]
    simpa only [← mul_assoc,inv_mul_cancel₀ line_pos.ne',one_mul] using hr.const_mul line⁻¹
  rw [← integral_indicator (open_freedCone i).measurableSet]
  change (∫ x, f x) = _
  rw [← hm.integral_comp' f,integral_prod_symm (fun y => f (e y)) hc]
  change (∫ z, ∫ t, f (e (t,z))) = _
  simp_rw [hf]
  rw [integral_const_mul,integral_indicator open_positiveCone.measurableSet,cone hd hp hs hz,mul_assoc]

/-- `insertAt i 0 z` in the original basis. -/
def face (b : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1)) (z : Vec d) :=
  b.equivFun.symm (insertAt i 0 z)

def row (b : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1)) (z : Vec d) := ⟪b i,face b i z⟫

def projected (b : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1)) (z : Vec d) :=
  ‖face b i z‖^2 - row b i z ^ 2

def a (n : ℕ) (K : ℝ) := (K-1)/(n-1:ℝ)

def regularZ (n : ℕ) (K : ℝ) (z : Vec d) :=
  (1-a n K)*(a n K + ∑ j, z j^2)

private lemma insert_sum (i : Fin (d+1)) (t : ℝ) (z : Vec d) :
    insertAt i t z = t • Pi.single i 1 + insertAt i 0 z := by
  funext j
  by_cases h : j = i
  · simp [h]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp

private lemma projected_eq {b : Basis (Fin (d+1)) ℝ E} (hb : ∀ i, ‖b i‖ = 1)
    (i : Fin (d+1)) (t : ℝ) (z : Vec d) :
    basisForm b (insertAt i t z) = (t+row b i z)^2 + projected b i z := by
  rw [basisForm,insert_sum,map_add,map_smul,Basis.equivFun_symm_apply]
  simp only [Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true]
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,hb,mul_one,sq_abs,real_inner_smul_left]
  unfold projected row face
  ring

private lemma projected_smul (b : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1)) (t : ℝ) (z : Vec d) :
    projected b i (t • z) = projected b i z * t^2 := by
  have h : insertAt i 0 (t • z) = t • insertAt i 0 z := by
    funext j;by_cases hj : j = i
    · simp [hj]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp
  unfold projected row face
  rw [h,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right]
  ring

private lemma link_regular (hd : 0 < d) (hk : 1 ≤ K) (hu : K < (d+1:ℕ)) (i : Fin (d+1)) :
    (∫ x in freedCone i, density (regularForm (d+1) K) x) =
      line * scale d * uniform (fun z : Vec d => power d (regularZ (d+1) K z)) := by
  let A := a (d+1) K
  let Z := fun z : Vec d => (1-A)*(A*(total z)^2 + ∑ j, z j^2)
  have hs (u : ℝ) (z : Vec d) : Z (u • z) = Z z * u^2 := by
    simp only [Z,total_smul,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum];ring
  have he (t : ℝ) (z : Vec d) :
      regularForm (d+1) K (insertAt i t z) = (t + A*total z)^2 + Z z := by
    unfold regularForm
    rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_succAbove (insertAt i t z) i]
    simp only [insertAt_self,insertAt_other,Z,A,a,total]
    ring
  rw [link hd (quadRegular (by omega) hk hu) i (R := fun z => A*total z) hs he]
  unfold uniform
  rw [angular_congr hd (G := fun z => power d (regularZ (d+1) K z))
    (F := fun z => power d (Z z)) (fun z hz => by simp [Z,A,regularZ,hz])]

variable (b : Basis (Fin n) ℝ E)

/-- Excess off-diagonal mean, with the same convention as (L1). -/
def Q (K : ℝ) := (parameter b-K)/(n-1:ℝ)
def err (i : Fin n) := ((∑ j, ⟪b i,b j⟫) - parameter b)/(n-1:ℝ)
def σ := √((∑ i, ∑ j, Y b (parameter b) i j ^ 2) / ((n:ℝ)*(n-1)))
def ρ := √((∑ i, err b i ^ 2) / (n:ℝ))
def s (n : ℕ) (K : ℝ) := 1-K/n
def D (n : ℕ) := ((n:ℝ)-1)/n

private lemma gram_sum (i : Fin n) :
    ⟪b i,b.equivFun.symm (fun _ => 1)⟫ = ∑ j, ⟪b i,b j⟫ := by
  simp [Basis.equivFun_symm_apply,inner_sum]

private lemma err_sum (hn : 1 < n) : ∑ i, err b i = 0 := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [err,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    parameter,mul_div_cancel_left₀ _ h.ne']
  rw [basisForm,Basis.equivFun_symm_apply,siteGram_sum]
  simp

lemma row_sq (hn : 1 < n) (hs : SignedCondition b r) (hk : K = capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (i : Fin n) :
    (Q b K + err b i)^2 ≤ s n K * Q b K / D n := by
  have h₁ : (1:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hd : (0:ℝ) < n-1 := by linarith
  have hl : K/n = cos r^2 := by rw [hk,capParameter,mul_div_cancel_left₀ _ hp.ne']
  have hr : 0 < s n K := by
    have := parameter_bounds b hn hb hs
    exact sub_pos.mpr ((div_lt_one hp).mpr (hk.trans_le this.1 |>.trans_lt this.2))
  let R := ∑ j, ⟪b i,b j⟫
  have hv (t : ℝ) : 0 ≤ s n K * t^2 + 2*(R-K)*t + (n:ℝ)*(parameter b-K) := by
    have h := hs (t • Pi.single i 1 + (fun _ => 1))
    rw [basisForm,map_add,map_smul,Basis.equivFun_symm_apply] at h
    simp only [Pi.single_apply,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,ite_true,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum] at h
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,hb,mul_one,sq_abs,real_inner_smul_left,gram_sum,
      ← hl] at h
    unfold s R parameter basisForm
    field_simp at h ⊢
    linarith only [h]
  have h := hv ((K-R)/s n K)
  field_simp at h
  unfold Q err D
  field_simp
  unfold R at h
  linarith only [h]

/-- Row variance control uses the signed condition, not a spectral
assumption on the deformation. In particular `Q=0` forces `ρ=0`. -/
theorem row_bound (hn : 1 < n) (hs : SignedCondition b r) (hk : K = capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) : ρ b ^ 2 ≤ s n K / D n * Q b K := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := sum_le_sum (s := univ) fun i _ => row_sq b hn hs hk hb i
  simp only [add_sq,sum_add_distrib,← mul_sum,err_sum b hn,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_zero,add_zero] at h
  rw [ρ,sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le),div_le_iff₀ hp]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,mul_nonneg hp.le (sq_nonneg (Q b K))]

private lemma zero (hn : 1 < n) (hq : Q b K = 0) (hz : σ b = 0) : RegularChamber b K := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hp : 0 < (n:ℝ) := by linarith
  have h : parameter b = K := sub_eq_zero.mp
    ((div_eq_zero_iff.mp hq).resolve_right hd.ne')
  rw [σ,Real.sqrt_eq_zero (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mul_pos hp hd).le)] at hz
  have h₁ := (div_eq_zero_iff.mp hz).resolve_right (mul_pos hp hd).ne'
  rw [← h,← epsilon_zero_iff,epsilon,h₁,zero_div,Real.sqrt_zero]

/-- A uniform simplex majorant with nonzero integral is automatically
integrable. This permits comparison without an extension at the origin. -/
private lemma uniform_le (hn : 0 < n) {f g : Vec n → ℝ} (hg : 0 < uniform g)
    (h : ∀ z ∈ positiveCone n, total z = 1 → f z ≤ g z) : uniform f ≤ uniform g := by
  by_cases hf : uniform f = 0
  · exact hf.trans_le hg.le
  unfold uniform angular at *
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono
  · by_contra hi
    exact hf (by rw [integral_undef hi,mul_zero])
  · by_contra hi
    exact hg.ne' (by rw [integral_undef hi,mul_zero])
  intro z
  dsimp only
  split
  · next hz =>
    have hp := total_pos hn hz
    exact mul_le_mul_of_nonneg_left
      (h _ (fun i => mul_pos (inv_pos.mpr hp) (hz i)) (simplex_total hn hz)) (by positivity)
  exact le_rfl

/-- The two lower-support functions for the link. At smaller `s` use
the reciprocal square; on the extended strips use (L4). -/
inductive Trial
  | reciprocal (q : ℝ)
  | entropy (h H u : ℝ)

def Trial.shift : Trial → ℝ
  | .reciprocal _ => 0
  | .entropy _ _ u => u

/-- A one-dimensional entropy inequality; `V` ranges over the centered
conditional row. There is no Gram matrix argument. -/
def Trial.Valid (n : ℕ) (K : ℝ) : Trial → Prop
  | .reciprocal _ => True
  | .entropy h H _ => ∀ v ∈ Set.Icc (-2*s n K) (1-a n K),
      let T := (1+h*v)^2
      T*log T - T + 1 ≤ H*(h*v)^2

def Trial.poly (d : ℕ) (z₀ Y v : ℝ) : Trial → ℝ
  | .reciprocal q => 1 + ((d:ℝ)/2) * ((1+2*q*v)*Y-(q*v)^2) / z₀
  | .entropy h H u => 1 + (1+h*v)^2 * (((d:ℝ)/2)*Y/z₀ + u) - H*(h*v)^2

private lemma fenchel (x T : ℝ) (hT : 0 ≤ T) : 1+T*x-(T*log T-T+1) ≤ exp x := by
  rcases hT.eq_or_lt with he|he
  · rw [← he]; simpa using (exp_pos x).le
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-log T)) hT
  rw [exp_sub,exp_log he,mul_div_cancel₀ _ he.ne'] at h
  linarith only [h]

theorem Trial.lower {P : Trial} (hp : P.Valid n K) (hd : 2 ≤ d) {z₀ z v : ℝ}
    (hz₀ : 0 < z₀) (hz : 0 < z) (hu : z ≤ 1) (hv : v ∈ Set.Icc (-2*s n K) (1-a n K)) :
    exp (-P.shift) * (power d z₀ * P.poly d z₀ (z₀-z) v) ≤ power d z := by
  let p := (d:ℝ)/2
  have hd' : 1 ≤ p := by unfold p; linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  rw [mul_left_comm,← le_div_iff₀' (show 0 < power d z₀ from rpow_pos_of_pos hz₀ _)]
  have hr : power d z / power d z₀ = (z₀/z)^p := by
    rw [power,power,← div_rpow hz.le hz₀.le,neg_div,rpow_neg (by positivity),← inv_rpow (by positivity),
      inv_div]
  rw [hr]
  cases P with
  | reciprocal q =>
    have hs : ((1+2*q*v)*(z₀-z)-(q*v)^2)/z₀ ≤ z₀/z-1 := by
      field_simp
      linarith only [sq_nonneg (z₀-z-q*v*z),mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hu))
        (sq_nonneg (q*v))]
    rw [Trial.shift,neg_zero,exp_zero,one_mul,Trial.poly,mul_div_assoc]
    have hb := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ z₀/z-1 by linarith [div_pos hz₀ hz]) hd'
    rw [add_sub_cancel] at hb
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hs (show 0 ≤ p by linarith)) 1).trans hb
  | entropy h H u =>
    have he := hp v hv
    let T := (1+h*v)^2
    have h₁ : p*(z₀-z)/z₀ ≤ p*log (z₀/z) := by
      rw [mul_div_assoc,show log (z₀/z) = -log (z/z₀) by rw [← log_inv,inv_div]]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [sub_div,div_self hz₀.ne']
      linarith [log_le_sub_one_of_pos (div_pos hz hz₀)]
    rw [Trial.shift,Trial.poly,Real.rpow_def_of_pos (div_pos hz₀ hz),exp_neg,inv_mul_le_iff₀ (exp_pos u),
      ← exp_add,mul_comm (log _)]
    apply le_trans _ (fenchel (u+p*log (z₀/z)) T (sq_nonneg _))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1+h*v))
    dsimp only [T,p] at *
    linarith only [he,h₂]

/-- The normalized weights on a deleted face. -/
private lemma face_norm {B : Basis (Fin (d+1)) ℝ E} (hb : ∀ i, ‖B i‖ = 1)
    (i : Fin (d+1)) {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    ‖face B i z‖ ≤ 1 := by
  rw [face,Basis.equivFun_symm_apply,Fin.sum_univ_succAbove _ i]
  simp only [insertAt_self,zero_smul,zero_add,insertAt_other]
  refine (norm_sum_le _ _).trans ?_
  suffices (∑ j, ‖z j • B (i.succAbove j)‖) = total z from this.trans_le ht.le
  exact sum_congr rfl fun j _ => by rw [norm_smul,Real.norm_eq_abs,hb,mul_one,abs_of_pos (hz j)]

lemma row_bounds {B : Basis (Fin (d+1)) ℝ E} (hb : ∀ i, ‖B i‖ = 1)
    (hs : SignedCondition B r) (hk : K = capParameter (d+1) r)
    (hn : 1 < d+1) (i : Fin (d+1)) {z : Vec d} (hz : z ∈ positiveCone d) (ht : total z = 1) :
    row B i z - a (d+1) (parameter B) ∈ Set.Icc (-2*s (d+1) K) (1-a (d+1) K) ∧
      0 < projected B i z ∧ projected B i z ≤ 1 := by
  have h₁ := face_norm hb i hz ht
  have h₂ : row B i z ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hb,one_mul]; exact h₁)
  have hn' : (1:ℝ) < (d+1:ℕ) := by exact_mod_cast hn
  have hd : 0 < ((d+1:ℕ):ℝ)-1 := by linarith
  have hp : (0:ℝ) < (d+1:ℕ) := by linarith
  have hl : K/(d+1:ℕ) = cos r^2 := by rw [hk,capParameter,mul_div_cancel_left₀ _ hp.ne']
  have h := hs (insertAt i 1 z)
  rw [projected_eq hb,Fin.sum_univ_succAbove _ i,insertAt_self] at h
  simp only [insertAt_other,show ∑ j, z j = 1 from ht,projected] at h
  have hu := parameter_bounds B hn hb hs
  have hr : a (d+1) (parameter B) ≤ 1 := (div_le_one hd).mpr (by linarith [hu.2])
  have hm : a (d+1) K ≤ a (d+1) (parameter B) :=
    div_le_div_of_nonneg_right (sub_le_sub_right (hk.trans_le hu.1) _) hd.le
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  refine ⟨⟨?_,by linarith only [hm,h₂]⟩,?_,?_⟩
  · rw [s,hl]
    linarith only [hr,h,h₃]
  · have hh : insertAt i (-row B i z) z ≠ 0 := by
      intro he
      have : z = 0 := by funext k;simpa using congrFun he (i.succAbove k)
      simp [this,total] at ht
    have hx : 0 < basisForm B (insertAt i (-row B i z) z) :=
      pow_pos (norm_pos_iff.mpr (by simpa using B.equivFun.symm.injective.ne hh)) _
    simpa [projected_eq hb] using hx
  unfold projected
  linarith only [h₃,sq_nonneg (row B i z)]

def regularLink (d : ℕ) (K : ℝ) := uniform (fun z : Vec d => power d (regularZ (d+1) K z))
def regularVolume (n : ℕ) (K : ℝ) := uniform (fun z : Vec n => power n (regularForm n K z))

def linkMoment (B : Basis (Fin (d+1)) ℝ E) (K : ℝ) (P : Trial) :=
  ∑ i, uniform fun z =>
    let z₀ := regularZ (d+1) K z
    power d z₀ * P.poly d z₀ (z₀-projected B i z) (row B i z-a (d+1) (parameter B))

private lemma link_pos {Q : Vec n → ℝ} (hi : Integrable (density Q)) (i : Fin n) :
    0 < ∫ x in freedCone i, density Q x := by
  apply lt_of_lt_of_le (density_mass_pos hi)
  apply setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  exact Filter.Eventually.of_forall fun _ hx j _ => hx j

private lemma regularLink_pos (hd : 0 < d) (hk : 1 ≤ K) (hu : K < (d+1:ℕ)) :
    0 < regularLink d K := by
  have h := link_pos (regular_integrable (by omega) (zero_lt_one.trans_le hk) hu) 0
  rw [link_regular hd hk hu] at h
  exact pos_of_mul_pos_right h (mul_pos line_pos (scale_pos hd)).le

private lemma link_lower [FiniteDimensional ℝ E] {B : Basis (Fin (d+1)) ℝ E} (hd : 2 ≤ d)
    (hb : ∀ i, ‖B i‖ = 1) (hs : SignedCondition B r) (hk : K = capParameter (d+1) r)
    (hk₁ : 1 < K) (hu : K < (d+1:ℕ)) {P : Trial} (hp : P.Valid (d+1) K) :
    line * scale d * (exp (-P.shift) * linkMoment B K P) ≤
      ∑ i, ∫ x in freedCone i, density (basisForm B) x := by
  have hd₀ : 0 < d := by omega
  have hn : (1:ℝ) < (d+1:ℕ) := by exact_mod_cast (show 1 < d+1 by omega)
  have ha : 0 < a (d+1) K := div_pos (sub_pos.mpr hk₁) (sub_pos.mpr hn)
  have ha' : a (d+1) K < 1 := (div_lt_one (sub_pos.mpr hn)).mpr (by linarith)
  rw [linkMoment,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hl := link hd₀ (quadBasis B) i (projected_smul B i) (projected_eq hb i)
  have hr := link_pos (basis_integrable B) i
  rw [hl] at hr ⊢
  have hc := mul_pos line_pos (scale_pos hd₀)
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [uniform,mul_left_comm,← angular_mul]
  apply uniform_le hd₀ (pos_of_mul_pos_right hr hc.le)
  intro z hz ht
  obtain ⟨hv,hz',hu'⟩ := row_bounds hb hs hk (by omega) i hz ht
  have h₀ : 0 < regularZ (d+1) K z :=
    mul_pos (sub_pos.mpr ha') (add_pos_of_pos_of_nonneg ha (sum_nonneg fun _ _ => sq_nonneg _))
  exact Trial.lower hp hd h₀ hz' hu' hv

private lemma compare {f g f' g' : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' t) t ∧ HasDerivAt g (g' t) t)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, f' t ≤ g' t)
    (h₀ : f 0 ≤ g 0) : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ g t := by
  have hd (t) (ht : t ∈ Set.Icc (0:ℝ) 1) := (h t ht).2.sub (h t ht).1
  have hm : MonotoneOn (g-f) (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact sub_nonneg.mpr (hl x (interior_subset hx))
  intro t ht
  exact sub_nonneg.mp ((sub_nonneg.mpr h₀).trans (hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1))

private lemma chord {a b c p t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≤ 0) (ht : t ∈ Set.Icc (0:ℝ) 1) (he : c = (1-t)*a+t*b) :
    c^p ≤ (1-t)*a^p+t*b^p := by
  have h (x : ℝ) (hx : 0 < x) : c^p*(1+p*(x/c-1)) ≤ x^p := by
    rw [← le_div_iff₀' (rpow_pos_of_pos hc p),← div_rpow hx.le hc.le,
      Real.rpow_def_of_pos (div_pos hx hc)]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hx hc)) hp]
  have he' : (1-t)*(a/c-1)+t*(b/c-1) = 0 := by field_simp;linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left (h a ha) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h b hb) ht.1,congrArg (fun x => c^p*p*x) he']

/-- Volume Taylor upper support. For `p=n/2`, the two second-order
weights are `T^(-p-2)/3` and `ℓ^(-p-2)/6`. -/
def quadratic (n : ℕ) (ℓ T X : ℝ) :=
  let p := -(n:ℝ)/2
  T^p + X*p*T^(p-1) + X^2*p*(p-1)*(T^(p-2)/3 + ℓ^(p-2)/6)

theorem quadratic_upper (n : ℕ) {ℓ T X : ℝ} (hl : 0 < ℓ) (ht : ℓ ≤ T) (hx : ℓ ≤ T+X) :
    power n (T+X) ≤ quadratic n ℓ T X := by
  let p := -(n:ℝ)/2
  let a := T^(p-2)
  let b := ℓ^(p-2)
  let k := X^2*p*(p-1)
  let f := fun t : ℝ => (T+t*X)^p
  let g := fun t : ℝ => T^p + X*p*T^(p-1)*t + k*(a*t^2/2 + (b-a)*t^3/6)
  let df := fun t : ℝ => X*p*(T+t*X)^(p-1)
  let dg := fun t : ℝ => X*p*T^(p-1) + k*(a*t+(b-a)*t^2/2)
  have hp : p ≤ 0 := by unfold p;linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpp : p-2 ≤ 0 := by linarith
  have h₀ : 0 < T := hl.trans_le ht
  have h₁ : 0 < T+X := hl.trans_le hx
  have h₂ (t) (h : t ∈ Set.Icc (0:ℝ) 1) : 0 < T+t*X := by
    linarith only [hl,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left hx h.1]
  have hc : ∀ t ∈ Set.Icc (0:ℝ) 1, df t ≤ dg t := by
    refine compare (f' := fun t => k*(T+t*X)^(p-2)) (g' := fun t => k*((1-t)*a+t*b))
      ?_ ?_ (by simp [df,dg])
    · intro t h
      have he : HasDerivAt (fun u => T+u*X) X t := by
        simpa using ((hasDerivAt_id' t).mul_const X).const_add T
      constructor
      · unfold df k
        convert (he.rpow_const (p := p-1) (.inl (h₂ t h).ne')).const_mul (X*p) using 1
        rw [show p-1-1 = p-2 by ring]
        ring
      unfold dg
      convert ((((hasDerivAt_id' t).const_mul a).add
        ((((hasDerivAt_id' t).pow 2).const_mul (b-a)).div_const 2)).const_mul k).const_add
          (X*p*T^(p-1)) using 1
      simp only [Nat.cast_ofNat,mul_one];ring
    intro t h
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg X) hp) (by linarith : p-1 ≤ 0))
    apply le_trans (chord h₀ h₁ (h₂ t h) hpp h (by ring))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hl hx hpp) h.1)
  have he : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ g t := by
    refine compare ?_ hc (by simp [f,g])
    intro t h
    have hd : HasDerivAt (fun u => T+u*X) X t := by
      simpa using ((hasDerivAt_id' t).mul_const X).const_add T
    refine ⟨hd.rpow_const (.inl (h₂ t h).ne'),?_⟩
    unfold g dg
    convert (((hasDerivAt_id' t).const_mul (X*p*T^(p-1))).const_add (T^p)).add
      (((((hasDerivAt_id' t).pow 2).const_mul a).div_const 2).add
        ((((hasDerivAt_id' t).pow 3).const_mul (b-a)).div_const 6) |>.const_mul k) using 1
    simp only [Nat.cast_ofNat,mul_one];ring
  have he' := he 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f,g,one_mul,mul_one,one_pow] at he'
  refine he'.trans_eq ?_
  unfold quadratic a b k p
  ring

def volumeMoment (K : ℝ) :=
  uniform fun z =>
    let T := regularForm n (parameter b) z
    quadratic n (K/n) T (basisForm b z - T)

lemma uniform_upper (hn : 0 < n) {f g : Vec n → ℝ} (hf : 0 < uniform f)
    (hc : Continuous g) (h : ∀ z ∈ positiveCone n, total z = 1 → f z ≤ g z) :
    uniform f ≤ uniform g := by
  let W := fun (u : Vec n → ℝ) (z : Dir n) =>
    if z.val ∈ positiveCone n then (total z.val ^ n)⁻¹ * u (simplex z.val) else 0
  let μ := (volume : Measure (Vec n)).toSphere
  have hi : Integrable (W f) μ := by
    by_contra he
    exact hf.ne' (by unfold uniform angular; rw [integral_undef he,mul_zero])
  have hi₀ : Integrable (W (fun _ => 1)) μ := by
    by_contra he
    exact one_ne_zero ((uniform_one hn).symm.trans (mul_eq_zero_of_right _ (integral_undef he)))
  have hm : Measurable (W g) := by
    apply Measurable.ite (measurable_subtype_coe open_positiveCone.measurableSet) _ measurable_const
    unfold simplex total
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:Vec n)) (b := (1:Vec n))).exists_bound_of_continuousOn
    hc.continuousOn
  have hg : Integrable (W g) μ := by
    refine (hi₀.mul_const B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simp only [W]
    split
    · next hz =>
      have hp := total_pos hn hz
      have hs (i) : 0 < simplex z.val i := mul_pos (inv_pos.mpr hp) (hz i)
      have hu : simplex z.val ∈ Set.Icc (0:Vec n) 1 :=
        ⟨fun i => (hs i).le,fun i => (single_le_sum (f := simplex z.val) (fun j _ => (hs j).le)
          (mem_univ i)).trans (simplex_total hn hz).le⟩
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (total z.val ^ n)⁻¹),mul_one]
      exact mul_le_mul_of_nonneg_left (by simpa using hB _ hu) (by positivity)
    simp
  apply mul_le_mul_of_nonneg_left (integral_mono hi hg _) (by positivity)
  intro z
  simp only [W]
  split
  · next hz =>
    have hp := total_pos hn hz
    exact mul_le_mul_of_nonneg_left
      (h _ (fun i => mul_pos (inv_pos.mpr hp) (hz i)) (simplex_total hn hz)) (by positivity)
  exact le_rfl

private lemma volume_upper [FiniteDimensional ℝ E] (hn : 1 < n)
    (hs : SignedCondition b r) (hk : K = capParameter n r) (hk₁ : 1 < K)
    (hb : ∀ i, ‖b i‖ = 1) :
    (∫ x in positiveCone n, density (basisForm b) x) ≤ scale n * volumeMoment b K := by
  have hn' : 0 < n := by omega
  have hl : K/n = cos r^2 := by rw [hk,capParameter,mul_div_cancel_left₀ _ (by positivity)]
  have hx := quadBasis b
  rw [cone hn' hx.pos hx.smul hx.int.integrableOn]
  apply mul_le_mul_of_nonneg_left _ (scale_pos hn').le
  have hq := parameter_bounds b hn hb hs
  have h₀ : K ≤ parameter b := hk.trans_le hq.1
  let T := fun z : Vec n => a n (parameter b) + (1-a n (parameter b))*(∑ i, z i^2)
  have hT (z) (hz : total z = 1) : regularForm n (parameter b) z = T z := by
    simp only [regularForm,T,a,show ∑ i, z i = 1 from hz,one_pow,mul_one,add_comm]
  have hm : volumeMoment b K = uniform (fun z => quadratic n (K/n) (T z) (basisForm b z - T z)) :=
    congrArg (_ * ·) (angular_congr hn' fun z hz => by rw [hT z hz])
  rw [hm]
  have ht₀ : 0 < uniform (fun z => power n (basisForm b z)) := by
    have h := density_mass_pos hx.int
    rw [cone hn' hx.pos hx.smul hx.int.integrableOn] at h
    exact pos_of_mul_pos_right h (scale_pos hn').le
  have ht₁ : Continuous T := by unfold T;fun_prop
  have ht₂ (z) : T z ≠ 0 := by
    have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
    have ha : 0 < a n (parameter b) := div_pos (sub_pos.mpr (hk₁.trans_le h₀)) hd
    have ha' : 0 < 1-a n (parameter b) := sub_pos.mpr ((div_lt_one hd).mpr (by linarith [hq.2]))
    unfold T
    positivity
  apply uniform_upper hn' ht₀
  · have hh (u : ℝ) : Continuous (fun z => T z ^ u) := ht₁.rpow_const fun z => .inl (ht₂ z)
    have hf : Continuous (basisForm b) := b.equivFun.symm.continuous_of_finiteDimensional.norm.pow 2
    unfold quadratic
    fun_prop
  intro z _ hz
  rw [← hT z hz]
  have ht : K/n ≤ regularForm n (parameter b) z := by
    have he := regular_simplex hn (zero_lt_one.trans (hk₁.trans_le h₀)) hz 1
    rw [one_smul,one_pow,mul_one] at he
    rw [he]
    have hv := spread_nonneg hz
    have hp := shape_pos hn (zero_lt_one.trans (hk₁.trans_le h₀)) hq.2
    have hu := div_le_div_of_nonneg_right h₀ (Nat.cast_nonneg n)
    exact hu.trans (le_mul_of_one_le_right ((by positivity : 0 < K/n).le.trans hu)
      (le_add_of_nonneg_right (mul_nonneg hp.le hv)))
  have hy : K/n ≤ basisForm b z := by
    rw [hl];simpa only [show ∑ i, z i = 1 from hz,one_pow,mul_one] using hs z
  simpa only [add_sub_cancel] using quadratic_upper n (by positivity : 0 < K/n) ht
    (X := basisForm b z - regularForm n (parameter b) z) (by simpa only [add_sub_cancel] using hy)

/-- Scalar coefficients for the two regular-weighted moment estimates.
`L,Lσ,Lρ,J` bound the link polynomial, *before* the shift multiplier;
`V,Vσ,Vρ` bound the quadratic volume polynomial. -/
structure Coeff where
  P : Trial
  L : ℝ
  Lσ : ℝ
  Lρ : ℝ
  J : ℝ
  V : ℝ
  Vσ : ℝ
  Vρ : ℝ

namespace Coeff

def γ (c : Coeff) := exp (-c.P.shift)
def F (c : Coeff) := c.γ*c.Lσ-c.Vσ
def loss (c : Coeff) (n : ℕ) := c.Vρ-c.γ*c.Lρ+(c.γ*c.J)^2/(4*c.F*n)

def lower (c : Coeff) (n : ℕ) (u v : ℝ) := c.L+c.Lσ*u^2+c.Lρ*n*v^2-c.J*u*v
def upper (c : Coeff) (n : ℕ) (u v : ℝ) := c.V+c.Vσ*u^2+c.Vρ*n*v^2

/-- The undivided form of (L10); `q=0` has its own endpoint rule.
On the extended strips take `L=1-(1-g)CLy`, `Lσ=CG₁`, `Lρ=CG₂`,
`J=CJ`, `V=1-θ(1-ψ)`, `Vσ=k`, and `Vρ=2Dk`. -/
structure Pass (c : Coeff) (n : ℕ) (K q : ℝ) : Prop where
  variance : 0 < c.F
  endpoint : q = 0 → c.V ≤ c.γ*c.L
  interior : 0 < q → (n:ℝ)*q*(s n K / D n)*max 0 (c.loss n) < c.γ*c.L-c.V

private lemma arithmetic {c : Coeff} {q u v : ℝ} (hn : 0 < (n:ℝ)) (hc : c.Pass n K q)
    (hq : 0 ≤ q) (hv : v^2 ≤ s n K / D n * q) (hne : q = 0 → u ≠ 0) :
    c.upper n u v < c.γ*c.lower n u v := by
  have hf := hc.variance
  rcases hq.eq_or_lt with he|he
  · have hz : v = 0 := by rw [← he,mul_zero] at hv;exact sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg v))
    have h := mul_pos hf (sq_pos_of_ne_zero (hne he.symm))
    unfold upper lower
    rw [hz]
    unfold F at h
    linarith only [h,hc.endpoint he.symm]
  have h₁ : n*v^2*c.loss n < c.γ*c.L-c.V := by
    refine lt_of_le_of_lt ?_ (hc.interior he)
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity : 0 ≤ n*v^2)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hv hn.le] :
        n*v^2 ≤ n*q*(s n K/D n)) (le_max_left _ _))
  have h₂ : c.γ*c.J*u*v ≤ c.F*u^2 + (n:ℝ)*v^2*((c.γ*c.J)^2/(4*c.F*n)) := by
    field_simp
    linarith only [sq_nonneg (2*c.F*u-c.γ*c.J*v)]
  unfold upper lower
  unfold loss at h₁
  have heq := congrArg (fun w => w*u^2) (show c.F = c.γ*c.Lσ-c.Vσ from rfl)
  linarith only [h₁,h₂,heq]

end Coeff

/-- Two degree-at-most-four moments with symmetric reference weights.
Neither contains an inverse power of the perturbed form. -/
structure Moments (B : Basis (Fin (d+1)) ℝ E) (K : ℝ) (c : Coeff) : Prop where
  link : ((d+1:ℕ):ℝ)*regularLink d K*c.lower (d+1) (σ B) (ρ B) ≤ linkMoment B K c.P
  volume : volumeMoment B K ≤ regularVolume (d+1) K*c.upper (d+1) (σ B) (ρ B)

def Test : {m : ℕ} → Basis (Fin m) ℝ E → ℝ → Prop
  | 0, _, _ => False
  | d+1, B, K => ∃ c : Coeff, c.P.Valid (d+1) K ∧ Moments B K c ∧ c.Pass (d+1) K (Q B K)

private theorem of_moments [FiniteDimensional ℝ E] {B : Basis (Fin (d+1)) ℝ E}
    (hd : 2 ≤ d) (hs : SignedCondition B r) (hk : K = capParameter (d+1) r)
    (hk₁ : 1 < K) (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K)
    {c : Coeff} (hp : c.P.Valid (d+1) K) (hm : Moments B K c) (hc : c.Pass (d+1) K (Q B K)) :
    regularPrice (d+1) K < price (basisForm B) := by
  have hn : 1 < d+1 := by omega
  have hn₀ : 0 < d+1 := by omega
  have hd₀ : 0 < d := by omega
  have hn' : (1:ℝ) < (d+1:ℕ) := by exact_mod_cast hn
  have hn'' : (0:ℝ) < (d+1:ℕ) := by linarith
  obtain ⟨hl,hu⟩ := parameter_bounds B hn hb hs
  have hK := (hk.trans_le hl).trans_lt hu
  have hq : 0 ≤ Q B K := div_nonneg (sub_nonneg.mpr (hk.trans_le hl)) (sub_pos.mpr hn').le
  have hgap := Coeff.arithmetic hn'' hc hq (row_bound B hn hs hk hb)
    (u := σ B) (fun h he => hne (zero B hn h he))
  have hA := regularLink_pos hd₀ hk₁.le hK
  have hV := volume_upper B hn hs hk hk₁ hb
  have hL := link_lower hd hb hs hk hk₁ hK hp
  have hR := quadRegular hn hk₁.le hK
  have hR₀ := cone hn₀ hR.pos hR.smul hR.int.integrableOn
  have hRp := density_mass_pos hR.int
  have hBp := density_mass_pos (basis_integrable B)
  have hLp := mul_pos line_pos (scale_pos hd₀)
  let a₀ := line * scale d * (((d+1:ℕ):ℝ)*regularLink d K)
  have ha₀ : 0 < a₀ := mul_pos hLp (mul_pos hn'' hA)
  have h₁ : a₀*(c.γ*c.lower (d+1) (σ B) (ρ B)) ≤ ∑ i, ∫ x in freedCone i, density (basisForm B) x := by
    refine le_trans ?_ hL
    unfold a₀ Coeff.γ
    rw [mul_assoc (line*scale d),mul_left_comm (((d+1:ℕ):ℝ)*_)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm.link
      (exp_pos _).le) hLp.le
  have h₂ : (∫ x in positiveCone (d+1), density (basisForm B) x) ≤
      (∫ x in positiveCone (d+1), density (regularForm (d+1) K) x)*c.upper (d+1) (σ B) (ρ B) := by
    rw [hR₀,mul_assoc]
    exact hV.trans (mul_le_mul_of_nonneg_left hm.volume (scale_pos hn₀).le)
  have he : (∑ i, ∫ x in freedCone i, density (regularForm (d+1) K) x) = a₀ := by
    simp only [link_regular hd₀ hk₁.le hK,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold a₀ regularLink
    ring
  rw [regularPrice,← freed_price hR.int,← freed_price (basis_integrable B),he,
    div_lt_div_iff₀ hRp hBp]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ ha₀.le) ?_
  rw [mul_left_comm,← mul_assoc]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right h₁ hRp.le)
  linarith only [mul_lt_mul_of_pos_left hgap (mul_pos ha₀ hRp)]

/-- The link and volume comparison is valid on the entire open cap
interval; the exterior cut restricts only where a certificate is needed. -/
theorem Test.strict [FiniteDimensional ℝ E] {B : Basis (Fin n) ℝ E} (ht : Test B K)
    (hn : 3 ≤ n) (hs : SignedCondition B r) (hk : K = capParameter n r)
    (hk₁ : 1 < K) (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K) :
    regularPrice n K < price (basisForm B) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨_,hp,hm,hc⟩ := ht
    exact of_moments (by omega) hs hk hk₁ hb hne hp hm hc

namespace Localization

open AngularLoss SignedTangent
local notation "d₀" => regularD n K
local notation "a₀" => regularA n K

/-- Maximum possible regular exit argument (in scaled units). -/
def anchor (n : ℕ) (K : ℝ) := n * regularA n K / √K
def bH (n : ℕ) (K : ℝ) := √K * H n (anchor n K) - K
def bZero (n : ℕ) (K : ℝ) := max 0 (K*(1 - √K * L n (anchor n K)))
def bPlus (n : ℕ) (K : ℝ) :=
  K*slope n (anchor n K)*(√K/priceSlope n (anchor n K))/exp 1

/-- (L2) before solving the two quadratics. The exact tangent constants
avoid any additional numerical inputs concerning the one-dimensional law. -/
def Window (n : ℕ) (K q : ℝ) : Prop :=
  let M := ((n:ℝ)-1)*√(s n K*q/D n)/K
  ((n:ℝ)-1)*q ≤ max (bH n K+bZero n K+M*(bZero n K+2*bPlus n K))
    (bH n K + 2*M*(bZero n K+bPlus n K))

private lemma anchor_band (hn : 3 < (n:ℝ)) (hk : 1 < K) (hu : K < n) :
    anchor n K ∈ band n := by
  have h₀ : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hk' := zero_lt_one.trans hk
  have ha : 0 < a₀ := div_pos (sub_pos.mpr hk) hd
  have h : anchor n K ≤ √K := by
    rw [anchor,div_le_iff₀ (sqrt_pos.mpr hk'),mul_self_sqrt hk'.le,regularA]
    field_simp
    linarith
  exact ⟨(neg_lt_zero.mpr (sqrt_pos.mpr h₀)).trans (by unfold anchor;positivity),
    h.trans_lt (sqrt_lt_sqrt hk'.le hu)⟩

private lemma regular_upper (hn : 3 < (n:ℝ)) (hk : 1 < K) (hu : K < n) :
    regularPrice n K ≤ n*tangentValue n 1 (anchor n K) := by
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hn₀ : (0:ℝ) < n := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hk' := zero_lt_one.trans hk
  have ha : 0 < a₀ := div_pos (sub_pos.mpr hk) hd
  have hd' : 0 < d₀ := div_pos (sub_pos.mpr hu) hd
  have he : d₀+(n:ℝ)*a₀ = K := by unfold regularD regularA;field_simp;ring
  have he' : d₀ = 1-a₀ := by unfold regularD regularA;field_simp;ring
  have hQ : gramQuadratic (0 : Operator (Fin n)) d₀ a₀ = regularForm n K := by
    funext w;rw [regular_quadratic,he'];rfl
  have hr := quadRegular hn' hk.le hu
  have hg : ConeTransfer.Geometry (0 : Operator (Fin n)) K :=
    ⟨hn,hk',regular_signed hd'.le (by rwa [Fintype.card_fin]),by intro u v;simp,by intro i;simp,
      by rw [hQ];exact hr.pos,by rw [hQ];exact hr.int⟩
  have ht := anchor_band hn hk hu
  have h (i : Fin n) : rayMean (regularForm n K) i ≤ tangentValue n 1 (anchor n K) := by
    have ht' := ConeTransfer.transfer hg i (ConeTransfer.Good.const (-tangentValue n 1 (anchor n K)))
      (-1) (by
        intro w hw
        rw [ConeTransfer.cond_const hg hw]
        have hx := ConeTransfer.band hg hw
        have hu' : exitX 0 d₀ a₀ K i w ≤ anchor n K := by
          rw [regular_exitX _ _ hk']
          exact mul_le_of_le_one_right (by positivity) (exitT_bounds hg.signed hk' hw.nonneg i).2
        have h₀ : (0:ℝ) ∈ band n := by simp [band,hn₀]
        have hq := (SignedTangent.order hn hx ht hu').1
        have h' := div_le_div_of_nonneg_left (mul_pos two_pos (q_pos hn₀ hm h₀)).le
          (q_pos hn₀ hm ht) hq
        simp only [tangentValue,one_mul,neg_mul,neg_div]
        exact neg_le_neg h')
    rw [hQ,ConeTransfer.mean_const hg] at ht'
    linarith
  rw [regularPrice,← rayMean_sum (show Continuous (regularForm n K) by unfold regularForm;fun_prop) hr.int]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ)
    fun i _ => h i

private lemma log_price {n t x : ℝ} (hn : 3 < n) (ht : t ∈ band n) (hx : x ∈ band n)
    (h : t ≤ x) : priceSlope n t*(H n x-H n t) ≤ log (q n (n-1) t/q n (n-1) x) := by
  let g := fun y => -log (q n (n-1) y) - priceSlope n t * H n y
  have h₀ : 0 < n := by linarith
  have hm : 2 < n-1 := by linarith
  have hb (y) (hy : y ∈ Set.Icc t x) : y ∈ band n :=
    ⟨ht.1.trans_le hy.1,hy.2.trans_lt hx.2⟩
  have hd (y) (hy : y ∈ Set.Icc t x) : HasDerivAt g
      (-(-f n (n-1) y/q n (n-1) y) - priceSlope n t * speed n y) y :=
    ((q_deriv n y hm).log (q_pos h₀ hm (hb y hy)).ne').neg.sub
      ((H_deriv hn (hb y hy)).const_mul _)
  have hg : MonotoneOn g (Set.Icc t x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' := interior_subset hy
    have hyb := hb y hy'
    have hq := q_pos h₀ hm hyb
    have hA := A_pos h₀ hm ht
    have htq := q_pos h₀ hm ht
    have h₁ := excess_mono h₀ hm ht hyb hy'.1
    have h₂ := f_pos (m := n-1) h₀ hyb
    rw [(hd y hy').deriv,speed,priceSlope]
    field_simp at h₁ ⊢
    rw [mul_zero]
    exact mul_nonneg h₂.le (by linarith only [h₁])
  have h' := hg (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  rw [log_div (q_pos h₀ hm ht).ne' (q_pos h₀ hm hx).ne']
  unfold g at h'
  linarith only [h']

/-- Signed and one-sided tangent bounds for the price of a single exit. -/
theorem scalar {x t : ℝ} (hn : 3 < (n:ℝ)) (ht : t ∈ band n) (hx : x ∈ band n) :
    let y := priceSlope n t * (H n x - H n t)
    let p := q n (n-1) t / q n (n-1) x
    y ≤ p-1 ∧ y ≤ p/exp 1 := by
  have h := tangentE hn ht hx
  rw [C_eq hn ht] at h
  refine ⟨h,?_⟩
  have hq := q_pos (by linarith) (by linarith : 2 < (n:ℝ)-1) ht
  have hq' := q_pos (by linarith) (by linarith : 2 < (n:ℝ)-1) hx
  rcases le_total t x with htx|htx
  · apply le_trans (log_price hn ht hx htx)
    generalize hp : q n (n-1) t / q n (n-1) x = p
    have h₁ := add_one_le_exp (log p-1)
    rw [sub_add_cancel,exp_sub,exp_log (hp ▸ div_pos hq hq')] at h₁
    exact h₁
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (priceSlope_pos hn ht).le
    (sub_nonpos.mpr (SignedTangent.order hn hx ht htx).2.1)) (by positivity)

private lemma centroid {U : Operator (Fin n)} {d a : ℝ}
    (hm : Signed (gram U d a) K) (hn : 0 < (n:ℝ)) (hk : 0 < K) :
    (∑ i, angularMean U d a K i) ≤ n := by
  have hl := density_law hm (gram_continuous U d a) hk (by simpa using hn) U
  have hi (i : Fin n) (_ : i ∈ univ) := angular_stat_integrable hm hn hk (continuous_apply i)
  unfold angularMean
  rw [← integral_finsetSum _ hi]
  refine le_trans (integral_mono_ae (integrable_finsetSum _ hi) (hl.finite.const_mul (n:ℝ)) ?_)
    (by rw [integral_const_mul,hl.prob,mul_one])
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:Vec n)))] with w hw
  rw [← sum_mul]
  have h₁ := (div_le_iff₀ hn).mp (angularS_bounds hm hn hk hw).2
  rw [one_mul] at h₁
  exact mul_le_mul_of_nonneg_right h₁ (hl.pos w).le

private def spreadH (n : ℕ) (K : ℝ) := √K/priceSlope n (anchor n K)
private def lever (n : ℕ) (K : ℝ) := K*slope n (anchor n K)*spreadH n K

/-- Three affine tests on the scalar exit law. The third controls the
positive part, using the logarithmic price tangent rather than Jensen. -/
private lemma supports {x : ℝ} (hn : 3 < (n:ℝ)) (hk : 0 < K) (ht : anchor n K ∈ band n)
    (hx : x ∈ band n) :
    let p := q n (n-1) (anchor n K)/q n (n-1) x
    let G := √K*H n x
    let W := K*(1-√K*L n x)
    G ≤ K+bH n K+spreadH n K*(p-1) ∧
    W ≤ bZero n K+lever n K*(p-1) ∧ W ≤ bZero n K+bPlus n K*p := by
  intro p G W
  let t := anchor n K
  let X := √K*(H n x-H n t)
  have hp := priceSlope_pos hn ht
  have hu : 0 < spreadH n K := div_pos (sqrt_pos.mpr hk) hp
  have he : X = spreadH n K*(priceSlope n t*(H n x-H n t)) := by
    unfold X t spreadH
    field_simp
  obtain ⟨ha,hb⟩ := scalar hn ht hx
  have h₁ : X ≤ spreadH n K*(p-1) := he.trans_le (mul_le_mul_of_nonneg_left ha hu.le)
  have h₂ : X ≤ spreadH n K*(p/exp 1) := he.trans_le (mul_le_mul_of_nonneg_left hb hu.le)
  have hs := mul_nonneg hk.le (slope_nonneg hn ht)
  have h₃ : W ≤ bZero n K + K*slope n t*X := by
    have hl := mul_nonneg (mul_pos hk (sqrt_pos.mpr hk)).le (tangentL hn ht hx)
    unfold bZero W X t
    linarith only [hl,le_max_right 0 (K*(1-√K * L n (anchor n K)))]
  refine ⟨?_,h₃.trans ?_,h₃.trans ?_⟩
  · unfold G bH
    unfold X t at h₁
    linarith only [h₁]
  · unfold lever t
    linarith only [mul_le_mul_of_nonneg_left h₁ hs]
  unfold bPlus
  have h₄ := mul_le_mul_of_nonneg_left h₂ hs
  unfold spreadH at h₄
  unfold t
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

private lemma estimates [FiniteDimensional ℝ E] (hn : 3 < (n:ℝ)) (hs : SignedCondition b r)
    (hk : K = capParameter n r) (hk₁ : 1 < K) (hb : ∀ i, ‖b i‖ = 1)
    (hprice : price (basisForm b) ≤ regularPrice n K) :
    ∃ μ : Vec n, (∑ i, ⟪b i,b.equivFun.symm μ⟫) ≤ n*(K+bH n K) ∧
      0 ≤ ∑ i, K*(1-μ i) ∧ (∑ i, K*(1-μ i)) ≤ n*bZero n K ∧
      (∑ i, max 0 (K*(1-μ i))) ≤ n*(bZero n K+bPlus n K) := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  obtain ⟨hl,hu⟩ := parameter_bounds b hn' hb hs
  have hku := (hk.trans_le hl).trans_lt hu
  have ht := anchor_band hn hk₁ hku
  have hk' := zero_lt_one.trans hk₁
  let t := anchor n K
  let P := tangentValue n 1 t
  let U := chamberDeformation b 1 0
  let μ := angularMean U 1 0 K
  let R := fun i => rayMean (basisForm b) i / P
  have h₀ : (0:ℝ) ∈ band n := by simp [band,hn₀]
  have hq := q_pos hn₀ hm h₀
  have htq := q_pos hn₀ hm ht
  have hp : 0 < P := div_pos (mul_pos one_pos (mul_pos two_pos hq)) htq
  have hM := chamber_signed hs hk 1 0
  have hQ : gramQuadratic U 1 0 = basisForm b := by
    funext w
    simp only [U,gramQuadratic,chamber_gram,basisForm,← real_inner_self_eq_norm_sq]
    conv_rhs => lhs;rw [Basis.equivFun_symm_apply b w]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hI := basis_integrable b
  have hG : Integrable (SphericalCovering.density (gramQuadratic U 1 0)) := by rw [hQ];exact hI
  have hC : Continuous (basisForm b) := b.equivFun.symm.continuous_of_finiteDimensional.norm.pow 2
  have hR (i : Fin n) : 0 < R i := by
    unfold R rayMean
    rw [(rayRatio_integral hC hI i).2]
    exact div_pos (div_pos (link_pos hI i) (density_mass_pos hI)) hp
  have hsumR : ∑ i, R i ≤ n := by
    unfold R
    rw [← sum_div,rayMean_sum hC hI,div_le_iff₀ hp]
    exact hprice.trans (regular_upper hn hk₁ hku)
  have transfer (i : Fin n) (u v w c : ℝ)
      (h : ∀ x ∈ band n, u*(√K*L n x)+v*(√K*H n x)+w ≤ c*(q n (n-1) t/q n (n-1) x)) :
      u*μ i + v*⟪b i,b.equivFun.symm μ⟫ + w ≤ c*R i := by
    have ha := conditional_spherical_le hn hM (chamber_symmetric b 1 0)
      (chamber_zero_diagonal hb (show (1:ℝ)+0 = 1 by norm_num)) (by norm_num) hk'
      (chamber_quadratic_pos b 1 0) hG i u v w (c/P) (by
        intro x hx
        refine (h x hx).trans_eq ?_
        unfold P tangentValue
        unfold t
        field_simp)
    change u*μ i + v*gram U 1 0 μ i + w ≤ c/P*rayMean (gramQuadratic U 1 0) i at ha
    rw [hQ,show gram U 1 0 μ i = _ from chamber_gram b 1 0 μ i] at ha
    simpa only [R,div_mul_eq_mul_div,mul_div_assoc] using ha
  have h₁ (i : Fin n) : ⟪b i,b.equivFun.symm μ⟫ ≤ K+bH n K+spreadH n K*(R i-1) := by
    have h := transfer i 0 1 (-(K+bH n K)+spreadH n K) (spreadH n K) (by
      intro x hx
      unfold t
      linarith only [(supports hn hk' ht hx).1])
    linarith only [h]
  have h₂ (i : Fin n) : K*(1-μ i) ≤ bZero n K + lever n K*(R i-1) := by
    have h := transfer i (-K) 0 (K-bZero n K+lever n K) (lever n K) (by
      intro x hx
      unfold t
      linarith only [(supports hn hk' ht hx).2.1])
    linarith only [h]
  have hu' : 0 ≤ spreadH n K := (div_pos (sqrt_pos.mpr hk') (priceSlope_pos hn ht)).le
  have hv' : 0 ≤ lever n K := mul_nonneg (mul_nonneg hk'.le (slope_nonneg hn ht)) hu'
  have hb' : 0 ≤ bPlus n K := div_nonneg hv' (exp_pos _).le
  have h₃ (i : Fin n) : max 0 (K*(1-μ i)) ≤ bZero n K + bPlus n K*R i := by
    refine max_le (add_nonneg (le_max_left _ _) (mul_nonneg hb' (hR i).le)) ?_
    have h := transfer i (-K) 0 (K-bZero n K) (bPlus n K) (by
      intro x hx
      unfold t
      linarith only [(supports hn hk' ht hx).2.2])
    linarith only [h]
  refine ⟨μ,?_,?_,?_,?_⟩
  · have h := sum_le_sum (s := univ) fun i _ => h₁ i
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith only [h,mul_le_mul_of_nonneg_left hsumR hu']
  · rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact mul_nonneg hk'.le (sub_nonneg.mpr (centroid hM hn₀ hk'))
  · have h := sum_le_sum (s := univ) fun i _ => h₂ i
    conv_rhs at h =>
      rw [sum_add_distrib]
      rhs
      rw [← mul_sum,sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    linarith only [h,mul_le_mul_of_nonneg_left hsumR hv']
  have h := sum_le_sum (s := univ) fun i _ => h₃ i
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left hsumR hb']

private lemma gram_mean (μ : Vec n) :
    (∑ i, ⟪b i,b.equivFun.symm μ⟫) = ∑ j, μ j * ∑ i, ⟪b j,b i⟫ := by
  rw [Basis.equivFun_symm_apply]
  simp only [inner_sum,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [real_inner_comm]

/-- The mean estimate uses the endpoint of the affine deficit bound
selected by the sign of `1-M`. -/
theorem window [FiniteDimensional ℝ E] (hn : 3 < (n:ℝ)) (hs : SignedCondition b r)
    (hk : K = capParameter n r) (hk₁ : 1 < K) (hb : ∀ i, ‖b i‖ = 1)
    (hprice : price (basisForm b) ≤ regularPrice n K) : Window n K (Q b K) := by
  obtain ⟨μ,hg,hd₀,hd₁,hdp⟩ := estimates b hn hs hk hk₁ hb hprice
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk' := zero_lt_one.trans hk₁
  let d := (n:ℝ)-1
  have hd : 0 < d := by unfold d;linarith
  let m := √(s n K*Q b K/D n)
  let M := d*m/K
  let R := fun i => ∑ j, ⟪b i,b j⟫
  let T := fun i => K*(1-μ i)
  have he (i) : R i = K + d*(Q b K+err b i) := by
    unfold R Q err
    have hh : 0 < (n:ℝ)-1 := hd
    unfold d
    field_simp
    ring
  have hr : ∑ i, R i = n*(K+d*Q b K) := by
    simp only [he,sum_add_distrib,← mul_sum,err_sum b hn',sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,add_zero]
    ring
  have hm : 0 ≤ M := div_nonneg (mul_nonneg hd.le (sqrt_nonneg _)) hk'.le
  have h (i) : R i - μ i*R i ≤ T i + M*(2*max 0 (T i)-T i) := by
    have h₁ : |Q b K+err b i| ≤ m :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs];exact row_sq b hn' hs hk hb i)
    have h₂ : (Q b K+err b i)*T i ≤ m*(2*max 0 (T i)-T i) := by
      rcases le_total (T i) 0 with h|h
      · rw [max_eq_left h]
        linarith only [mul_le_mul_of_nonpos_right (abs_le.mp h₁).1 h]
      rw [max_eq_right h]
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h₁).2 h]
    rw [he]
    unfold M
    have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
    unfold T at h₃ ⊢
    field_simp
    linarith only [h₃]
  rw [gram_mean] at hg
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,hr,sum_add_distrib] at hsum
  conv_rhs at hsum =>
    rhs
    rw [← mul_sum,sum_sub_distrib,← mul_sum]
  change ∑ j, μ j*R j ≤ _ at hg
  change 0 ≤ ∑ j, T j at hd₀
  change ∑ j, T j ≤ _ at hd₁
  change ∑ j, max 0 (T j) ≤ _ at hdp
  have hp := mul_le_mul_of_nonneg_left hdp hm
  change d*Q b K ≤ max (bH n K+bZero n K+M*(bZero n K+2*bPlus n K))
    (bH n K+2*M*(bZero n K+bPlus n K))
  rcases le_total M 1 with hM|hM
  · apply le_max_of_le_left
    apply le_of_mul_le_mul_left _ hn₀
    linarith only [hg,hsum,hp,mul_le_mul_of_nonneg_left hd₁ (sub_nonneg.mpr hM)]
  apply le_max_of_le_right
  apply le_of_mul_le_mul_left _ hn₀
  linarith only [hg,hsum,hp,mul_nonneg (sub_nonneg.mpr hM) hd₀]

def root (t c : ℝ) := (t+√(t^2+4*c))^2/4

private lemma root_le {t c z : ℝ} (hz : 0 ≤ z) (h : z ≤ c + t*√z) : z ≤ root t c := by
  have h₁ : 2*√z-t ≤ √(t^2+4*c) :=
    Real.le_sqrt_of_sq_le (by linarith only [h,sq_sqrt hz])
  have h₂ : 2*√z ≤ t+√(t^2+4*c) := by linarith
  unfold root
  linarith only [pow_le_pow_left₀ (by positivity) h₂ 2,sq_sqrt hz]

/-- Explicit upper endpoint for `y=nQ` in (L2). -/
def limit (n : ℕ) (K : ℝ) :=
  let v := √(s n K/n)/(K/n)
  max (root (v*(bZero n K+2*bPlus n K)) (bH n K+bZero n K))
      (root (2*v*(bZero n K+bPlus n K)) (bH n K)) / D n

theorem Window.bound {u : ℝ} (hw : Window n K u) (hn : 1 < (n:ℝ)) (hk : 0 < K)
    (hu : K < n) (hq : 0 ≤ u) : n*u ≤ limit n K := by
  let d := (n:ℝ)-1
  have hd := sub_pos.mpr hn
  have hp : (0:ℝ) < n := by linarith
  have hs : 0 < s n K := sub_pos.mpr ((div_lt_one hp).mpr hu)
  have h₀ : 0 ≤ d*u := mul_nonneg hd.le hq
  have hD : 0 < D n := div_pos hd hp
  let v := √(s n K/n)/(K/n)
  have he : d*√(s n K*u/D n)/K = v*√(d*u) := by
    have he' : d*√(s n K*u/D n) = (n:ℝ)*√(s n K/n)*√(d*u) := by
      apply (sq_eq_sq₀ (mul_nonneg hd.le (sqrt_nonneg _)) (by positivity)).mp
      rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ s n K*u/D n),sq_sqrt h₀,
        sq_sqrt (by positivity : 0 ≤ s n K/n)]
      unfold d D
      field_simp
    rw [he']
    unfold v
    field_simp
  have hD' : n*u*D n = d*u := by unfold d D;field_simp
  unfold Window at hw
  dsimp only at hw
  change d*u ≤ max (bH n K+bZero n K+d*√(s n K*u/D n)/K*(bZero n K+2*bPlus n K))
    (bH n K+2*(d*√(s n K*u/D n)/K)*(bZero n K+bPlus n K)) at hw
  rw [he] at hw
  unfold limit
  rw [le_div_iff₀ hD,hD']
  rcases le_max_iff.mp hw with h|h
  · apply le_max_of_le_left
    apply root_le h₀
    unfold v at h
    linarith only [h]
  apply le_max_of_le_right
  apply root_le h₀
  unfold v at h
  linarith only [h]

/-- The natural length variables for the scalar table: `S=s/D` and
`A=K-S=n(1-S)`. -/
def S (n : ℕ) (K : ℝ) := ((n:ℝ)-K)/(n-1:ℝ)
def axis (n : ℕ) (K : ℝ) := K-S n K

/-- The elementary constants used instead of the exact angular moments.
The first is slightly sharper than the hazard estimate in (L3). -/
def bh (n : ℕ) (K : ℝ) := S n K ^ 2 / axis n K
def b₀ (n : ℕ) (K : ℝ) := S n K * (1+2/n)
def bp (n : ℕ) (K : ℝ) := (S n K * K / axis n K + b₀ n K)/exp 1

private lemma bounds (hn : 41 ≤ (n:ℝ)) (hl : 3*n ≤ 10*K) (hu : K < n) :
    0 < S n K ∧ S n K ≤ 3/4 ∧ 0 < axis n K ∧ (n:ℝ) = axis n K/(1-S n K) ∧
    anchor n K = axis n K/√K := by
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hs : 0 < S n K := div_pos (sub_pos.mpr hu) hd
  have hs' : S n K ≤ 3/4 := (div_le_iff₀ hd).mpr (by linarith)
  have ha : 0 < axis n K := sub_pos.mpr (by linarith)
  have he : (n:ℝ)*(1-S n K) = axis n K := by
    unfold axis S
    field_simp
    ring
  refine ⟨hs,hs',ha,(eq_div_iff (by linarith : 1-S n K ≠ 0)).mpr he,?_⟩
  rw [anchor,← he]
  have he' : a₀ = 1-S n K := by unfold regularA S;field_simp;ring
  rw [he']

/-- Applying the two rational Mills estimates gives a lower support for
the coordinate mean. After clearing denominators the remaining gap is
a polynomial in `A` with nonnegative coefficients for `0 ≤ S ≤ 3/4`. -/
private lemma polynomial {A S : ℝ} (ha : 0 < A) (hs : 0 < S) (hu : S ≤ 3/4) :
    let U := A^2+(2+S)*A+3*S
    let V := A^2+(1+S)*A+2*S
    let W := A^2+(1+2*S)*A+3*S
    (A+S)*(1 - (A+2*(1-S))*W*(A+S)/(U*V)) ≤ S*(1+2/(A/(1-S))) := by
  intro U V W
  have h₁ : 0 < 1-S := by linarith
  have h₂ : 0 < U := by unfold U;positivity
  have h₃ : 0 < V := by unfold V;positivity
  have h₄ : 0 ≤ 5-6*S := by linarith
  have h₅ : 0 ≤ 9-12*S^2 := by nlinarith
  have h₆ : 0 ≤ 4+20*S-21*S^2-6*S^3 := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left hu hs.le,mul_le_mul_of_nonneg_left hu (sq_nonneg S)]
  have h₇ : 0 ≤ 14+2*S-16*S^2 := by nlinarith
  have hp : 0 ≤ S*(A^4*(5-6*S)+A^3*(9-12*S^2)+A^2*(4+20*S-21*S^2-6*S^3)+
      A*S*(14+2*S-16*S^2)+12*S^2*(1-S)) := by positivity
  field_simp
  unfold U V W
  linarith only [hp]

private lemma mills {m x : ℝ} (hn : 3 < m) (ht : x ∈ band m) (hx : 0 < x) :
    H m x ≤ m*(1+x^2)/((m+1)*x) ∧ R m m x ≤ 1/x ∧
    x*(3*m+(m-2)*x^2)/(2*m+(m-1)*x^2)*((m+2)/(3*m+(m-1)*x^2)) ≤ L m x := by
  have hn₀ : 0 < m := by linarith
  have hd : 2 < m-1 := by linarith
  have hd' : 0 < m-1 := by linarith
  have hm : 2 < m := by linarith
  have hJ := J_pos hn₀ hd ht
  have hJ' := J_pos hn₀ hm ht
  have hq := q_pos hn₀ hd ht
  refine ⟨?_,?_,?_⟩
  · have h := R_lower hn₀ hd ht
    unfold R at h
    unfold H
    field_simp at h ⊢
    linarith only [h]
  · have h := A_pos hn₀ hm ht
    unfold R
    field_simp
    unfold SignedTangent.A at h
    linarith only [h]
  have h₁ : x*(3*m+(m-2)*x^2)/(2*m+(m-1)*x^2) ≤ H m x := by
    have h := R_upper hn₀ hd ht hx
    unfold R at h
    unfold H
    field_simp at h ⊢
    linarith only [h]
  have h₂ : (m+2)/(3*m+(m-1)*x^2) ≤ 1-(m-1)/m*x*R m m x := by
    have h := R_upper hn₀ hm ht hx
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h hd'.le]
  refine (mul_le_mul h₁ h₂ (by positivity) (H_pos hn ht).le).trans_eq ?_
  unfold H L SignedTangent.I
  ring

private lemma coordinate_support {A S : ℝ} (ha : 0 < A) (hs : 0 < S) (hu : S ≤ 3/4) :
    let m := A/(1-S)
    let p := A^2/(A+S)
    (A+S)*(1-A*(3*m+(m-2)*p)/(2*m+(m-1)*p)*((m+2)/(3*m+(m-1)*p))) ≤
      S*(1+2/m) := by
  intro m p
  have he :
      A*(3*m+(m-2)*p)/(2*m+(m-1)*p)*((m+2)/(3*m+(m-1)*p)) =
      (A+2*(1-S))*(A^2+(1+2*S)*A+3*S)*(A+S)/
        ((A^2+(2+S)*A+3*S)*(A^2+(1+S)*A+2*S)) := by
    have hpos : 0 < 1-S := by linarith
    have h₁ : 3*m+(m-2)*p = A*(A^2+(1+2*S)*A+3*S)/((1-S)*(A+S)) := by
      unfold m p;field_simp;ring
    have h₂ : 2*m+(m-1)*p = A*(A^2+(1+S)*A+2*S)/((1-S)*(A+S)) := by
      unfold m p;field_simp;ring
    have h₃ : 3*m+(m-1)*p = A*(A^2+(2+S)*A+3*S)/((1-S)*(A+S)) := by
      unfold m p;field_simp;ring
    rw [h₁,h₂,h₃]
    unfold m
    field_simp
  rw [he]
  exact polynomial ha hs hu

/-- (L3) and the one-sided deficit constant, uniformly up to `s=.70`. -/
theorem elementary (hn : 41 ≤ (n:ℝ)) (hl : 3*n ≤ 10*K) (hu : K < n) :
    bH n K ≤ bh n K ∧ bZero n K ≤ b₀ n K ∧ bPlus n K ≤ bp n K := by
  obtain ⟨hs,hs',ha,hN,hx⟩ := bounds hn hl hu
  have hn' : 3 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk : 0 < K := by linarith
  have ht := anchor_band hn' (by linarith) hu
  have ht' : 0 < anchor n K := hx.symm ▸ div_pos ha (sqrt_pos.mpr hk)
  have he : K = axis n K + S n K := by unfold axis;ring
  have hsq : (anchor n K)^2 = axis n K^2/K := by rw [hx,div_pow,sq_sqrt hk.le]
  have hax : √K * anchor n K = axis n K := by rw [hx,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
  obtain ⟨h₁,h₂,h₃⟩ := mills hn' ht ht'
  have hz : bZero n K ≤ b₀ n K := by
    have ht₀ : 0 ≤ b₀ n K := by unfold b₀;positivity
    refine max_le ht₀ ?_
    have hv := mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg K)
    rw [hsq,← mul_assoc,← mul_div_assoc (√K) (anchor n K * _) _,← mul_assoc (√K),hax] at hv
    have hw := mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1) hk.le
    apply hw.trans
    have h' := coordinate_support ha hs hs'
    dsimp only at h'
    rw [← hN,← he] at h'
    exact h'
  refine ⟨?_,hz,?_⟩
  · refine (sub_le_sub_right (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg K)) K).trans ?_
    rw [hsq,hx]
    have h' : √K * (n*(1+axis n K^2/K)/(((n:ℝ)+1)*(axis n K/√K))) - K =
        ((n:ℝ)*(K+axis n K^2)-K*((n:ℝ)+1)*axis n K)/(((n:ℝ)+1)*axis n K) := by
      field_simp
      rw [sq_sqrt hk.le]
      ring
    rw [h',bh]
    have hm : 0 < 1-S n K := by linarith
    generalize hA : axis n K = A at *
    generalize hS : S n K = Z at *
    rw [hN,he]
    field_simp
    linarith only [mul_nonneg hm.le (sq_nonneg Z)]
  have h₄ : K*slope n (anchor n K)*(√K/priceSlope n (anchor n K)) =
      K*(√K*R n n (anchor n K)-1)+K*(1-√K*L n (anchor n K)) := by
    have hq := q_pos hn₀ (by linarith : 2 < (n:ℝ)-1) ht
    have hA := A_pos hn₀ (by linarith : 2 < (n:ℝ)-1) ht
    unfold SignedTangent.slope gap L priceSlope
    field_simp
    ring
  have h₅ : K*(√K*R n n (anchor n K)-1) ≤ S n K*K/axis n K := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg K)) 1) hk.le).trans_eq ?_
    rw [hx]
    field_simp
    rw [sq_sqrt hk.le]
    linarith only [he]
  unfold bPlus bp
  rw [h₄]
  exact div_le_div_of_nonneg_right (add_le_add h₅ ((le_max_right _ _).trans hz)) (exp_pos _).le

/-- Closed form of the elementary (L2) bound in the finite range.
Only rational operations, square roots and the constant `exp 1` remain. -/
def radius (n : ℕ) (K : ℝ) :=
  let v := √(s n K/n)/(K/n)
  max (root (v*(b₀ n K+2*bp n K)) (bh n K+b₀ n K))
      (root (2*v*(b₀ n K+bp n K)) (bh n K)) / D n

private lemma root_mono {t u c e : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) (hc : c ≤ e) :
    root t c ≤ root u e := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (add_nonneg ht (sqrt_nonneg _)) _ 2
  exact add_le_add hu (sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ht hu 2)
    (mul_le_mul_of_nonneg_left hc (by norm_num))))

theorem limit_le (hn : 41 ≤ (n:ℝ)) (hl : 3*n ≤ 10*K) (hu : K < n) : limit n K ≤ radius n K := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk : 0 < K := by linarith
  have hn' : 3 < (n:ℝ) := by linarith
  have ht := anchor_band hn' (by linarith) hu
  have hd : 0 < D n := div_pos (by linarith) hn₀
  have hz : 0 ≤ bZero n K := le_max_left _ _
  have hp : 0 ≤ bPlus n K := div_nonneg
    (mul_nonneg (mul_nonneg hk.le (slope_nonneg hn' ht))
      (div_nonneg (sqrt_nonneg _) (priceSlope_pos hn' ht).le)) (exp_pos _).le
  obtain ⟨hh,h₀,hp'⟩ := elementary hn hl hu
  apply div_le_div_of_nonneg_right _ hd.le
  apply max_le_max
  · apply root_mono (by positivity) _ (add_le_add hh h₀)
    exact mul_le_mul_of_nonneg_left (by linarith only [h₀,hp']) (by positivity)
  apply root_mono (by positivity) _ hh
  exact mul_le_mul_of_nonneg_left (add_le_add h₀ hp') (by positivity)

/-- Throughout the smaller half-angle interval the same localization
already gives `(n-1)Q ≤ 1.44`, stronger than the `2.18` used in the
reciprocal-square comparison. No separate projection estimate is needed. -/
theorem radius_middle (hn : 41 ≤ (n:ℝ)) (hs : s n K ≤ 0.52) (hu : K < n) :
    D n * radius n K ≤ 1.44 := by
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hD : 0 < D n := div_pos hd hn₀
  have hl : 0.48 ≤ K/n := by unfold s at hs;linarith
  have hl' := (le_div_iff₀ hn₀).mp hl
  have hk : 19 ≤ K := by linarith
  have hk₀ : 0 < K := by linarith
  obtain ⟨hS,_,ha,_,_⟩ := bounds hn (by linarith) hu
  have hS' : S n K ≤ 0.54 := (div_le_iff₀ hd).mpr (by linarith)
  have ha' : 18 ≤ axis n K := by unfold axis;linarith
  have hh : bh n K ≤ 0.1 := (div_le_iff₀ ha).mpr (by nlinarith)
  have hb₀ : 0 < b₀ n K := by unfold b₀;positivity
  have hb : b₀ n K ≤ 0.6 := by
    have h₂ : (2:ℝ)/n ≤ 0.05 := (div_le_iff₀ hn₀).mpr (by linarith)
    exact (mul_le_mul hS' (add_le_add_right h₂ 1) (by positivity) (by norm_num)).trans (by norm_num)
  have hp : bp n K ≤ 0.6 := by
    have h₂ : S n K*K/axis n K ≤ 0.6 := by
      rw [div_le_iff₀ ha,axis]
      linarith only [mul_le_mul_of_nonneg_right hS' hk₀.le,hk,hS']
    rw [bp,div_le_iff₀ (exp_pos _)]
    linarith only [h₂,hb,Real.add_one_le_exp 1]
  have hp₀ : 0 < bp n K := by unfold bp;positivity
  let v := √(s n K/n)/(K/n)
  have hv : 0 ≤ v := div_nonneg (sqrt_nonneg _) (by positivity)
  have hv' : v ≤ 0.25 := by
    apply (div_le_iff₀ (show 0 < K/n by positivity)).mpr
    have h₂ : √(s n K/n) ≤ 0.12 :=
      sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hn₀).mpr (by linarith)⟩
    linarith
  have h₁ : v*(b₀ n K+2*bp n K) ≤ 0.6 :=
    (mul_le_mul hv' (by linarith : b₀ n K+2*bp n K ≤ 1.8) (by positivity)
      (by norm_num)).trans (by norm_num)
  have h₂ : 2*v*(b₀ n K+bp n K) ≤ 0.6 :=
    (mul_le_mul (by linarith : 2*v ≤ 0.5) (by linarith : b₀ n K+bp n K ≤ 1.2)
      (by positivity) (by norm_num)).trans (by norm_num)
  have h₃ : root 0.6 0.7 ≤ 1.44 := by
    have h₄ : √((0.6:ℝ)^2+4*0.7) ≤ 1.8 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_right h₄ 0.6) 2) (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)
  unfold radius
  rw [mul_div_cancel₀ _ hD.ne']
  exact max_le ((root_mono (by positivity) h₁ (by linarith)).trans h₃)
    ((root_mono (by positivity) h₂ (by linarith)).trans h₃)

end Localization

/-- A provider only has to cover `0 ≤ nQ ≤ limit`. The bound is derived
from a putative failure and is not an assumption on the simplex. -/
def Localized (K : ℝ) := (n:ℝ)*Q b K ≤ Localization.limit n K → Test b K

/-- It suffices to provide the reciprocal-square moment test through
`s=.52` on the classical `dQ<2.18` range, and the shifted-square test
on the remaining strips up to the elementary (L2) bound. -/
theorem Localized.of_strips {B : Basis (Fin n) ℝ E} (hn : 41 ≤ n) (hu : K < n)
    (he : (exteriorCut n : ℝ)*n ≤ 1000*K)
    (hsmall : s n K ≤ 0.52 → ((n:ℝ)-1)*Q B K < 2.18 → Test B K)
    (hlarge : 0.52 < s n K → s n K ≤ upper n →
      (n:ℝ)*Q B K ≤ Localization.radius n K → Test B K) : Localized B K := by
  have hn' : 41 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hc : 300 ≤ (exteriorCut n : ℝ) := by unfold exteriorCut;split_ifs <;> norm_num
  have hl : 3*n ≤ 10*K := by linarith only [he,mul_le_mul_of_nonneg_right hc hn₀.le]
  intro h
  have hq := h.trans (Localization.limit_le hn' hl hu)
  rcases le_or_gt (s n K) 0.52 with hs|hs
  · refine hsmall hs ?_
    have hD : 0 < D n := div_pos (by linarith) hn₀
    have hb := (mul_le_mul_of_nonneg_left hq hD.le).trans (Localization.radius_middle hn' hs hu)
    rw [D,← mul_assoc,div_mul_cancel₀ _ hn₀.ne'] at hb
    exact hb.trans_lt (by norm_num)
  exact hlarge hs ((upper_iff hn).mpr he) hq

theorem Localized.strict [FiniteDimensional ℝ E] {B : Basis (Fin n) ℝ E}
    (ht : Localized B K) (hn : 41 ≤ n) (hs : SignedCondition B r)
    (hk : K = capParameter n r) (hk₁ : 1 < K) (hb : ∀ i, ‖B i‖ = 1)
    (hne : ¬RegularChamber B K) : regularPrice n K < price (basisForm B) := by
  by_contra! he
  have hn' : 3 < (n:ℝ) := by exact_mod_cast (show 3 < n by omega)
  have hw := Localization.window B hn' hs hk hk₁ hb he
  obtain ⟨hl,hu⟩ := parameter_bounds B (by omega) hb hs
  have hq : 0 ≤ Q B K := div_nonneg (sub_nonneg.mpr (hk.trans_le hl)) (by linarith)
  have h := hw.bound (by linarith) (zero_lt_one.trans hk₁) ((hk.trans_le hl).trans_lt hu) hq
  exact (not_lt_of_ge he) ((ht h).strict (by omega) hs hk hk₁ hb hne)

end SphericalCovering.ExteriorHigh

module

public import Exterior
public import ExteriorFourth
public import ExteriorMoments

@[expose] public section

/-! Diagonal transport on the three exterior strips. All expectations here
are over the normalized orthant densities, including in the small-energy
regime where the statistic and the measure have different geometries. -/

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior
open MeasureTheory Finset Real ConeTransfer
open scoped Classical

variable {n : ℕ} {K t c z : ℝ} {s : Strip} {D A : Operator (Fin n)}

local notation "d₀" => regularD n K
local notation "a₀" => regularA n K
local notation "μ" => orthant (Fin n)
local notation "ρ" => density (gram D d₀ a₀) K
local notation "τ" => density (gram (0 : Operator (Fin n)) d₀ a₀) K
local notation "Q" => energySq D K
local notation "Q₀" => energy (gram (0 : Operator (Fin n)) d₀ a₀) K D

local notation "reg" => Fields.regular_geometry

private lemma law (g : Geometry D K) (A : Operator (Fin n)) :
    Law ρ A (energy (gram D d₀ a₀) K A) :=
  density_law g.signed (gram_continuous D d₀ a₀) g.pos (by simpa using g.hn) A

private lemma sigma (hs : s.Covers n K) : 40/41 ≤ radialScale n := by
  have h := one_div_le_one_div_of_le (by norm_num) hs.1
  linarith only [h,(radialScale_bounds (reg hs).hn).1]

private lemma ae_pos : ∀ᵐ w ∂μ, 0 ≤ w :=
  ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))

private lemma good_sum {F : Fin n → Stat n} (h : ∀ i, Good (F i)) :
    Good (fun w => ∑ i, F i w) := by
  choose M hM using fun i => (h i).bound
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (h i).meas),fun r hr w => ?_,
    ∑ i, M i,fun w hw => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hM i w hw)⟩
  exact sum_congr rfl fun i _ => (h i).scale r hr w

private lemma good_sq {F : Stat n} (h : Good F) : Good (fun w => F w ^ 2) := by
  simpa only [sq] using h.mul h

private lemma mean_sum (g : Geometry D K) {F : Fin n → Stat n} (h : ∀ i, Good (F i)) :
    mean D K (fun w => ∑ i, F i w) = ∑ i, mean D K (F i) := by
  simp only [mean,sum_mul,integral_finsetSum _ (fun i _ => mean_int g (h i))]

private lemma mean_sub (g : Geometry D K) {F G : Stat n} (hf : Good F) (hg : Good G) :
    mean D K (fun w => F w - G w) = mean D K F - mean D K G := by
  simp only [mean,sub_mul,integral_sub (mean_int g hf) (mean_int g hg)]

private lemma mono (g : Geometry D K) {F G : Stat n} (hf : Good F) (hg : Good G)
    (he : ∀ w, 0 ≤ w → F w ≤ G w) : mean D K F ≤ mean D K G := by
  apply integral_mono_ae (mean_int g hf) (mean_int g hg)
  filter_upwards [ae_pos] with w hw
  exact mul_le_mul_of_nonneg_right (he w hw) ((law g D).pos w).le

private lemma second (g : Geometry D K) {F : Stat n} (hf : Good F) :
    mean D K F ^ 2 ≤ mean D K (fun w => F w ^ 2) := by
  let m := mean D K F
  have h := mono g (((Good.const (2*m)).mul hf).sub (Good.const (m^2))) (good_sq hf)
    (fun w _ => by linarith only [sq_nonneg (F w-m)])
  rw [mean_sub g ((Good.const (2*m)).mul hf) (Good.const _),mean_mul,mean_const g] at h
  unfold m at h
  linarith only [h]

private lemma exit_good' (g : Geometry D K) {f : ℝ → ℝ} (hf : Continuous f) (i : Fin n) :
    Good (fun w => f (exitT D d₀ a₀ K i w)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).bddAbove_image hf.abs.continuousOn
  exact exit_good g hf.measurable (M := M) (fun x hx => hM ⟨x,hx,rfl⟩) i

def R (D : Operator (Fin n)) (K z : ℝ) (w : Fin n → ℝ) :=
  ∑ i, (exitT D (regularD n K) (regularA n K) K i w-z)^2

def Strip.m₂ (s : Strip) : ℝ := if s = .third then 2.60 else 3.3

def H (D : Operator (Fin n)) (K : ℝ) (w : Fin n → ℝ) :=
  ∑ i, exitH D (regularD n K) (regularA n K) i w ^ 2

structure Moments (s : Strip) (D : Operator (Fin n)) (K z : ℝ) : Prop where
  two : mean D K (R D K z) ≤ s.m₂ ^ 2
  four : mean D K (fun w => R D K z w ^ 2) ≤ 6 ^ 4

def Strip.err (s : Strip) : ℝ := if s = .first then 1.3 else 1

private def Strip.atMax : Strip → ℝ
  | .first => 1.16
  | .second => 0.90
  | .third => 0.67

/-- (C7) with verified strip constants. The same estimates apply to
the regular exit law by setting `D = 0`. -/
theorem moments (g : Geometry D K) (hs : s.Covers n K) (h : Center s n K c t)
    (hc : Control s D K c t) (hz : |z-tangentRoot n K t| ≤ s.err/n) :
    Moments s D K z := by
  let b := s.b.center
  let l : ℝ := if s = .first then 0.90 else 0.96
  have hn := hs.1
  have hh : 0 ≤ b ∧ 0 ≤ l ∧ 0 ≤ s.err ∧ 0 ≤ s.atMax ∧
      1.03+b+s.err*0.16 + 1.42*s.atMax*(l+b*0.16) ≤ s.m₂ ∧
      1.5*1.03+b+s.err*0.16 + 2.22*s.atMax*(l+b*0.16) ≤ 6 := by
    cases s <;> norm_num [b,l,Strip.b,Strip.m₂,Strip.err,Strip.atMax]
  obtain ⟨hb,hl,he,ha,h₂,h₄⟩ := hh
  have hr : 1/√n ≤ 0.16 := by
    have h' := Real.le_sqrt_of_sq_le (show (6.25:ℝ)^2 ≤ n by linarith)
    exact (div_le_iff₀ (by linarith : 0 < √n)).mpr (by linarith)
  have ha' : 1/√K+1/√n ≤ s.atMax := by
    have hk := hs.2.2.1
    have h' : 1/√K ≤ s.atMax-0.16 := by
      have ht : 0 < s.atMax-0.16 ∧ (1/(s.atMax-0.16))^2 ≤ s.b.lo := by
        cases s <;> norm_num [Strip.b,Strip.atMax]
      exact (div_le_iff₀ (sqrt_pos.mpr g.pos)).mpr (by
        rw [mul_comm]
        exact (div_le_iff₀ ht.1).mp (Real.le_sqrt_of_sq_le (ht.2.trans hk)))
    linarith only [hr,h']
  have h₁ : √((n:ℝ)/(n-2)) ≤ 1.03 := Real.sqrt_le_iff.mpr
    ⟨by norm_num,(div_le_iff₀ (by linarith : 0 < (n:ℝ)-2)).mpr (by linarith)⟩
  have aux {x : ℝ} (hx : 0 ≤ x) : x/√n ≤ x*0.16 := by
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hr hx
  have h₃ := add_le_add_right (aux hb) l
  have h₅ {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x*s.atMax*(l+b/√n) ≤ y*s.atMax*(l+b*0.16) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hxy ha) h₃ (by positivity)
      (mul_nonneg (hx.trans hxy) ha)
  have hnum : √2 ≤ 1.42 ∧ √(√5) ≤ 1.5 ∧ √(√24) ≤ 2.22 := by
    norm_num [Real.sqrt_le_iff]
  have hres := c7 g hn hc.center h.upper hz ha' hb he hl
    ((add_le_add (add_le_add (add_le_add_left h₁ b) (aux he))
      (h₅ (sqrt_nonneg _) hnum.1)).trans h₂)
    ((add_le_add (add_le_add (add_le_add_left (mul_le_mul hnum.2.1 h₁
      (sqrt_nonneg _) (by norm_num)) b) (aux he)) (h₅ (sqrt_nonneg _) hnum.2.2)).trans h₄)
  exact ⟨hres.1,hres.2⟩

private lemma good_R (g : Geometry D K) (z : ℝ) : Good (R D K z) :=
  good_sum (fun i => exit_good' g (f := fun x => (x-z)^2) (by fun_prop) i)

private lemma good_h (D : Operator (Fin n)) (hs : s.Covers n K) (i : Fin n) :
    Good (exitH D d₀ a₀ i) := by
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  have g₀ := reg hs
  have hf := angular_good g₀ ((deformationForm_continuous D).div_const (n*K))
  obtain ⟨M,hM⟩ := hf.bound
  refine ⟨exitH_measurable D d₀ a₀ i,fun r hr w => exitH_smul D d₀ a₀ i w hr.ne',M,fun w hw => ?_⟩
  have hh := hM _ (deleteCoord_nonneg i hw)
  rwa [normalized_form hd.le he g₀.pos D i hw,mul_div_cancel_left₀ _ (mul_pos g₀.hn g₀.pos).ne'] at hh

private lemma good_H (D : Operator (Fin n)) (hs : s.Covers n K) : Good (H D K) :=
  good_sum fun i => good_sq (good_h D hs i)

private lemma H_second (g : Geometry D K) (hs : s.Covers n K) (hsq : Small s D K) :
    mean 0 K (H D K) ≤ 6.25 * Q := by
  unfold H
  rw [mean_sum (reg hs) (fun i => good_sq (good_h D hs i))]
  exact hsq.sq.trans (mul_le_mul_of_nonneg_right (by cases s <;> norm_num [Strip.r₂])
    (law g D).nonneg)

private lemma HD (hs : s.Covers n K) (g : Geometry D K)
    (h₀ : Control s (0 : Operator (Fin n)) K c t) : hellingerSq ρ τ ≤ 0.53 * Q := by
  have h := (change hs g.signed g.symm g.diag h₀.low).1
  have hk := hs.bounds.2.2.2.2.2.2.2.2
  have hh : 0 ≤ hellingerSq ρ τ := integral_nonneg fun _ => sq_nonneg _
  have hk' : 0.96 ≤ s.b.kd := by cases s <;> norm_num [Strip.b]
  linarith only [h,mul_le_mul_of_nonneg_right (hk'.trans hk) hh,hh]

private lemma R_second (g : Geometry D K) (hs : s.Covers n K)
    (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hq : Q ≤ s.b.q₀^2) (hsq : Small s D K) :
    mean 0 K (R D K z) ≤ 23 := by
  have g₀ := reg hs
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  have hh := mono g₀ (good_R g z)
    ((Good.const 2).mul ((good_R g₀ z).add (good_H D hs))) (by
      intro w hw
      unfold R H
      rw [← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h := sq_le_sq.mpr (exitT_comparison g.signed hd.le he g.pos hw i).1
      linarith only [h,sq_nonneg (exitT D d₀ a₀ K i w - 2*exitT 0 d₀ a₀ K i w + z)])
  rw [mean_mul,mean_add g₀ (good_R g₀ z) (good_H D hs)] at hh
  have hn : 2*(s.m₂^2+6.25*s.b.q₀^2) ≤ 23 := by cases s <;> norm_num [Strip.m₂,Strip.b]
  linarith only [hh,hn,h₀.two,H_second g hs hsq,hq]

private lemma cs (g : Geometry D K) {X Y Z : Stat n} (hx : Measurable X)
    (hy : Integrable (fun w => Y w * ρ w) μ) (hz : Integrable (fun w => Z w * ρ w) μ)
    (hh : ∀ w, 0 ≤ w → 0 ≤ Y w ∧ 0 ≤ Z w ∧ X w ^ 2 ≤ Y w * Z w) :
    Integrable (fun w => X w * ρ w) μ ∧ mean D K X ^ 2 ≤ mean D K Y * mean D K Z := by
  have hl := law g D
  have hi : Integrable (fun w => X w * ρ w) μ := by
    refine (hy.add hz).mono' (hx.mul hl.cont.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_pos] with w hw
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hl.pos w),Pi.add_apply,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hl.pos w).le
    obtain ⟨hy',hz',he⟩ := hh w hw
    apply abs_le_of_sq_le_sq _ (add_nonneg hy' hz')
    linarith only [he,sq_nonneg (Y w+Z w),sq_nonneg (Y w-Z w)]
  refine ⟨hi, integral_cs hi hy hz ?_⟩
  filter_upwards [ae_pos] with w hw
  obtain ⟨hy',hz',he⟩ := hh w hw
  exact ⟨mul_nonneg hy' (hl.pos w).le,mul_nonneg hz' (hl.pos w).le,
    by linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (ρ w))]⟩

private lemma R_four (g : Geometry D K) (hs : s.Covers n K)
    (h₀ : Moments s (0 : Operator (Fin n)) K z) (hq : Q ≤ s.b.q₀^2)
    (hfour : mean 0 K (fun w => H D K w ^2) ≤ 625*Q^2) :
    mean 0 K (fun w => R D K z w ^ 2) ≤ 102^2 := by
  have g₀ := reg hs
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  have hh := mono g₀ (good_sq (good_R g z))
    ((Good.const 8).mul ((good_sq (good_R g₀ z)).add (good_sq (good_H D hs)))) (by
      intro w hw
      have ha : R D K z w ≤ 2*(R 0 K z w + H D K w) := by
        unfold R H
        rw [← sum_add_distrib,mul_sum]
        refine sum_le_sum fun i _ => ?_
        have h := sq_le_sq.mpr (exitT_comparison g.signed hd.le he g.pos hw i).1
        linarith only [h,sq_nonneg (exitT D d₀ a₀ K i w - 2*exitT 0 d₀ a₀ K i w + z)]
      have hp : 0 ≤ R D K z w := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [pow_le_pow_left₀ hp ha 2,sq_nonneg (R 0 K z w-H D K w)])
  rw [mean_mul,mean_add g₀ (good_sq (good_R g₀ z)) (good_sq (good_H D hs))] at hh
  have hn : s.b.q₀^2 ≤ 0.04 := by cases s <;> norm_num [Strip.b]
  have hp : 0 ≤ Q := (law g D).nonneg
  linarith only [hh,h₀.four,hfour,pow_le_pow_left₀ hp (hq.trans hn) 2]

private lemma U_nonneg (g : Geometry D K) (hs : s.Covers n K) : 0 ≤ ∑ i, D 1 i := by
  obtain ⟨hn,_,_,hd,_,_,_,hk,_⟩ := hs.bounds
  simpa using signed_shift g.signed hd.le (by rwa [Fintype.card_fin])
    (by rw [Fintype.card_fin]; linarith) 1 1

private lemma lower_d (hs : s.Covers n K) : 0.8 ≤ d₀ ∧ K ≤ 7 := by
  have hk : K ≤ 7 := by
    have h := hs.2.2.2
    cases s <;> norm_num [Strip.b] at h <;> linarith
  refine ⟨?_,hk⟩
  have hn := hs.1
  exact (le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr (by linarith)

private lemma ratio (g : Geometry D K) (hsq : Small s D K) : Q₀ ≤ 2.5 * Q :=
  hsq.reg.trans (mul_le_mul_of_nonneg_right (by cases s <;> norm_num [Strip.ratio])
    (law g D).nonneg)

private lemma H_four (g : Geometry D K) (hs : s.Covers n K) (hsq : Small s D K) :
    mean 0 K (fun w => H D K w ^2) ≤ 625*Q^2 := by
  have g₀ := reg hs
  obtain ⟨hn,_,_,hd,_,ha,_,he,hkd⟩ := hs.bounds
  have hk : 0.96 ≤ s.b.kd := by cases s <;> norm_num [Strip.b]
  have h₄ := (exitH_fourth g.symm g.diag hd ha he g.pos hn).2
  have h₄' : (K*d₀)^2 * mean 0 K (fun w => H D K w ^2) ≤ 18*Q₀^2 := h₄
  have hp : 0 ≤ mean 0 K (fun w => H D K w ^2) :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) ((law g₀ D).pos w).le
  linarith only [h₄',mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hk.trans hkd) 2) hp,
    pow_le_pow_left₀ (law g₀ D).nonneg (ratio g hsq) 2,sq_nonneg Q]

/-- Weighted equipartition for a degree-zero symmetric observable. This
removes the dimension factor of a supremum bound in the logarithmic tilt. -/
private lemma weighted (g : Geometry D K) (hs : s.Covers n K)
    {F : Stat n} (hf : Good F) (hp : ∀ w, 0 ≤ w → 0 ≤ F w)
    (he : ∀ (σ : Equiv.Perm (Fin n)) w, 0 ≤ w → F (fun i => w (σ i)) = F w) :
    let Y := fun w => deformationForm D w / (2*K)
    Integrable (fun w => F w * Y w * τ w) μ ∧
    0 ≤ mean 0 K (fun w => F w * Y w) ∧
    mean 0 K (fun w => F w * Y w) ≤ mean 0 K F * (∑ i, D 1 i) / (2*d₀) := by
  intro Y
  obtain ⟨hn,_,_,hd,_,ha,_⟩ := hs.bounds
  have g₀ := reg hs
  have hU := U_nonneg g hs
  have hl := law g₀ D
  let M := fun w => gramQuadratic 0 d₀ a₀ w * (F w * τ w)
  have hM : Integrable M μ ∧ (∫ w, M w ∂μ) = n*K*mean 0 K F := by
    have heq : (fun w => |F w| * τ w) =ᵐ[μ] (fun w => F w*τ w) := by
      filter_upwards [ae_pos] with w hw
      rw [abs_of_nonneg (hp w hw)]
    have h := orthant_radial_moment g₀.signed g.hn g.pos
      (continuous_abs.measurable.comp hf.meas) (fun _ => abs_nonneg _)
      (fun r hr w => congrArg abs (hf.scale r hr w)) ((mean_int g₀ hf).congr heq.symm)
    have he' : (fun w => gramQuadratic 0 d₀ a₀ w * (|F w| * τ w)) =ᵐ[μ] M := by
      filter_upwards [heq] with w hw
      exact congrArg (gramQuadratic 0 d₀ a₀ w * ·) hw
    exact ⟨h.1.congr he', (integral_congr_ae he').symm.trans
      (h.2.trans (congrArg (n*K * ·) (integral_congr_ae heq)))⟩
  let f := fun i j w => F w * w i * w j * τ w
  have hi (i j) : Integrable (f i j) μ := by
    refine (hM.1.div_const d₀).mono' ((((hf.meas.mul (measurable_pi_apply i)).mul
      (measurable_pi_apply j)).mul hl.cont.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_pos] with w hw
    have hy := hp w hw
    have hx := (hl.pos w).le
    unfold f M
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hy (hw i)) (hw j)) hx),
      le_div_iff₀ hd,regular_quadratic]
    have hc : w i*w j ≤ ∑ k, w k^2 := by
      have h (k) := single_le_sum (f := fun k => w k^2) (fun _ _ => sq_nonneg _) (mem_univ k)
      linarith only [sq_nonneg (w i-w j),h i,h j]
    linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hd.le (mul_nonneg hy hx)),
      mul_nonneg (mul_nonneg ha (sq_nonneg (∑ k,w k))) (mul_nonneg hy hx)]
  have heq (i j) : (∫ w, f i i w ∂μ) = ∫ w, f j j w ∂μ := by
    let σ := Equiv.swap i j
    have h := regular_density_perm d₀ a₀ K σ (fun w => F w * w j * w j)
    dsimp only at h
    simp only [σ,Equiv.swap_apply_right,mul_comm (density _ _ _)] at h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [ae_pos] with w hw
    unfold f
    rw [he _ _ hw]
  have hb (i) : d₀*(∫ w, f i i w ∂μ) ≤ K*mean 0 K F := by
    have hh := integral_mono_ae ((integrable_finsetSum univ (fun j _ => hi j j)).const_mul d₀)
      hM.1 (by
        filter_upwards [ae_pos] with w hw
        change d₀ * (∑ j, f j j w) ≤ M w
        unfold M f
        rw [regular_quadratic]
        have he' : ∑ j, F w*w j*w j*τ w = (∑ j,w j^2)*(F w*τ w) := by
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring
        rw [he']
        linarith only [mul_nonneg (mul_nonneg ha (sq_nonneg (∑ j,w j)))
          (mul_nonneg (hp w hw) (hl.pos w).le)])
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j j),hM.2] at hh
    simp only [fun j => heq j i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_left _ g.hn
    linarith only [hh]
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn'⟩
  have hne : i ≠ j := by simp [i,j]
  have hh := regular_offdiag_average d₀ a₀ K g.diag (F := fun w k => F w*w k)
    (fun σ w hw k => by rw [he σ w hw]) hi hne
  have hb' : d₀*(∫ w, f i j w ∂μ) ≤ K*mean 0 K F := by
    have hv := integral_mono_ae ((hi i j).const_mul 2) ((hi i i).add (hi j j)) (by
      filter_upwards [ae_pos] with w hw
      change 2*f i j w ≤ f i i w + f j j w
      unfold f
      linarith only [mul_nonneg (sq_nonneg (w i-w j)) (mul_nonneg (hp w hw) (hl.pos w).le)])
    simp only [Pi.add_apply] at hv
    rw [integral_const_mul,integral_add (hi i i) (hi j j),heq j i] at hv
    exact (mul_le_mul_of_nonneg_left (by linarith only [hv]) hd.le).trans (hb i)
  have hp' : 0 ≤ ∫ w, f i j w ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_pos] with w hw
    exact mul_nonneg (mul_nonneg (mul_nonneg (hp w hw) (hw i)) (hw j)) (hl.pos w).le
  have ha' (w) : F w * Y w * τ w = (∑ k, F w*w k*D w k)*τ w/(2*K) := by
    unfold Y deformationForm
    rw [← mul_div_assoc,div_mul_eq_mul_div,mul_sum]
    simp only [mul_assoc]
  unfold mean
  simp only [ha',integral_div,hh.2]
  have hk := g.pos
  refine ⟨hh.1.div_const _,div_nonneg (mul_nonneg hU hp') (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  change (∑ k, D 1 k) * (∫ w, f i j w ∂μ) * (2*d₀) ≤ mean 0 K F * (∑ k, D 1 k) * (2*K)
  linarith only [mul_le_mul_of_nonneg_left hb' hU]

private lemma log_lower (g : Geometry D K) (hs : s.Covers n K) (hsq : Small s D K)
    {F : Stat n} (hf : Good F) (hp : ∀ w, 0 ≤ w → 0 ≤ F w)
    (he : ∀ (σ : Equiv.Perm (Fin n)) w, 0 ≤ w → F (fun i => w (σ i)) = F w)
    (hmean : 0 ≤ mean 0 K F ∧ mean 0 K F ≤ 0.0000165) :
    Integrable (fun w => F w * (τ w * log (ρ w / τ w))) μ ∧
    -(0.000033*Q) - 0.000011*(∑ i,D 1 i) ≤ ∫ w, F w * (τ w * log (ρ w / τ w)) ∂μ := by
  have g₀ := reg hs
  have hl := law g₀ D
  let Y := fun w => deformationForm D w / (2*K)
  let a := log (mass (gram (0 : Operator (Fin n)) d₀ a₀) K) - log (mass (gram D d₀ a₀) K)
  have hident (w) : log (ρ w / τ w) = a - Y w := by
    have hm := mass_pos g.signed (gram_continuous D d₀ a₀) g.pos (by simpa using g.hn)
    have hm₀ := mass_pos g₀.signed (gram_continuous 0 d₀ a₀) g.pos (by simpa using g.hn)
    change log ((exp (-gramQuadratic D d₀ a₀ w / (2*K)) / _) /
      (exp (-gramQuadratic 0 d₀ a₀ w / (2*K)) / _)) = _
    rw [log_div (div_pos (exp_pos _) hm).ne' (div_pos (exp_pos _) hm₀).ne',
      log_div (exp_pos _).ne' hm.ne', log_div (exp_pos _).ne' hm₀.ne',
      log_exp, log_exp, gramQuadratic_split, regular_quadratic]
    unfold a Y
    ring
  have h1 := weighted g hs (Good.const 1) (fun _ _ => zero_le_one) (fun _ _ _ => rfl)
  have hi : Integrable (fun w => Y w*τ w) μ ∧ 0 ≤ ∫ w, Y w*τ w ∂μ := by
    simpa only [Y,mean,one_mul] using And.intro h1.1 h1.2.1
  have hrev : (∫ w, τ w*log (τ w/ρ w) ∂μ) ≤ 2*Q :=
    hsq.entropy.trans (mul_le_mul_of_nonneg_right (by cases s <;> norm_num [Strip.reverse])
      (law g D).nonneg)
  have heq (w) : τ w*log (τ w/ρ w) = Y w*τ w - a*τ w := by rw [← inv_div,log_inv,hident];ring
  simp only [heq] at hrev
  rw [integral_sub hi.1 (hl.finite.const_mul a),integral_const_mul,hl.prob,mul_one] at hrev
  have ha : -(2*Q) ≤ a := by linarith only [hrev,hi.2]
  have hF := weighted g hs hf hp he
  have hy : mean 0 K (fun w => F w*Y w) ≤ 0.000011 * ∑ i,D 1 i := by
    refine hF.2.2.trans ?_
    have hd := (lower_d hs).1
    rw [div_le_iff₀ (by linarith : 0 < 2*d₀)]
    have hu := U_nonneg g hs
    linarith only [mul_le_mul_of_nonneg_right hmean.2 hu,mul_le_mul_of_nonneg_right hd hu,hu]
  have hev (w) : F w*(τ w*log (ρ w/τ w)) = a*(F w*τ w) - F w*Y w*τ w := by
    rw [hident];ring
  simp only [hev]
  have hfi := mean_int g₀ hf
  refine ⟨(hfi.const_mul _).sub hF.1,?_⟩
  rw [integral_sub (hfi.const_mul _) hF.1,integral_const_mul]
  change _ ≤ a*mean 0 K F - mean 0 K (fun w => F w*Y w)
  have hE : 0 ≤ Q := (law g D).nonneg
  linarith only [hy,mul_le_mul_of_nonneg_right ha hmean.1,mul_le_mul_of_nonneg_left hmean.2 hE]

namespace Fields
variable (φ : Fields)

/-- Scalar consequences of the (C3) derivative tests, with the tangent
inequality stated in the same half-slope convention as (C11). -/
structure Smooth (z : ℝ) : Prop where
  center : z ∈ Set.Icc (0:ℝ) 1
  g0 : φ.g z = 0
  g : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |φ.g x - φ.g y| ≤ 0.000002*|x-y|
  j : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |φ.j x - φ.j y| ≤ 0.000002*|x-y|
  f : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ φ.F x - φ.F z ∧ φ.F x - φ.F z ≤ 0.0000015*(x-z)^2
  diff : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    |φ.F x - φ.F y| ≤ (0.000003*|y-z| + 0.0000015*|x-y|)*|x-y|
  support : ∃ a : ℝ → ℝ, Measurable a ∧ ∀ y ∈ Set.Icc (0:ℝ) 1,
    |a y| ≤ 0.000003 ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, a y*(x-y) ≤ φ.F x - φ.F y

private def Jc (D : Operator (Fin n)) (K z : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  φ.j (exitT D (regularD n K) (regularA n K) K i w) - φ.j z

private lemma good_Jc (g : Geometry D K) (z : ℝ) (i : Fin n) : Good (φ.Jc D K z i) :=
  (exit_good' g φ.hj i).sub (Good.const _)

private lemma square_Jc (g : Geometry D K) (ga : Geometry A K) (h : φ.Smooth z) :
    (∑ i, mean A K (fun w => φ.Jc D K z i w ^ 2)) ≤
      0.000002^2 * mean A K (R D K z) := by
  rw [← mean_sum ga (fun i => good_sq (φ.good_Jc g z i)),← mean_mul]
  apply mono ga (good_sum fun i => good_sq (φ.good_Jc g z i))
    ((Good.const _).mul (good_R g z))
  intro w hw
  unfold R Jc
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (h.j _ (exitT_bounds g.signed g.pos hw i) _ h.center) 2

private lemma Jlarge (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₁ : Moments s D K z) (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hq : s.b.q₀ ^ 2 ≤ Q) :
    (∑ i, (φ.jMean D K i - φ.jMean (0 : Operator (Fin n)) K i)^2) ≤ s.b.cj^2 * Q := by
  have aux {A : Operator (Fin n)} (ga : Geometry A K) (hm : Moments s A K z) :
      ∑ i, (φ.jMean A K i - φ.j z)^2 ≤ 0.000002^2 * s.m₂^2 := by
    refine le_trans ?_ ((φ.square_Jc ga ga h).trans
      (mul_le_mul_of_nonneg_left hm.two (sq_nonneg _)))
    refine sum_le_sum fun i _ => ?_
    have ht := second ga (φ.good_Jc ga z i)
    unfold Jc at ht
    rw [mean_sub ga (exit_good' ga φ.hj i) (Good.const _),mean_const ga] at ht
    exact ht
  have ht : 4*(0.000002^2 * s.m₂^2) ≤ s.b.cj^2 * s.b.q₀^2 := by
    cases s <;> norm_num [Strip.m₂,Strip.b]
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
  have he := add_le_add (aux g h₁) (aux (reg hs) h₀)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring))
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => by
    linarith only [sq_nonneg (φ.jMean D K i + φ.jMean (0 : Operator (Fin n)) K i - 2*φ.j z)]

private lemma Jsmall (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₁ : Moments s D K z) (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hreg : Control s (0 : Operator (Fin n)) K c t)
    (hq : Q ≤ s.b.q₀ ^ 2) (hsq : Small s D K) :
    (∑ i, (φ.jMean D K i - φ.jMean (0 : Operator (Fin n)) K i)^2) ≤ s.b.cj^2 * Q := by
  have g₀ := reg hs
  let f := φ.Jc D K z
  let a := φ.Jc (0 : Operator (Fin n)) K z
  let u := fun i => mean D K (f i) - mean 0 K (f i)
  let v := fun i => mean 0 K (f i) - mean 0 K (a i)
  have hf (i) : Good (f i) := φ.good_Jc g z i
  have ha (i) : Good (a i) := φ.good_Jc g₀ z i
  have hdiff (i) : φ.jMean D K i - φ.jMean (0 : Operator (Fin n)) K i = u i + v i := by
    unfold u v f a Jc
    rw [mean_sub g (exit_good' g φ.hj i) (Good.const _),mean_const g,
      mean_sub g₀ (exit_good' g₀ φ.hj i) (Good.const _),mean_const g₀]
    unfold jMean
    ring
  have hu : ∑ i, u i^2 ≤ hellingerSq ρ τ * (2*(0.000002^2*s.m₂^2 + 0.000002^2*23)) := by
    have h₁' := (φ.square_Jc g g h).trans (mul_le_mul_of_nonneg_left h₁.two (sq_nonneg _))
    have h₀' := (φ.square_Jc g g₀ h).trans
      (mul_le_mul_of_nonneg_left (R_second g hs h₀ hq hsq) (sq_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add h₁' h₀') (by norm_num)) (integral_nonneg fun _ => sq_nonneg _))
    rw [← sum_add_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun i _ => observable_hellinger (law g D) (law g₀ D)
      (mean_int g (hf i)) (mean_int g₀ (hf i)) (mean_int g (good_sq (hf i)))
      (mean_int g₀ (good_sq (hf i))) (Filter.Eventually.of_forall fun _ => le_rfl)
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  have hv : ∑ i, v i^2 ≤ 0.000002^2*(6.25*Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H_second g hs hsq) (sq_nonneg _))
    unfold Exterior.H
    rw [mean_sum g₀ (fun i => good_sq (good_h D hs i)),mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold v
    rw [← mean_sub g₀ (hf i) (ha i),← mean_mul]
    refine (second g₀ ((hf i).sub (ha i))).trans (mono g₀
      (good_sq ((hf i).sub (ha i))) ((Good.const _).mul (good_sq (good_h D hs i))) ?_)
    intro w hw
    unfold f a Jc
    rw [sub_sub_sub_cancel_right]
    have hh := (h.j _ (exitT_bounds g.signed g.pos hw i) _ (exitT_bounds g₀.signed g₀.pos hw i)).trans
      (mul_le_mul_of_nonneg_left (exitT_comparison g.signed hd.le he g.pos hw i).1 (by norm_num))
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hnum : 2*(0.53*(2*(0.000002^2*s.m₂^2 + 0.000002^2*23))+0.000002^2*6.25) ≤
      s.b.cj^2 := by cases s <;> norm_num [Strip.b,Strip.m₂]
  have hd' := mul_le_mul_of_nonneg_right (HD hs g hreg)
    (show 0 ≤ 2*(0.000002^2*s.m₂^2 + 0.000002^2*23) by positivity)
  simp_rw [hdiff]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add (hu.trans hd') hv)
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_)
  · rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (u i-v i)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hnum (law g D).nonneg)

private def L (D : Operator (Fin n)) (K z : ℝ) (w : Fin n → ℝ) :=
  ∑ i, (φ.F (exitT D (regularD n K) (regularA n K) K i w) - φ.F z)

private def G (D A : Operator (Fin n)) (K : ℝ) (w : Fin n → ℝ) :=
  ∑ i, φ.g (exitT A (regularD n K) (regularA n K) K i w) * D w i

private lemma good_L (g : Geometry D K) (z : ℝ) : Good (φ.L D K z) :=
  good_sum fun i => (exit_good' g φ.hF i).sub (Good.const _)

private lemma L_nonneg (g : Geometry D K) (h : φ.Smooth z) {w : Fin n → ℝ} (hw : 0 ≤ w) :
    0 ≤ φ.L D K z w := sum_nonneg fun i _ => (h.f _ (exitT_bounds g.signed g.pos hw i)).1

private lemma L_cost (g : Geometry D K) (h : φ.Smooth z) (hm : Moments s D K z) :
    0 ≤ mean D K (φ.L D K z) ∧ mean D K (φ.L D K z) ≤ 0.0000015 * s.m₂^2 := by
  have hh := mono g (φ.good_L g z) ((Good.const 0.0000015).mul (good_R g z)) (by
    intro w hw
    unfold R L
    rw [mul_sum]
    exact sum_le_sum fun i _ => (h.f _ (exitT_bounds g.signed g.pos hw i)).2)
  rw [mean_mul] at hh
  refine ⟨?_,hh.trans (mul_le_mul_of_nonneg_left hm.two (by norm_num))⟩
  rw [← mean_const g 0]
  exact mono g (Good.const _) (φ.good_L g z) fun _ hw => φ.L_nonneg g h hw

private lemma G_meas (g : Geometry A K) (D : Operator (Fin n)) : Measurable (φ.G D A K) :=
  Finset.measurable_fun_sum _ fun i _ => (exit_good' g φ.hg i).meas.mul
    ((continuous_apply i).comp D.continuous_of_finiteDimensional).measurable

private lemma G_square (ga : Geometry A K) (D : Operator (Fin n)) (h : φ.Smooth z)
    {w : Fin n → ℝ} (hw : 0 ≤ w) :
    φ.G D A K w ^2 ≤ 0.000002^2 * R A K z w * deformationSq D w := by
  refine (sum_mul_sq_le_sq_mul_sq univ
    (fun i => φ.g (exitT A d₀ a₀ K i w)) (D w)).trans
      (mul_le_mul_of_nonneg_right ?_ (deformationSq_nonneg D w))
  unfold R
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := h.g _ (exitT_bounds ga.signed ga.pos hw i) _ h.center
  rw [h.g0,sub_zero] at hh
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

private lemma G_data (g : Geometry D K) (ga : Geometry A K) (h : φ.Smooth z) :
    Integrable (fun w => φ.G D A K w * ρ w) μ ∧
    mean D K (φ.G D A K)^2 ≤ 0.000002^2 * mean D K (R A K z) * Q := by
  have he := cs g (φ.G_meas ga D) (mean_int g ((Good.const (0.000002^2)).mul (good_R ga z)))
    (law g D).second (fun w hw => ⟨mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _),deformationSq_nonneg _ _,φ.G_square ga D h hw⟩)
  rw [mean_mul,show mean D K (deformationSq D) = Q from (law g D).value] at he
  exact he

private lemma G_second (g : Geometry A K) (gd : Geometry D K) (z : ℝ)
    (B : Operator (Fin n)) :
    let Z := fun w => 0.000002^2 * R D K z w * deformationSq B w
    Integrable (fun w => Z w * density (gram A d₀ a₀) K w) μ ∧
      mean A K Z ^2 ≤ 0.000002^4 * mean A K (fun w => R D K z w ^2) *
        (12*(energy (gram A d₀ a₀) K B)^2) := by
  intro Z
  have hf := gram_fourth g.signed g.pos (by simpa using g.hn) B
  have he := cs g (X := Z)
    ((measurable_const.mul (good_R gd z).meas).mul (deformationSq_continuous B).measurable)
    (mean_int g ((Good.const (0.000002^4)).mul (good_sq (good_R gd z)))) hf.1
    (fun w _ => ⟨by positivity,sq_nonneg _,by unfold Z; exact le_of_eq (by ring)⟩)
  rw [mean_mul] at he
  have hp : 0 ≤ mean A K (fun w => R D K z w ^ 2) :=
    integral_nonneg fun w => mul_nonneg (sq_nonneg _) ((law g B).pos w).le
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left hf.2 (by positivity))⟩

private lemma loss_id (g : Geometry D K) (hs : s.Covers n K) (z : ℝ) :
    radialScale n * φ.loss D K =
      radialScale n * (mean D K (φ.L D K z) - mean 0 K (φ.L (0 : Operator (Fin n)) K z)) +
        mean D K (φ.G D D K) := by
  let V := fun w => ∑ i, φ.g (exitT D d₀ a₀ K i w) * D (angularW D d₀ a₀ K w) i
  have hi (i) : Good (fun w => φ.g (exitT D d₀ a₀ K i w)*D (angularW D d₀ a₀ K w) i) :=
    (exit_good' g φ.hg i).mul (angular_good g ((continuous_apply i).comp D.continuous_of_finiteDimensional))
  have hv : Good V := good_sum hi
  have hrad : mean D K (φ.G D D K) = radialScale n * mean D K V := by
    refine Eq.trans ?_ (signed_radial_first_moment g.signed g.hn g.pos hv.meas hv.scale (mean_int g hv))
    apply integral_congr_ae
    filter_upwards [ae_pos] with w hw
    have he : radialFactor D d₀ a₀ K w • D (angularW D d₀ a₀ K w) = D w := by
      rw [← map_smul,radial_smul_angularW g.signed g.hn g.pos hw]
    rw [← mul_assoc]
    unfold G V
    rw [← he,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hh (i) : mean D K (φ.diag D K i) =
      mean D K (fun w => φ.F (exitT D d₀ a₀ K i w) - φ.F z) + φ.F z +
      mean D K (fun w => φ.g (exitT D d₀ a₀ K i w)*D (angularW D d₀ a₀ K w) i) := by
    rw [mean_sub g (exit_good' g φ.hF i) (Good.const _),mean_const g,sub_add_cancel]
    exact mean_add g (exit_good' g φ.hF i) (hi i)
  have g₀ := reg hs
  have hh₀ (i) : mean 0 K (φ.diag (0 : Operator (Fin n)) K i) =
      mean 0 K (fun w => φ.F (exitT (0 : Operator (Fin n)) d₀ a₀ K i w) - φ.F z) + φ.F z := by
    rw [mean_sub g₀ (exit_good' g₀ φ.hF i) (Good.const _),mean_const g₀,sub_add_cancel]
    unfold diag
    simp only [LinearMap.zero_apply,Pi.zero_apply,mul_zero,add_zero]
  rw [hrad]
  unfold loss L V
  rw [mean_sum g hi,mean_sum g (fun i => (exit_good' g φ.hF i).sub (Good.const _)),
    mean_sum g₀ (fun i => (exit_good' g₀ φ.hF i).sub (Good.const _))]
  simp only [hh,hh₀,sum_add_distrib]
  ring

private lemma Llarge (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₁ : Moments s D K z) (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hq : s.b.q₀^2 ≤ Q) : -(s.b.cL*Q) ≤ φ.loss D K := by
  have hnum : 0 < s.b.q₀ ∧ 0 < s.m₂ ∧ 0 < s.b.cL ∧
      0.0000015*s.m₂^2+0.0000021*s.m₂*s.b.q₀ ≤ s.b.cL*s.b.q₀^2 := by
    cases s <;> norm_num [Strip.b,Strip.m₂]
  obtain ⟨hp,hm,hl,hn⟩ := hnum
  have hE : 0 ≤ Q := (law g D).nonneg
  have hcost : 0.0000021*s.m₂*Q + 0.0000015*s.m₂^2*s.b.q₀ ≤ s.b.cL*Q*s.b.q₀ := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right hn hE,mul_le_mul_of_nonneg_left hq (sq_nonneg s.m₂)]
  have hσ := sigma hs
  have hpσ : 0 < radialScale n := (by norm_num : (0:ℝ)<40/41).trans_le hσ
  have hG := (φ.G_data g g h).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁.two (sq_nonneg _)) hE)
  have hg : |mean D K (φ.G D D K) * s.b.q₀| ≤ 0.000002*s.m₂*Q := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hG (sq_nonneg s.b.q₀),
      mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg s.m₂) hE)]
  have hgc : -(radialScale n*(0.0000021*s.m₂*Q)) ≤ mean D K (φ.G D D K)*s.b.q₀ := by
    linarith only [(abs_le.mp hg).1,mul_le_mul_of_nonneg_right hσ (mul_nonneg hm.le hE),
      mul_nonneg hm.le hE]
  have hl' := (φ.L_cost g h h₁).1
  have hl₀ := (φ.L_cost (reg hs) h h₀).2
  apply le_of_mul_le_mul_left _ hpσ
  rw [φ.loss_id g hs z]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hgc,mul_le_mul_of_nonneg_left hcost hpσ.le,
    mul_le_mul_of_nonneg_left (sub_le_sub hl₀ hl') (mul_pos hpσ hp).le]

private lemma G_base (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z) :
    Integrable (fun w => φ.G D 0 K w * τ w) μ ∧
      |mean 0 K (φ.G D 0 K)| ≤ 0.000006*(∑ i,D 1 i) := by
  have g₀ := reg hs
  obtain ⟨hn,_,_,hd,_,ha,_⟩ := hs.bounds
  have hu := U_nonneg g hs
  have hb (w : Fin n → ℝ) (hw : 0 ≤ w) (i) :
      |exitField 0 d₀ a₀ K φ.g w i| ≤ 0.000002 := by
    have ht := exitT_bounds g₀.signed g.pos hw i
    have hg := h.g _ ht _ h.center
    rw [h.g0,sub_zero] at hg
    exact hg.trans (mul_le_of_le_one_right (by norm_num) (abs_le.mpr
      ⟨by linarith [ht.1,h.center.2],by linarith [ht.2,h.center.1]⟩))
  have hh := regular_average_bound g₀.signed (by linarith) g.pos hd ha g.diag hu
    (exitField_measurable 0 d₀ a₀ K φ.hg.measurable)
    (fun σ w _ i => exitField_perm d₀ a₀ K φ.g σ w i) hb
  refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right ?_ hu)⟩
  have hk : √(K/d₀) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hd).mpr
    (by linarith [(lower_d hs).1,(lower_d hs).2])⟩
  linarith only [hk]

private lemma G_arg (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (hsq : Small s D K) :
    Integrable (fun w => φ.G D D K w * τ w) μ ∧
      |mean 0 K (φ.G D D K) - mean 0 K (φ.G D 0 K)| ≤ 0.000008*Q := by
  have g₀ := reg hs
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  have hh := cs g₀ ((φ.G_meas g D).fun_sub (φ.G_meas g₀ D))
    (mean_int g₀ ((Good.const (0.000002^2)).mul (good_H D hs))) (law g₀ D).second (by
      intro w hw
      refine ⟨mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _),
        deformationSq_nonneg _ _,?_⟩
      unfold G
      rw [← sum_sub_distrib]
      simp only [← sub_mul]
      refine (sum_mul_sq_le_sq_mul_sq univ _ (D w)).trans
        (mul_le_mul_of_nonneg_right ?_ (deformationSq_nonneg D w))
      unfold Exterior.H
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hv := (h.g _ (exitT_bounds g.signed g.pos hw i) _ (exitT_bounds g₀.signed g₀.pos hw i)).trans
        (mul_le_mul_of_nonneg_left (exitT_comparison g.signed hd.le he g.pos hw i).1 (by norm_num))
      simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
  have hb := (φ.G_base g hs h).1
  have hi : Integrable (fun w => φ.G D D K w * τ w) μ := by
    refine (hh.1.add hb).congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.add_apply,sub_mul,sub_add_cancel]
  have hdiff : mean 0 K (fun w => φ.G D D K w - φ.G D 0 K w) =
      mean 0 K (φ.G D D K) - mean 0 K (φ.G D 0 K) := by
    simp only [mean,sub_mul,integral_sub hi hb]
  have hQ : 0 ≤ Q := (law g D).nonneg
  refine ⟨hi,abs_le_of_sq_le_sq ?_ (by positivity)⟩
  have ht := hh.2
  rw [hdiff,mean_mul,show mean 0 K (deformationSq D) = Q₀ from (law g₀ D).value] at ht
  refine ht.trans ?_
  have hv := mul_le_mul (H_second g hs hsq) (ratio g hsq) (law g₀ D).nonneg
    (by positivity : 0 ≤ 6.25*Q)
  linarith only [hv,sq_nonneg Q]

private lemma G_law (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₁ : Moments s D K z) (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hreg : Control s (0 : Operator (Fin n)) K c t)
    (hq : Q ≤ s.b.q₀ ^ 2) (hsq : Small s D K) :
    |mean D K (φ.G D D K) - mean 0 K (φ.G D D K)| ≤ 0.000066*Q := by
  have g₀ := reg hs
  have hE : 0 ≤ Q := (law g D).nonneg
  let Z := fun w => 0.000002^2 * R D K z w * deformationSq D w
  have ha := G_second g g z D
  have hb := G_second g₀ g z D
  have hZ : mean D K Z ≤ 0.0000000005 * Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine ha.2.trans ?_
    change _ * (12*Q^2) ≤ _
    linarith only [mul_le_mul_of_nonneg_right h₁.four (sq_nonneg Q),sq_nonneg Q]
  have hZ₀ : mean 0 K Z ≤ 0.00000000354 * Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine hb.2.trans ?_
    have hu := R_four g hs h₀ hq (H_four g hs hsq)
    have he := pow_le_pow_left₀ (law g₀ D).nonneg (ratio g hsq) 2
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg Q₀),he,sq_nonneg Q]
  have he := observable_hellinger (law g D) (law g₀ D) (φ.G_data g g h).1
    (φ.G_arg g hs h hsq).1 ha.1 hb.1 (ae_pos.mono fun _ hw => φ.G_square g D h hw)
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine he.trans ?_
  have hh : 0 ≤ hellingerSq ρ τ := integral_nonneg fun _ => sq_nonneg _
  have hle := mul_le_mul_of_nonneg_left (add_le_add hZ hZ₀) hh
  change hellingerSq ρ τ * (2*(mean D K Z + mean 0 K Z)) ≤ _
  linarith only [hle,mul_le_mul_of_nonneg_right (HD hs g hreg) hE,sq_nonneg Q]

private lemma L_change (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hq : Q ≤ s.b.q₀ ^ 2) (hsq : Small s D K) :
    mean 0 K (fun w => (φ.L D K z w - φ.L 0 K z w)^2) ≤ 0.0000000105 * Q := by
  have g₀ := reg hs
  obtain ⟨_,_,_,hd,_,_,_,he,_⟩ := hs.bounds
  let X := R (0 : Operator (Fin n)) K z
  let Y := Exterior.H D K
  have hx : Good X := good_R g₀ z
  have hy : Good Y := good_H D hs
  have hh (w : Fin n → ℝ) (hw : 0 ≤ w) :
      (φ.L D K z w - φ.L 0 K z w)^2 ≤ 0.00000000001125 * (X w*Y w+Y w^2) := by
    let v := fun i => |exitT 0 d₀ a₀ K i w - z|
    let u := fun i => |exitH D d₀ a₀ i w|
    let a := ∑ i, v i * u i
    have hc : a^2 ≤ X w*Y w := by
      simpa only [sq_abs,X,R,Y,Exterior.H,a,v,u] using sum_mul_sq_le_sq_mul_sq univ v u
    have hb : |φ.L D K z w - φ.L 0 K z w| ≤ 0.000003*a + 0.0000015*Y w := by
      unfold L Y Exterior.H a
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [sub_sub_sub_cancel_right]
      have hr := (exitT_comparison g.signed hd.le he g.pos hw i).1
      refine (h.diff _ (exitT_bounds g.signed g.pos hw i) _
        (exitT_bounds g₀.signed g.pos hw i)).trans ?_
      have ht := mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hr
        (by norm_num : (0:ℝ) ≤ 0.0000015)) (0.000003*v i)) hr (abs_nonneg _)
        (by unfold v; positivity)
      unfold v u at *
      refine ht.trans_eq ?_
      rw [add_mul,mul_assoc 0.0000015,← sq,sq_abs,mul_assoc]
    linarith only [hc,pow_le_pow_left₀ (abs_nonneg _) hb 2,sq_abs (φ.L D K z w - φ.L 0 K z w),
      sq_nonneg (a-2*Y w)]
  have hh' := mono g₀ (good_sq ((φ.good_L g z).sub (φ.good_L g₀ z)))
    ((Good.const _).mul ((hx.mul hy).add (good_sq hy))) hh
  rw [mean_mul, mean_add g₀ (hx.mul hy) (good_sq hy)] at hh'
  have hxy := (cs g₀ (hx.mul hy).meas (mean_int g₀ (good_sq hx)) (mean_int g₀ (good_sq hy))
    (fun w _ => ⟨sq_nonneg _,sq_nonneg _,le_of_eq (mul_pow _ _ 2)⟩)).2
  have hQ : 0 ≤ Q := (law g D).nonneg
  have hY : mean 0 K (fun w => Y w^2) ≤ 625*Q^2 := H_four g hs hsq
  have hx' : mean 0 K (fun w => X w^2) ≤ 6^4 := h₀.four
  have hy' : 0 ≤ mean 0 K (fun w => Y w^2) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) ((law g₀ D).pos _).le
  have hxy' : mean 0 K (fun w => X w*Y w) ≤ 900*Q := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hxy.trans ((mul_le_mul hx' hY hy' (by norm_num)).trans_eq (by ring))
  have hsmall : s.b.q₀^2 ≤ 0.04 := by cases s <;> norm_num [Strip.b]
  linarith only [hh',hxy',hQ,hY,mul_le_mul_of_nonneg_left (hq.trans hsmall) hQ]

private lemma L_args (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (hsq : Small s D K) :
    mean 0 K (φ.L (0 : Operator (Fin n)) K z) - mean 0 K (φ.L D K z) ≤
      0.000019*Q + 0.000002*(∑ i,D 1 i) := by
  obtain ⟨a,hm,hb⟩ := h.support
  obtain ⟨hn,_,_,hd,_,ha,_,he,_⟩ := hs.bounds
  have g₀ := reg hs
  let f := fun y => a y*y/30000
  let P := exitField (0 : Operator (Fin n)) d₀ a₀ K f
  let Y := fun w => ∑ i, P w i * exitH D d₀ a₀ i w
  have hf : Measurable f := (hm.mul measurable_id).div_const _
  have hP (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : |f y| ≤ eps := by
    unfold f
    rw [abs_div,abs_mul,abs_of_nonneg hy.1,abs_of_pos (by norm_num : (0:ℝ)<30000)]
    exact (div_le_div_of_nonneg_right (mul_le_mul (hb y hy).1 hy.2 hy.1 (by norm_num))
      (by norm_num : (0:ℝ) ≤ 30000)).trans_eq (by norm_num [eps])
  have hY : Good Y := good_sum fun i => (exit_good g₀ hf hP i).mul (good_h D hs i)
  have hu := U_nonneg g hs
  have hlin := (linear_exit_average g₀.signed (by linarith) g.pos hd ha g.diag hu
    (exitField_measurable 0 d₀ a₀ K hf) (exitField_perm d₀ a₀ K f)
    (fun w hw i => hP _ (exitT_bounds g₀.signed g.pos hw i))).2
  have hl : 15000*mean 0 K Y ≤ 0.000002*(∑ i,D 1 i) := by
    have hcoef : eps / d₀ ≤ 0.000000000125 := (div_le_iff₀ hd).mpr (by
      unfold eps; linarith only [(lower_d hs).1])
    have ht : mean 0 K Y ≤ 0.000000000125*(∑ i,D 1 i) :=
      ((le_abs_self _).trans hlin).trans (mul_le_mul_of_nonneg_right hcoef hu)
    linarith only [ht,hu]
  have hh := mono g₀ ((φ.good_L g₀ z).sub (φ.good_L g z))
    (((Good.const 15000).mul hY).add ((Good.const 0.000003).mul (good_H D hs))) (by
      intro w hw
      unfold L Y Exterior.H
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [sub_sub_sub_cancel_right]
      let x := exitT D d₀ a₀ K i w
      let y := exitT 0 d₀ a₀ K i w
      let u := exitH D d₀ a₀ i w
      have hy := exitT_bounds g₀.signed g.pos hw i
      have hv : |a y * (x-y+y*u/2)| ≤ 0.000003*u^2 := by
        rw [abs_mul]
        exact mul_le_mul (hb y hy).1 (exitT_comparison g.signed hd.le he g.pos hw i).2
          (abs_nonneg _) (by norm_num)
      change φ.F y - φ.F x ≤ 15000 * (a y*y/30000 * u) + 0.000003*u^2
      have hv' : a y*(x-y) ≤ φ.F x - φ.F y := (hb y hy).2 _ (exitT_bounds g.signed g.pos hw i)
      linarith only [hv',(abs_le.mp hv).1])
  rw [mean_sub g₀ (φ.good_L g₀ z) (φ.good_L g z),mean_add g₀ ((Good.const _).mul hY)
    ((Good.const _).mul (good_H D hs)),mean_mul,mean_mul] at hh
  have hE : 0 ≤ Q := (law g D).nonneg
  linarith only [hh,hl,H_second g hs hsq,hE]

private lemma L_law (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (h₀ : Moments s (0 : Operator (Fin n)) K z)
    (hreg : Control s (0 : Operator (Fin n)) K c t)
    (hq : Q ≤ s.b.q₀ ^ 2) (hsq : Small s D K) :
    mean 0 K (φ.L (0 : Operator (Fin n)) K z) - mean D K (φ.L D K z) ≤
      0.00021*Q + 0.00002*(∑ i,D 1 i) := by
  have g₀ := reg hs
  let V := φ.L (0 : Operator (Fin n)) K z
  let U := φ.L D K z
  have hv : Good V := φ.good_L g₀ z
  have hu : Good U := φ.good_L g z
  have hp (w) (hw : 0 ≤ w) : 0 ≤ V w := φ.L_nonneg g₀ h hw
  have he (σ : Equiv.Perm (Fin n)) w (_ : 0 ≤ w) : V (fun i => w (σ i)) = V w := by
    let f := fun y => φ.F y - φ.F z
    change (∑ i, exitField 0 d₀ a₀ K f (fun i => w (σ i)) i) = ∑ i, exitField 0 d₀ a₀ K f w i
    simp only [exitField_perm,Equiv.sum_comp]
  have hl := φ.L_cost g₀ h h₀
  have hh := log_lower g hs hsq hv hp he ⟨hl.1,hl.2.trans
    (by cases s <;> norm_num [Strip.m₂])⟩
  have hr := tilted_transfer (law g D) (law g₀ D) (by norm_num : (0:ℝ) < 0.00016)
    (U := U) (V := V) (ae_pos.mono fun _ hw => φ.L_nonneg g h hw)
    (ae_pos.mono hp) (mean_int g hu) (mean_int g₀ hu) hh.1 (mean_int g₀ (good_sq (hu.sub hv)))
  change 0.00016*(mean 0 K U + _ - mean D K U) ≤
    0.00016^2*hellingerSq ρ τ + mean 0 K (fun w => (U w - V w)^2) at hr
  have hE : 0 ≤ Q := (law g D).nonneg
  have hlog := hh.2
  unfold U V at hr hlog
  linarith only [hlog,hr,hE,U_nonneg g hs,HD hs g hreg,φ.L_change g hs h h₀ hq hsq,
    φ.L_args g hs h hsq]

/-- (C8) on the normalized signed orthant, with no law-comparison
hypotheses. The two input centroids come from `Exterior.controls`. -/
theorem transport (g : Geometry D K) (hs : s.Covers n K) (h : φ.Smooth z)
    (hc : Center s n K c t) (hz : |z-tangentRoot n K t| ≤ s.err/n)
    (h₁ : Control s D K c t) (h₀ : Control s (0 : Operator (Fin n)) K c t) :
    φ.Transport s D K := by
  have h₁' := moments g hs hc h₁ hz
  have h₀' := moments (reg hs) hs hc h₀ hz
  by_cases hq : Q ≤ s.b.q₀^2
  · have hsq := (change hs g.signed g.symm g.diag h₀.low).2 hq
    refine ⟨φ.Jsmall g hs h h₁' h₀' h₀ hq hsq,?_⟩
    rw [eta,ite_eq_left hq]
    have hσ := sigma hs
    have hpσ : 0 < radialScale n := (by norm_num : (0:ℝ)<40/41).trans_le hσ
    apply le_of_mul_le_mul_left _ hpσ
    rw [φ.loss_id g hs z]
    have hu := U_nonneg g hs
    have hE : 0 ≤ Q := (law g D).nonneg
    have hG := (abs_le.mp (φ.G_law g hs h h₁' h₀' h₀ hq hsq)).1
    have hG' := (abs_le.mp (φ.G_arg g hs h hsq).2).1
    have hG₀ := (abs_le.mp (φ.G_base g hs h).2).1
    have hL := mul_le_mul_of_nonneg_left (φ.L_law g hs h h₀' h₀ hq hsq) hpσ.le
    have hcL : 0.00031 ≤ s.b.cL := by cases s <;> norm_num [Strip.b]
    linarith only [hG,hG',hG₀,hL,hu,hE,mul_le_mul_of_nonneg_right hσ hu,
      mul_le_mul_of_nonneg_right hσ hE,mul_le_mul_of_nonneg_right hcL (mul_nonneg hpσ.le hE)]
  refine ⟨φ.Jlarge g hs h h₁' h₀' (le_of_not_ge hq),?_⟩
  rw [eta,ite_eq_right hq,mul_zero,zero_mul,sub_zero]
  exact φ.Llarge g hs h h₁' h₀' (le_of_not_ge hq)

/-- Actual exterior comparison from scalar tests only. No upper bound
on dimension, no positivity assumption on off-diagonal entries. -/
theorem comparison (hs : s.Covers n K) (hc : Center s n K c t)
    (ht : φ.Tests s n K c t) (h : φ.Smooth z) (hz : |z-tangentRoot n K t| ≤ s.err/n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Module.Basis (Fin n) ℝ E} {r : ℝ} (hm : SignedCondition B r)
    (he : K = n*cos r^2) (hu : ∀ i, ‖B i‖ = 1) (hne : ¬ RegularChamber B K) :
    regularPrice n K < price (basisForm B) :=
  φ.strict_price hs hc ht hm he hu hne fun g h₁ h₀ _ => φ.transport g hs h hc hz h₁ h₀

section Derivatives
open Set

private lemma rise {F : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hf : Continuous F)
    (hd : ∀ u ∈ Ioo x y, ∃ p, HasDerivAt F p u ∧ 0 ≤ p) : F x ≤ F y := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hf.continuousOn _ _
    (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  · rw [interior_Icc]
    intro u hu
    obtain ⟨_,h,_⟩ := hd u hu
    exact h.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  obtain ⟨_,h,hp⟩ := hd u hu
  rwa [h.deriv]

private lemma lipschitz {F : ℝ → ℝ} (hf : Continuous F)
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, ∃ p, HasDerivAt F p u ∧ |p| ≤ 0.000002)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    |F x-F y| ≤ 0.000002*|x-y| := by
  suffices hh : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, a ≤ b →
      |F b-F a| ≤ 0.000002*|b-a| by
    rcases le_total x y with h | h
    · rw [abs_sub_comm,abs_sub_comm x]
      exact hh x hx y hy h
    exact hh y hy x hx h
  intro a ha b hb hab
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have h₁ := rise hab (F := fun u => 0.000002*u+F u) (by fun_prop) (by
    intro u hu
    obtain ⟨p,hp,hle⟩ := hd u ⟨ha.1.trans_lt hu.1,hu.2.trans_le hb.2⟩
    exact ⟨_,((hasDerivAt_id' u).const_mul _).add hp,by linarith only [(abs_le.mp hle).1]⟩)
  have h₂ := rise hab (F := fun u => 0.000002*u-F u) (by fun_prop) (by
    intro u hu
    obtain ⟨p,hp,hle⟩ := hd u ⟨ha.1.trans_lt hu.1,hu.2.trans_le hb.2⟩
    exact ⟨_,((hasDerivAt_id' u).const_mul _).sub hp,by linarith only [(abs_le.mp hle).2]⟩)
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

private lemma support_line {F a : ℝ → ℝ} (hf : Continuous F)
    (hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt F (a u) u)
    (ha : MonotoneOn a (Icc 0 1)) {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    a y*(x-y) ≤ F x-F y := by
  rcases le_total y x with h | h
  · have hh := rise h (F := fun u => F u - a y*u) (by fun_prop) (by
      intro u hu
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hy.1.trans_lt hu.1,hu.2.trans_le hx.2⟩
      exact ⟨_,(hd u hu').sub ((hasDerivAt_id' u).const_mul _),
        by linarith only [ha hy (Ioo_subset_Icc_self hu') hu.1.le]⟩)
    linarith only [hh]
  have hh := rise h (F := fun u => a y*u-F u) (by fun_prop) (by
    intro u hu
    have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_lt hu.1,hu.2.trans_le hy.2⟩
    exact ⟨_,((hasDerivAt_id' u).const_mul _).sub (hd u hu'),
      by linarith only [ha (Ioo_subset_Icc_self hu') hy hu.2.le]⟩)
  linarith only [hh]

/-- The derivative tests (C3) imply all the scalar increment bounds
used in transport. Only open-interval derivatives are needed. -/
theorem smooth_of_derivatives {a : ℝ → ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hg₀ : φ.g z = 0)
    (ha₀ : a z = 0) (ha : Continuous a)
    (hf : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt φ.F (a u) u)
    (hf' : ∀ u ∈ Ioo (0:ℝ) 1, ∃ p, HasDerivAt a p u ∧ 0 ≤ p ∧ p ≤ 0.000003)
    (hg : ∀ u ∈ Ioo (0:ℝ) 1, ∃ p, HasDerivAt φ.g p u ∧ |p| ≤ 0.000002)
    (hj : ∀ u ∈ Ioo (0:ℝ) 1, ∃ p, HasDerivAt φ.j p u ∧ |p| ≤ 0.000002) :
    φ.Smooth z := by
  have h₁ : MonotoneOn a (Icc 0 1) := by
    intro x hx y hy hxy
    apply rise hxy ha
    intro u hu
    obtain ⟨p,hp,hp₁,_⟩ := hf' u ⟨hx.1.trans_lt hu.1,hu.2.trans_le hy.2⟩
    exact ⟨p,hp,hp₁⟩
  have h₂ : MonotoneOn (fun u => 0.000003*u-a u) (Icc 0 1) := by
    intro x hx y hy hxy
    apply rise hxy (by fun_prop)
    intro u hu
    obtain ⟨p,hp,_,hp₂⟩ := hf' u ⟨hx.1.trans_lt hu.1,hu.2.trans_le hy.2⟩
    exact ⟨_,((hasDerivAt_id' u).const_mul _).sub hp,by linarith only [hp₂]⟩
  have h₃ {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      φ.F x - φ.F y ≤ a y*(x-y) + 0.0000015*(x-y)^2 := by
    have hF := φ.hF
    have ht := support_line (F := fun u => 0.0000015*u^2-φ.F u) (by fun_prop)
      (fun u hu => by
        convert (((hasDerivAt_id' u).pow 2).const_mul (0.0000015:ℝ)).sub (hf u hu) using 1
        norm_num; ring) h₂ hx hy
    linarith only [ht]
  have h₄ {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |a x| ≤ 0.000003*|x-z| := by
    rcases le_total x z with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos ((h₁ hx hz h).trans_eq ha₀)]
      linarith only [ha₀,h₂ hx hz h]
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (ha₀.ge.trans (h₁ hz hx h))]
    linarith only [ha₀,h₂ hz hx h]
  refine ⟨hz,hg₀,lipschitz φ.hg hg,lipschitz φ.hj hj,?_,?_,a,ha.measurable,?_⟩
  · intro x hx
    simpa only [ha₀,zero_mul,zero_add] using
      And.intro (support_line φ.hF hf h₁ hx hz) (h₃ hx hz)
  · intro x hx y hy
    have hh := abs_le.mp (show |a y*(x-y)| ≤ 0.000003*|y-z| * |x-y| by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right (h₄ hy) (abs_nonneg _))
    rw [add_mul,mul_assoc 0.0000015,← sq,sq_abs]
    exact abs_le.mpr ⟨by linarith only [hh.1,support_line φ.hF hf h₁ hx hy,sq_nonneg (x-y)],
      by linarith only [hh.2,h₃ hx hy]⟩
  intro y hy
  refine ⟨(h₄ hy).trans (mul_le_of_le_one_right (by norm_num) (abs_le.mpr ?_)),
    fun _ hx => support_line φ.hF hf h₁ hx hy⟩
  exact ⟨by linarith [hy.1,hz.2],by linarith [hy.2,hz.1]⟩
end Derivatives

end Fields
end SphericalCovering.AngularLoss.Exterior

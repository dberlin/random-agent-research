module

public import ExteriorConeWeight
public import ExteriorConeConvex
import all ExteriorConeIntegrate

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set Filter ConeTransfer
open scoped Classical

variable {s : Strip} {n : ℕ} {K T x Bm Bp Cm Cp Cd l m : ℝ} {φ : Fields}

def leftPlus (s : Strip) (n : ℕ) (K Bm Cp Cd : ℝ) (φ : Fields) (l m u : ℝ) :=
  (if s = .first then 0.67 else 0.78-0.22*(n*regularA n K)*m)*φ.C u +
    l*(0.09*√K*Cp + K/n*Cd - Bm + 0.005)

def leftMinus (s : Strip) (n : ℕ) (K Bp Cm : ℝ) (φ : Fields) (l m u : ℝ) :=
  if s = .first then l*(Bp+0.006) else
    -(0.78-0.22*(n*regularA n K)*m)*φ.C u + l*(Bp-0.09*√K*Cm+0.005)

lemma leftPlus_continuous : Continuous (leftPlus s n K Bm Cp Cd φ l m) := by
  have := φ.hC
  unfold leftPlus
  fun_prop

lemma leftMinus_continuous : Continuous (leftMinus s n K Bp Cm φ l m) := by
  have := φ.hC
  unfold leftMinus
  split_ifs <;> fun_prop

private lemma tilted_affine {U : ℝ → ℝ} (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hz : 0 < angularN n x / angularM n x) (hu : ZIntegrable n x U) (a b : ℝ) :
    zMean n x (fun y => a*U y+b) = a*zMean n x U+b := by
  have hi : IntegrableOn (fun y => angularZ n x y*b*angularKernel n x y) (Ioi 0) := by
    simpa only [mul_assoc] using Diagonal.integrable hn hx (f := fun z => z.1*b) (by fun_prop)
  have he (y : ℝ) : angularZ n x y*(a*U y+b)*angularKernel n x y =
      a*(angularZ n x y*U y*angularKernel n x y)+angularZ n x y*b*angularKernel n x y := by ring
  unfold ZIntegrable at hu
  calc
    _ = a*zMean n x U + zMean n x (fun _ => b) := by
      simp only [zMean,rayAverage,he,integral_add (hu.const_mul a) hi,integral_const_mul,
        add_div,mul_div_assoc]
    _ = _ := by rw [zMean_const hz]

private lemma b_average (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n)
    (hS : ∀ y, 0 < y → rayS n K T x y ∈ Icc (0:ℝ) 1)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, φ.b u ∈ Icc Bm Bp) :
    rayAverage n x (fun y => φ.b (rayS n K T x y)) ∈ Icc Bm Bp := by
  have hm := mass_pos_ray hn hx
  have hi : IntegrableOn (angularKernel n x) (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hf := φ.hb
  have hu : IntegrableOn (fun y => φ.b (rayS n K T x y)*angularKernel n x y) (Ioi 0) := by
    simpa only [rayS,rayY,mul_assoc] using Diagonal.integrable hn hx
      (f := fun z => φ.b (T*z.1+√K*z.2/n)) (by fun_prop)
  have hw (y : ℝ) : 0 ≤ angularKernel n x y :=
    rpow_nonneg (radicand_pos (sub_pos.mp (SignedTangent.rad_pos (by linarith) hx)) y).le _
  rw [rayAverage,mem_Icc,le_div_iff₀ hm,div_le_iff₀ hm,angularM,← integral_const_mul,
    ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hi.const_mul _) hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_le_mul_of_nonneg_right (hb _ (hS y hy)).1 (hw y)
  apply integral_mono_ae hu (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_le_mul_of_nonneg_right (hb _ (hS y hy)).2 (hw y)

/-- Separate the signed column expectation from the term tilted by `Z`.
The coefficient of the latter is independent of the integration variable. -/
private lemma aux_split (φ : Fields) (hn : 3 < (n:ℝ)) (hx : x ∈ SignedTangent.band n) :
    let S := rayS n K T x
    let X := fun y => √K*(x+y)*angularZ n x y*φ.C (S y)
    φ.aux s n K T x = rayAverage n x X - rayAverage n x (fun y => φ.b (S y)) +
      ((-x)*√K+s.b.theta*rayV n K T x)*rayAverage n x (fun y => angularZ n x y*φ.C (S y)) -
      φ.j T := by
  intro S X
  let w := angularKernel n x
  let a := (-x)*√K+s.b.theta*rayV n K T x
  have hm := mass_pos_ray hn hx
  have hi : IntegrableOn w (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hc := φ.hC
  have hb := φ.hb
  have hX : IntegrableOn (fun y => X y*w y) (Ioi 0) := by
    simpa only [X,S,w,rayS,rayY,mul_assoc,add_mul] using Diagonal.integrable hn hx
      (f := fun z => √K*(x*z.1+z.2)*φ.C (T*z.1+√K*z.2/n)) (by fun_prop)
  have hB : IntegrableOn (fun y => φ.b (S y)*w y) (Ioi 0) := by
    simpa only [S,w,rayS,rayY,mul_assoc] using Diagonal.integrable hn hx
      (f := fun z => φ.b (T*z.1+√K*z.2/n)) (by fun_prop)
  have hC : IntegrableOn (fun y => angularZ n x y*φ.C (S y)*w y) (Ioi 0) :=
    ZIntegrable.rayS hn hx hc
  calc
    _ = (∫ y in Ioi (0:ℝ), X y*w y - φ.b (S y)*w y + a*(angularZ n x y*φ.C (S y)*w y) -
        φ.j T*w y) / angularM n x := by
      rw [Fields.aux,rayAverage]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [X,S,w,a,rayY]
      ring
    _ = _ := by
      have hD : IntegrableOn (fun y => X y*w y - φ.b (S y)*w y) (Ioi 0) := hX.sub hB
      have hJ : IntegrableOn (fun y => X y*w y - φ.b (S y)*w y +
          a*(angularZ n x y*φ.C (S y)*w y)) (Ioi 0) := hD.add (hC.const_mul a)
      rw [integral_sub hJ (hi.const_mul _),
        integral_add hD (hC.const_mul a),integral_sub hX hB,
        integral_const_mul,integral_const_mul,sub_div,add_div,sub_div]
      have hj : φ.j T*(∫ y in Ioi (0:ℝ), w y)/angularM n x = φ.j T := mul_div_cancel_right₀ _ hm.ne'
      rw [hj,mul_div_assoc]
      rfl

private lemma divide_aux {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (A T θ X B C j : ℝ) :
    (X-B+(y+θ*(-y-A*T))*C-j)/(y*z) =
      (1-θ-θ*A*(T/y))*(C/z)+(1/(y*z))*(X-B-j) := by
  field_simp
  ring

private lemma aux_normalized (φ : Fields) (hs : s.Covers n K) (hx : x ∈ SignedTangent.band n)
    (hx₀ : x ≤ -2) :
    let S := rayS n K T x
    let X := fun y => √K*(x+y)*angularZ n x y*φ.C (S y)
    let m := T/((-x)*√K)
    φ.aux s n K T x / exitScale n K x =
      (1-s.b.theta-s.b.theta*(n*regularA n K)*m)*zMean n x (fun y => φ.C (S y)) +
      (1/exitScale n K x)*(rayAverage n x X - rayAverage n x (fun y => φ.b (S y)) - φ.j T) := by
  intro S X m
  have hk := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have hz := scale_pos hs hx hx₀
  have hy : 0 < (-x)*√K := mul_pos (by linarith) hk
  have hr : 0 < angularN n x/angularM n x := pos_of_mul_pos_right hz hy.le
  have hv : rayV n K T x = -((-x)*√K) - n*regularA n K*T := by
    rw [rayV,mul_sub,← mul_assoc,mul_div_cancel₀ _ hk.ne']
    ring
  have he := aux_split (s := s) (K := K) (T := T) φ (by linarith [hs.1]) hx
  dsimp only at he
  rw [he,hv,zMean]
  exact divide_aux hy hr _ _ _ _ _ _ _

private lemma first_coefficient (hs : Strip.first.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx₀ : x ≤ -2) : 0 ≤ 0.67-0.33*(n*regularA n K)*(T/((-x)*√K)) ∧
      0.67-0.33*(n*regularA n K)*(T/((-x)*√K)) ≤ 0.67 := by
  have hr : 1 ≤ √K := one_le_sqrt.mpr hs.2.1.le
  have h : 2 ≤ (-x)*√K := by
    simpa only [mul_one] using mul_le_mul (by linarith : 2 ≤ -x) hr zero_le_one (by linarith)
  have hK : K ≤ 3 := hs.2.2.2.trans (by norm_num [Strip.b])
  obtain ⟨_,_,_,hd,_,ha,_,hA,_⟩ := hs.bounds
  have hA' : (n:ℝ)*regularA n K ≤ 3 := by linarith
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  have h₁ : 0 < (-x)*√K := by linarith
  have h₂ : T/((-x)*√K) ≤ 1/2 := (div_le_iff₀ h₁).mpr (by linarith [hT.2])
  have h₃ := div_nonneg hT.1 h₁.le
  constructor <;> linarith only [mul_nonneg h₀ h₃,mul_le_mul hA' h₂ h₃ (by norm_num : (0:ℝ) ≤ 3)]

/-- The two oriented left-tail bounds. On the first strip the coefficient
of the tilted C field is nonnegative and the lower bound loses only 0.006. -/
theorem left_aux (φ : Fields) (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band n) (hx₀ : x ≤ -2)
    (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) (hj : |φ.j T| ≤ 0.005)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, φ.b u ∈ Icc Bm Bp)
    (hc : s = .first → ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ φ.C u)
    (hX : rayAverage n x (fun y => √K*(x+y)*angularZ n x y*φ.C (rayS n K T x y)) ∈
      Icc (if s = .first then -0.001 else 0.09*√K*Cm) (0.09*√K*Cp + K/n*Cd)) :
    let S := rayS n K T x
    let l := 1/exitScale n K x
    let m := T/((-x)*√K);
    -zMean n x (fun y => leftMinus s n K Bp Cm φ l m (S y)) ≤ φ.aux s n K T x / exitScale n K x ∧
    φ.aux s n K T x / exitScale n K x ≤ zMean n x (fun y => leftPlus s n K Bm Cp Cd φ l m (S y)) := by
  intro S l m
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hxx := sub_pos.mp (SignedTangent.rad_pos (by linarith) hx)
  have hS (y : ℝ) (hy : 0 < y) : S y ∈ Icc (0:ℝ) 1 := rayS_mem hs hT hxx hf hy.le
  have hz := negative_ratio hn hx hx₀
  have hz' := zero_lt_one.trans_le (hz.1.trans hz.2)
  have hl : 0 ≤ l := (one_div_pos.mpr (scale_pos hs hx hx₀)).le
  have hB := b_average hn hx hS hb
  have hi : ZIntegrable n x (fun y => φ.C (S y)) := .rayS hn hx φ.hC
  have he := aux_normalized (T := T) φ hs hx hx₀
  let X := rayAverage n x (fun y => √K*(x+y)*angularZ n x y*φ.C (S y))
  let B := rayAverage n x (fun y => φ.b (S y))
  have hp : l*(X-B-φ.j T) ≤ l*(0.09*√K*Cp+K/n*Cd-Bm+0.005) := by
    apply mul_le_mul_of_nonneg_left _ hl
    unfold X B S
    linarith only [hX.2,hB.1,(abs_le.mp hj).1]
  let C := zMean n x (fun y => φ.C (S y))
  change φ.aux s n K T x / exitScale n K x =
    (1-s.b.theta-s.b.theta*(n*regularA n K)*m)*C + l*(X-B-φ.j T) at he
  rw [he]
  by_cases h : s = .first
  · subst s
    have hC : 0 ≤ C := by
      apply div_nonneg _ hz'.le
      apply div_nonneg _ (mass_pos_ray hn hx).le
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (hc rfl _ (hS y hy)))
        (rpow_nonneg (radicand_pos hxx y).le _)
    have hm : -(l*(Bp+0.006)) ≤ l*(X-B-φ.j T) := by
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hl
      simp only [ite_true] at hX
      unfold X B S
      linarith only [hX.1,hB.2,(abs_le.mp hj).2]
    have hA := first_coefficient hs hT hx₀
    simp only [leftMinus,leftPlus,ite_true,zMean_const hz',tilted_affine hn hx hz' hi,Strip.b]
    change 0 ≤ 0.67-0.33*(n*regularA n K)*m ∧ 0.67-0.33*(n*regularA n K)*m ≤ 0.67 at hA
    unfold C
    constructor <;> linarith only [hm,hp,mul_nonneg hA.1 hC,mul_le_mul_of_nonneg_right hA.2 hC]
  have hm : -(l*(Bp-0.09*√K*Cm+0.005)) ≤ l*(X-B-φ.j T) := by
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [ite_eq_right h] at hX
    unfold X B S
    linarith only [hX.1,hB.2,(abs_le.mp hj).2]
  have hθ : s.b.theta = 0.22 := by
    cases s with
    | first => exact (h rfl).elim
    | second | third => rfl
  simp only [leftMinus,leftPlus,ite_eq_right h,tilted_affine hn hx hz' hi,hθ]
  unfold C
  constructor <;> linarith only [hm,hp]

end SphericalCovering.AngularLoss.Exterior.C16.Cone

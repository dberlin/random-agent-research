module

public import ChartAssembly

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartEarly
open Real Set ChartGaussian.Exit ChartRefine

/-! The two-variable exit test in the first five charts admits a scalar
certificate. In particular, for `R ≤ 3/4` the cut `max (R-M) 0` needs
neither bisection nor rounding. Larger radii and sharper entry caps can
use the two endpoint tests below. -/

variable {n : ℕ} {r u χ s R M k g t b θ : ℝ}

/-- The two terms in the denominator are controlled jointly by Young's
inequality, keeping the same product of coordinates as in the numerator. -/
private lemma norm_floor (hk : 0 ≤ k) (hm : 0 ≤ M)
    (hq : R^2 ≤ 2*(1+k)*(M+k)) (hb : b ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Icc (0:ℝ) 1) :
    (1+k)*(θ*b)-k ≤ Lstar R M b θ := by
  have hb₀ := hb.1
  have hx := sub_nonneg.mpr hb.2
  have hy := sub_nonneg.mpr hθ.2
  let x := (M+k)*(1-b)
  let y := (1+k)*(b*(1-θ))
  have h : R*b*√(2*(1-θ)*(1-b)) ≤ x+y := by
    apply le_of_sq_le_sq _ (by unfold x y; positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    have hq' := mul_le_mul hq (show b^2 ≤ b by nlinarith [hb.2]) (sq_nonneg _) (by positivity)
    have hxy : R^2*b^2*(2*(1-θ)*(1-b)) ≤ 4*x*y := by
      unfold x y
      linarith only [mul_le_mul_of_nonneg_right hq' (show 0 ≤ (1-θ)*(1-b) by positivity)]
    linarith only [hxy,sq_nonneg (x-y)]
  unfold x y at h
  unfold Lstar
  linarith only [h]

/-- Between the lower and upper numerator cuts the cross-multiplied
comparison is quadratic. It is either concave, or increasing there. -/
def margin (R M k t D : ℝ) := t^2*((1+k)*(D+M)^2-k*R^2)-R^2*D^2

private lemma margin_nonneg {a d e : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hd : d ∈ Icc a e) (hl : 0 ≤ margin R M k t a) (hu : 0 ≤ margin R M k t e) :
    0 ≤ margin R M k t d := by
  rcases le_total (R^2) (t^2*(1+k)) with h|h
  · have h' := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ ha hd.1 2))
    have h'' := mul_nonneg (show 0 ≤ t^2*(1+k)*M by positivity) (sub_nonneg.mpr hd.1)
    unfold margin at *
    linarith only [hl,h',h'']
  · rcases hd.1.eq_or_lt with rfl|had
    · exact hl
    have hde := sub_nonneg.mpr hd.2
    have hea := sub_pos.mpr (had.trans_le hd.2)
    apply nonneg_of_mul_nonneg_left _ hea
    have h' := mul_nonneg (mul_nonneg hde (sub_nonneg.mpr had.le)) (sub_nonneg.mpr h)
    have h'' := mul_nonneg h' hea.le
    unfold margin at *
    linarith only [mul_nonneg hl hde,mul_nonneg hu (sub_nonneg.mpr had.le),h'']

/-- A numerator no greater than `t²` already passes by the cap bound:
`(1+t²)² - 8 t² (1-t²) = (1-3t²)²`. -/
private lemma cap_small (hs : 0 ≤ s) (hs' : s ≤ 8/9) {d : ℝ} (hd : d ≤ t^2) :
    capBound s d ≤ t^2 := by
  refine (capBound_mono hs hs' (by norm_num) hd).trans ?_
  rw [capBound,max_eq_left (sq_nonneg _),div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (1-3*t^2))]

/-- A root-free two-endpoint test. `g` can be the projected entry bound
or simply one. Both inequalities concern only scalars, not exit points. -/
theorem exitEndpoints (hs : 1-cos r^2 ≤ s) (hs' : s ≤ 8/9) (hR : 0 ≤ R)
    (hm : 0 ≤ M) (hM : M ≤ (u-1)/(n-1:ℝ)) (hg : ge n χ ≤ g) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hq : R^2 ≤ 2*(1+k)*(M+k)) (hl : 0 ≤ margin R M k t (t^2))
    (hu : 0 ≤ margin R M k t (R*g-M)) : Test n r u χ R t := by
  refine ⟨ht,s,M,g,hs,by linarith,hM,hg,fun b hb θ hθ => ?_⟩
  let d := Dstar R M b θ g
  rcases le_or_gt d (t^2) with hd|hd
  · exact Or.inr (Or.inl (cap_small ((sub_nonneg.mpr (cos_sq_le_one r)).trans hs) hs' hd))
  have hpos := (sq_nonneg t).trans_lt hd
  have hdg : d ≤ R*g-M :=
    sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) hR) le_rfl
  have hdθ : d+M ≤ R*√(θ*b) := by
    unfold d Dstar
    rw [sub_add_cancel]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hR
  have hr := pos_of_mul_pos_left ((add_pos_of_pos_of_nonneg hpos hm).trans_le hdθ) (sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (add_nonneg hpos.le hm) hdθ 2
  rw [mul_pow,sq_sqrt (mul_nonneg hθ.1 hb.1)] at hsq
  have hcmp : d^2 ≤ t^2*Lstar R M b θ := by
    have h₁ : (1+k)*(d+M)^2-k*R^2 ≤ R^2*Lstar R M b θ := by
      linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+k by positivity),
        mul_le_mul_of_nonneg_left (norm_floor hk hm hq hb hθ) (sq_nonneg R)]
    have h₂ := margin_nonneg hm hk (sq_nonneg t) ⟨hd.le,hdg⟩ hl hu
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    unfold margin at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]
  have hL := pos_of_mul_pos_right ((pow_pos hpos 2).trans_le hcmp) (sq_nonneg t)
  exact Or.inr (Or.inr ⟨hL,by rw [max_eq_left hpos.le,div_le_iff₀ hL]; exact hcmp⟩)

private lemma margin_sq (ht : t ∈ Icc (0:ℝ) 1) (hm : 0 ≤ M) (hq : k*(1+t) ≤ 2*M) :
    0 ≤ margin (t+M) M k t (t^2) := by
  have ht₀ := ht.1
  have h := sub_nonneg.mpr hq
  have H : 0 ≤ (M*(1-t))^2 + (2*M*t + t^2*(1+t))*(2*M-k*(1+t)) := by positivity
  apply nonneg_of_mul_nonneg_left _ (show 0 < 1+t by positivity)
  unfold margin
  linarith only [mul_nonneg H (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2))]

/-- The least possible mean off-diagonal entry in each of the five
bands is positive, even at the paper's last mesh endpoint. -/
theorem range (hn : 41 ≤ n) (hn' : n ≤ 45)
    (hb : 1600*((n:ℝ) - capParameter n r) ≤ (directEnd n:ℝ)*n) (hu : capParameter n r ≤ u) :
    1-cos r^2 ≤ 8/9 ∧ 113/1000 ≤ (u-1)/(n-1:ℝ) := by
  have he : n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [directEnd,capParameter] at hb hu ⊢ <;> constructor <;> linarith

/-- For every point of the first five charts and every incident row norm,
no subdivisions are needed up to radius `3/4`. -/
theorem exitTest (hn : 41 ≤ n) (hn' : n ≤ 45)
    (hb : 1600*((n:ℝ) - capParameter n r) ≤ (directEnd n:ℝ)*n)
    (hu : capParameter n r ≤ u) (hR : R ∈ Icc (0:ℝ) (3/4)) :
    Test n r u χ R (max (R-(u-1)/(n-1:ℝ)) 0) := by
  obtain ⟨hs,hM⟩ := range hn hn' hb hu
  let M := (u-1)/(n-1:ℝ)
  have hm : 113/1000 ≤ M := hM
  have hg : ge n χ ≤ 1 := min_le_left _ _
  rcases le_total R M with he|he
  · refine ⟨le_max_right _ _,8/9,M,1,hs,by norm_num,le_rfl,hg,fun b _ θ _ => Or.inl ?_⟩
    unfold Dstar
    exact sub_nonpos.mpr ((mul_le_of_le_one_right hR.1 (min_le_right _ _)).trans he)
  rw [max_eq_left (sub_nonneg.mpr he)]
  have ht : R-M ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr he,by linarith [hR.2]⟩
  refine exitEndpoints hs le_rfl hR.1 (by linarith : 0 ≤ M) le_rfl hg ht.1
    (by norm_num : (0:ℝ) ≤ 27/200) ?_ ?_ ?_
  · linarith only [hm,pow_le_pow_left₀ hR.1 hR.2 2]
  · have h := margin_sq ht (by linarith : 0 ≤ M) (by linarith [hR.2] : 27/200*(1+(R-M)) ≤ 2*M)
    rwa [sub_add_cancel] at h
  · unfold margin
    change 0 ≤ (R-M)^2*((1+27/200)*(R*1-M+M)^2-27/200*R^2)-R^2*(R*1-M)^2
    exact le_of_eq (by ring)

/-- For arbitrary incoming radii one can instead use the cap estimate
at the upper endpoint of the signed numerator. -/
theorem exitCap (hs : 1-cos r^2 ≤ s) (hs' : s < 1) (hR : 0 ≤ R)
    (hM : M ≤ (u-1)/(n-1:ℝ)) (hg : ge n χ ≤ g) (ht : 0 ≤ t)
    (hc : capBound s (R*g-M) ≤ t^2) : Test n r u χ R t := by
  have hs₀ := (sub_nonneg.mpr (cos_sq_le_one r)).trans hs
  refine ⟨ht,s,M,g,hs,hs',hM,hg,fun b _ θ _ => Or.inr (Or.inl ?_)⟩
  exact (capBound_mono hs₀ le_rfl hs'
    (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) hR) le_rfl)).trans hc

/-- Pass a rounded cut directly to the next radius estimate. Only the
incoming radius, never the radius to be proved, enters either alternative. -/
theorem improve {h : ChartConcentration.Initial n r} {ρ S : ℝ}
    (hn : 41 ≤ n) (hn' : n ≤ 45)
    (hb : 1600*((n:ℝ) - capParameter n r) ≤ (directEnd n:ℝ)*n)
    (hu : capParameter n r ≤ u) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (prev : ChartAssembly.Radius h u ρ χ R)
    (cut : (R ≤ 3/4 ∧ R-(u-1)/(n-1:ℝ) ≤ t) ∨
      capBound (1-cos r^2) (R*ge n χ-(u-1)/(n-1:ℝ)) ≤ t^2)
    (step : ChartAssembly.Step h u ρ (-t) S) : ChartAssembly.Radius h u ρ χ S := by
  refine .improve prev ?_ step
  rcases cut with ⟨hr,he⟩|hc
  · obtain ⟨_,s,M,g,hs,hs',hm,hg,p⟩ := exitTest (χ := χ) hn hn' hb hu ⟨hR,hr⟩
    refine ⟨ht,s,M,g,hs,hs',hm,hg,fun b hb θ hθ => ?_⟩
    have hsq := pow_le_pow_left₀ (le_max_right _ (0:ℝ)) (max_le he ht) 2
    rcases p b hb θ hθ with hd|hd|⟨hl,hd⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl (hd.trans hsq))
    · exact Or.inr (Or.inr ⟨hl,hd.trans hsq⟩)
  · exact exitCap le_rfl ((range hn hn' hb hu).1.trans_lt (by norm_num)) hR le_rfl le_rfl ht hc

end SphericalCovering.ChartEarly

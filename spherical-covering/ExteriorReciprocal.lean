module

public import ExteriorLink

@[expose] public section

/-! # The reciprocal-square strip: link coefficients -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.LinkBounds
open ChartGaussian ChartGaussian.Dirichlet Indices Jensen

variable {d : ℕ} {K u : ℝ} {k : Coeff}

namespace Small

def c (d : ℕ) (K : ℝ) := 1+2*(2/5)*(ExteriorHigh.a (d+1) K+1-2*s (d+1) K)-(2/5)^2
def gain (d : ℕ) (K : ℝ) := c d K*w d K-8*(2/5)/(d-1:ℝ)

end Small

/-- The four comparisons in the normalization of the link inequality
next to half a right angle. Clipping the loss extends the test below `s=1/2`. -/
structure Small (d : ℕ) (K u : ℝ) (k : Coeff) : Prop where
  dim : 4 ≤ d
  strip : s (d+1) K ≤ 0.52
  trial : k.P = .reciprocal (2/5)
  base : k.L ≤ 1-peak d K*max 0 (slopeLoss d K u)
  sigma : k.Lσ ≤ Small.c d K*C d K*g₀ d K
  rho : k.Lρ*(d+1:ℕ) ≤ d*C d K*Small.gain d K
  mixed : 0 ≤ k.J

namespace Small
variable (g : Range (d+1) K u)
local notation "M" => law g.dpos (derivative g)
local notation "R₀" => regularLink d K
local notation "V₀" => (regularLink d K*peak d K)
local notation "N" => (d+1:ℕ)

private lemma weighted (f v : Fun d) : avg g.dpos (v*f) = law g.dpos v f := avg_eq _ _

/-- The derivative density is the original one divided by the affine
spread factor. This recovers the sharp complement from Jensen for the mass. -/
lemma affine_mass : M 1 + (1/eta d K)*M (center d) = V₀ := by
  have he : derivative g * 1 + (1/eta d K) • (derivative g * center d) =
      peak d K • weight g := by
    ext z
    have hp := g.zpos z
    have hs := scale_pos g
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.one_apply,smul_eq_mul]
    change weight g z*(d/2:ℝ)/regularZ N K z*1 +
      1/eta d K*(weight g z*(d/2:ℝ)/regularZ N K z*center d z) = _
    rw [peak]
    field_simp
    rw [regularZ_eq g]
    ring
  have h := congrArg (avg g.dpos) he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,weighted g,weighted g,mass,mul_comm (peak d K)] at h
  exact h

lemma complement (hd : 4 ≤ d) : R₀*d*C d K*w d K ≤ M (1-alpha d) := by
  have hp : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hη := eta_pos g
  have h₀ : 0 < 1/eta d K := by positivity
  have h₁ : 0 < 1+1/eta d K*m₁ d := by have := (center_pos hd).1;positivity
  have hu : M (center d) ≤ M 1*m₁ d := by
    apply le_of_mul_le_mul_left _ h₀
    have hl := tilt_mass g
    rw [show w d K = 1/(1+1/eta d K*m₁ d) from rfl,← mul_div_assoc,mul_one,div_le_iff₀ h₁] at hl
    linarith only [hl,affine_mass g]
  have he : M (alpha d) ≤ M 1*x d := by
    rw [alpha,map_smul,smul_eq_mul,← norm_alpha hd]
    linarith only [mul_le_mul_of_nonneg_left hu
      (div_nonneg (Nat.cast_nonneg (α := ℝ) d) (by linarith : (0:ℝ) ≤ d-1))]
  have hx : 0 ≤ x d := by unfold x;positivity
  have ht : ((d:ℝ)+1)*x d = 1 := mul_div_cancel₀ _ (by positivity)
  rw [map_sub,C]
  linarith only [he,mul_le_mul_of_nonneg_left (tilt_mass g) (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hx),
    congrArg (M 1*·) ht]

variable (p : Small d K u k)
include p

theorem valid (_g : Range N K u) : k.P.Valid N K := by rw [p.trial];trivial

include g

lemma c_pos : 0 < c d K := by unfold c;linarith only [p.strip,g.pos]

private lemma base_bound : R₀*k.L ≤ uniform (weight g + shift g k.P) := by
  rw [p.trial,← mass g,← avg_eq g.dpos,mul_comm _ k.L,← smul_eq_mul k.L,← map_smul]
  apply avg_mono
  intro z hz ht
  have h₁ := mul_le_mul_of_nonneg_right p.base (weight_pos g z).le
  have h₂ := mul_le_mul_of_nonneg_left (offset_le g hz ht) (derivative_pos g z).le
  have h₃ := mul_le_mul_of_nonneg_left (deriv_le g z hz ht) (le_max_left 0 (slopeLoss d K u))
  have h₄ := mul_le_mul_of_nonneg_right (le_max_right 0 (slopeLoss d K u)) (derivative_pos g z).le
  change k.L*weight g z ≤ weight g z+(derivative g z*offset d K u z+0*weight g z)
  linarith only [h₁,h₂,h₃,h₄]

private lemma second_bound {F : Fun d} (hf : ∀ z ∈ positiveCone d, total z = 1 → 0 ≤ F z) :
    c d K*M F ≤ law g.dpos (second g k.P (2*(2/5))) F := by
  rw [p.trial,← weighted g,← weighted g,← smul_eq_mul (c d K),← map_smul]
  apply avg_mono
  intro z hz ht
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf z hz ht)
  simp only [second,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,slope,square,penalty,charge,zero_mul,c]
  linarith only [mul_le_mul_of_nonneg_right g.mono (derivative_pos g z).le]

private lemma budget {i : Index} (hi : i.Matches g k.P) (ht : i.t = 2*(2/5)) :
    R₀*k.Lσ ≤ i.variance d K u k.P ∧ R₀*k.Lρ*N ≤ i.rows d K u k.P ∧
    i.mixed d u k.P*s N K ≤ R₀*k.J := by
  have hm := mass_nonneg g
  have hc := (p.c_pos g).le
  have htwo := hi.two
  rw [ht] at htwo
  obtain ⟨ha,hb⟩ := two_formula p.dim htwo
  have h₁ := (mul_le_mul_of_nonneg_left (alpha_floor g p.dim) hc).trans
    (p.second_bound g (F := alpha d) fun z hz ht => (alpha_bounds g p.dim z hz ht).1)
  have h₂ := (mul_le_mul_of_nonneg_left (complement g p.dim) hc).trans
    (p.second_bound g (F := 1-alpha d) fun z hz ht => sub_nonneg.mpr (alpha_bounds g p.dim z hz ht).2)
  rw [← ha] at h₁
  rw [← hb] at h₂
  obtain ⟨h₃,h₄⟩ := mixed_bound g p.dim hi.three
  have hσ := mul_le_mul_of_nonneg_left p.sigma hm
  have hρ := mul_le_mul_of_nonneg_left p.rho hm
  simp only [Index.variance,Index.rows,Index.mixed,Index.quadTerm,Index.cubeCoeff,ht,p.trial,
    slope,square,mul_zero,zero_mul,zero_div,add_zero,sub_self,abs_zero]
  refine ⟨?_,?_,?_⟩
  · unfold C at hσ
    linarith only [hσ,h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h₃]
  · unfold gain at hρ
    simp only [C,incident,div_eq_mul_inv] at hρ h₂ h₄
    norm_num at hρ ⊢
    linarith only [hρ,h₂,h₄]
  · exact mul_nonneg hm p.mixed

omit g in
theorem link (g : Range (d+1) K u) : Nonempty (Weights.Link g k) := by
  have h := matches_index p.dim g k.P (t := 2*(2/5)) (by norm_num)
  obtain ⟨h₁,h₂,h₃⟩ := p.budget g h rfl
  exact ⟨⟨_,h,p.base_bound g,h₁,h₂,h₃⟩⟩

end Small
end SphericalCovering.ExteriorHigh.Weights.LinkBounds
end

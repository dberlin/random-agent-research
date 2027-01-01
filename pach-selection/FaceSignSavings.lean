module

public import FaceSignArc
public import FaceSignCovariance
public import PachGaussianFactor

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma centered_square_budget (I : Finset ι) {b Z : ℝ} (hz : 0 < Z) (hc : Positive I (F.signCov b))
    (hs : ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue b I v ≤ 4*Z) :
    (∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2) ≤ 0.063*Z := by
  let D (i j : ↥I) := F.centeredEdge b i.val j.val
  let G := block I (F.signCov b)
  have hg : G.PosSemidef := (block_posDef hc).posSemidef
  have hd (i : ↥I) : G i i = 1 := by simp [G,block,signCov,centeredEdge]
  have hk (i j : ↥I) : D i j = 0 ∨ D i j = 0.005*G i j := by
    by_cases h : i.val = j.val
    · left; exact ite_eq_left h
    right; simp only [G,D,block,Matrix.of_apply,signCov,ite_eq_right h]; ring
  have hb (f : ↥I → ℝ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
      (∑ i, ∑ j, D i j * (f i * f j)) ≤ 8*Z := by
    let v (i : ι) := if h : i ∈ I then f ⟨i,h⟩ else 1
    have hv (i : ι) (hi : i ∈ I) : v i = 1 ∨ v i = -1 := by simpa [v,hi] using hf ⟨i,hi⟩
    have eq : (∑ i, ∑ j, D i j * (f i * f j)) = 2*F.signValue b I v := by
      rw [signValue,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      rw [← Finset.sum_coe_sort (s := I)]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort (s := I)]
      refine sum_congr rfl fun j _ => ?_
      simp only [v,D,dite_eq_left i.property,dite_eq_left j.property]; ring
    rw [eq]; linarith only [hs v hv]
  have hh := Spherical.Arc.quadratic_sign_budget D hg hd (by norm_num : (0:ℝ) < 0.005) hk hb
  have eq : (∑ i, ∑ j, D i j ^ 2) = ∑ i ∈ I, ∑ j ∈ I, F.centeredEdge b i j ^ 2 := by
    rw [← Finset.sum_coe_sort (s := I)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort (s := I)]
  rw [eq] at hh
  linarith only [hh,mul_lt_mul_of_pos_right Real.pi_lt_d2 hz,hz]

lemma savings_scalar {y z a b t : ℝ} (hy : |y| ≤ t) (hz : |z| ≤ t)
    (hb : 0 ≤ b) (hb' : b ≤ 1.005) :
    a^2 ≤ 1.5*(a-b*(y+z))^2+6.061*t*(|y|+|z|) := by
  have h₀ := (abs_nonneg _).trans hy
  have h₁ : (y+z)^2 ≤ 2*t*(|y|+|z|) := by
    have g := mul_le_mul_of_nonneg_right hy (abs_nonneg y)
    have h := mul_le_mul_of_nonneg_right hz (abs_nonneg z)
    rw [← sq,sq_abs] at g h
    linarith only [g,h,sq_nonneg (y-z)]
  have h₂ : b^2*(y+z)^2 ≤ 1.005^2*(2*t*(|y|+|z|)) :=
    mul_le_mul (pow_le_pow_left₀ hb hb' 2) h₁ (sq_nonneg _) (by positivity)
  linarith only [h₂,sq_nonneg (a-3*b*(y+z)),mul_nonneg h₀ (add_nonneg (abs_nonneg y) (abs_nonneg z))]

lemma small_weight_savings {m Z : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q)
    (he : (q:ℝ)*m ≤ 0.001) {I : Finset ι} (hi : I.card = q) (hz : 0 < Z)
    (hy : (∑ i ∈ I, |F.y i|) ≤ 3*Z)
    (hs : ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue (1+5*(q*m)) I v ≤ 4*Z)
    (hl : ∀ v : ι → ℝ, -0.0012*(∑ i ∈ I, v i^2) ≤ ∑ i ∈ I, ∑ j ∈ I, v i*F.signedEntry i j*v j) :
    (∑ i ∈ I, ∑ j ∈ I, F.H i j ^ 2) < 0.14*Z := by
  obtain ⟨hm,_,ha⟩ := F.small_area_bounds hw hq he
  let b := 1+5*(q*m)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 1.005 := by unfold b; linarith only [he]
  have h (i j : ι) : F.H i j ^ 2 ≤ 1.5*F.centeredEdge b i j ^ 2 +
      6.061*(1.2*m)*(|F.y i|+|F.y j|) := by
    by_cases hij : i = j
    · rw [hij,show F.H j j = 0 by simp [H],zero_pow (by decide : 2 ≠ 0)]; positivity
    rw [centeredEdge,ite_eq_right hij]
    exact savings_scalar (ha i) (ha j) hb hb'
  have ht := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => h i j
  have hq' := F.centered_square_budget I hz (F.sign_cov_pos hw hq he hi hl) hs
  refine ht.trans_lt ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hi]
  unfold b
  linarith only [hq',hz,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (q:ℝ)*m),
    mul_le_mul_of_nonneg_right he hz.le]

end PachSelection.FacetWeights

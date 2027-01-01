module

public import PlackettSimplex
public import PachFourEdges

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Finset Real

/-- `sin t / t` is decreasing up to π. The cross-multiplied form avoids
any conditions at zero. -/
lemma sin_order {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    a * sin b ≤ b * sin a := by
  have h : (sin 0 - 0*cos 0) ≤ sin a - a*cos a := by
    apply endpoint_comparison (f := fun t => sin t - t*cos t) ha
    intro t ht
    refine ⟨_,?_,(Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))⟩
    linarith only [mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans
      (hab.trans hb)))]
  simp only [sin_zero,zero_mul,sub_zero] at h
  have he : a * sin a - a * sin a ≤ b * sin a - a * sin b := by
    apply endpoint_comparison (f := fun t => t * sin a - a * sin t) hab
    intro t ht
    refine ⟨_,?_,((hasDerivAt_id' t).mul_const (sin a)).sub ((Real.hasDerivAt_sin t).const_mul a)⟩
    linarith only [h,mul_le_mul_of_nonneg_left
      (Real.cos_le_cos_of_nonneg_of_le_pi ha (ht.2.trans hb) ht.1) ha]
  linarith only [he]

def C (x y z : ℝ) := 1-x^2-y^2-z^2-2*x*y*z

def N (x y z : ℝ) := (1-x^2)*x+2*y*z+x*(y^2+z^2)

def D (x y z : ℝ) := (1-x-y-z)*(1-x+y+z)*(1+x-y+z)*(1+x+y-z)

def score (x y z : ℝ) := N x y z / C x y z

def rate (x y z : ℝ) := (1-2/π * arcsin (score x y z)) / √(1-x^2)

lemma C_swap (x y z : ℝ) : C y x z = C x y z := by unfold C; ring
lemma D_swap (x y z : ℝ) : D y x z = D x y z := by unfold D; ring
lemma rate_tail (x y z : ℝ) : rate x z y = rate x y z := by
  rw [rate,rate,score,score,show N x z y = N x y z by unfold N; ring,
    show C x z y = C x y z by unfold C; ring]

lemma score_sub (x y z : ℝ) : score x y z - score y x z =
    (x-y)*(1-x-y-z)*(1+x+y-z)/C x y z := by
  rw [score,score,C_swap,← sub_div]
  unfold N
  ring

lemma sin_score {x y z : ℝ} (hc : 0 < C x y z) (hd : 0 < D x y z) :
    sin (arccos (score x y z)) = √(D x y z)/C x y z * √(1-x^2) := by
  have he : 1 - score x y z ^ 2 = D x y z / (C x y z)^2 * (1-x^2) := by
    rw [score]
    field_simp
    unfold D C N
    ring
  rw [Real.sin_arccos,he,Real.sqrt_mul (by positivity),Real.sqrt_div hd.le,Real.sqrt_sq hc.le]

/-- The larger common opposite entry has smaller normalized derivative.
This comparison uses the actual arcsine factors, with no Taylor loss. -/
theorem rate_order {x y z : ℝ} (h : y ≤ x) (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hc : 0 < C x y z) (hd : 0 < D x y z) (ht : 0 < 1-x-y-z) (hz : 0 < 1+x+y-z) :
    rate x y z ≤ rate y x z := by
  have hs : score y x z ≤ score x y z := by
    rw [← sub_nonneg,score_sub]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) ht.le) hz.le) hc.le
  have he := sin_order (Real.arccos_nonneg _) (Real.arccos_le_arccos hs) (Real.arccos_le_pi _)
  rw [sin_score (x := y) (y := x) (z := z) (by rwa [C_swap]) (by rwa [D_swap]),
    sin_score hc hd,C_swap,D_swap] at he
  have hm : arccos (score x y z) * √(1-y^2) ≤ arccos (score y x z) * √(1-x^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < √(D x y z)/C x y z by positivity)
    linarith only [he]
  have hp (s : ℝ) : 1-2/π * arcsin s = 2/π * arccos s := by
    rw [Real.arccos]
    field_simp
  rw [rate,rate,hp,hp,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}

/-- Obtain the common triangle determinant and the exact Plackett factor
from the entries of a disphenoid in any ambient index type. -/
theorem factor_eq (hP : Plackett ι) (hp : Positive I A) (hc : I.card = 4)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hd : ∀ a, A a a = 1) {x y z : ℝ} (h₁ : A i j = -x) (h₂ : A k l = -x)
    (h₃ : A i k = -y) (h₄ : A j l = -y) (h₅ : A i l = -z) (h₆ : A j k = -z) :
    0 < 1-x^2 ∧ 0 < C x y z ∧ factor I A i j = rate x y z := by
  have hd' : pairDet A i j = 1-x^2 := by rw [pairDet,hd,hd,h₁]; ring
  have hx : 0 < 1-x^2 := (positive_pair_det hp hi hj hij).trans_eq hd'
  have hki := (hp.1 k hk i hi).trans h₃
  have hkj := (hp.1 k hk j hj).trans h₆
  have hli := (hp.1 l hl i hi).trans h₅
  have hlj := (hp.1 l hl j hj).trans h₄
  have ha : conditional A i j k k = C x y z / (1-x^2) := by
    simp only [conditional,correction,hd',hd,h₁,hki,hkj]
    field_simp
    unfold C; ring
  have hb : conditional A i j l l = C x y z / (1-x^2) := by
    simp only [conditional,correction,hd',hd,h₁,hli,hlj]
    field_simp
    unfold C; ring
  have he : conditional A i j k l = -N x y z / (1-x^2) := by
    simp only [conditional,correction,hd',hd,h₁,h₂,hki,hkj,hli,hlj]
    field_simp
    unfold N; ring
  have hpos : 0 < C x y z / (1-x^2) := (positive_diag_entry (conditional_positive hp hi hj hij)
    (mem_erase.mpr ⟨hjk.symm,mem_erase.mpr ⟨hik.symm,hk⟩⟩)).trans_eq ha
  have hc' : 0 < C x y z := (div_pos_iff_of_pos_right hx).mp hpos
  have ho : opposite A i j k l = score x y z := by
    rw [opposite,ha,hb,he,← sq,Real.sqrt_sq hpos.le,score]
    field_simp
  refine ⟨hx,hc',?_⟩
  rw [four_pair_factor hP hp hi hj hk hl hc hij hik hil hjk hjl hkl,ho,hd',rate]

end PachSelection.Orthant.Disphenoid

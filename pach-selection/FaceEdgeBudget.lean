module

public import FaceSignFourth

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset FairSigns
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma centered_abs_bound {I : Finset ι} {b Z : ℝ} (hz : 0 ≤ Z)
    (h : ∀ w : Sample ι, F.quad b I w ≤ 4*Z) :
    (∑ i ∈ I, ∑ j ∈ I, |F.centeredEdge b i j|) ≤ 44*I.card*Z := by
  have he := sum_mul_sq_le_sq_mul_sq (I ×ˢ I) (fun _ => (1:ℝ))
    (fun e => |F.centeredEdge b e.1 e.2|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,
    sum_product] at he
  apply le_of_sq_le_sq _ (by positivity)
  have hd := F.quad_cost hz h
  linarith only [he,mul_le_mul_of_nonneg_left hd (sq_nonneg (I.card:ℝ)),
    mul_nonneg (sq_nonneg (I.card:ℝ)) (sq_nonneg Z)]

lemma abs_edge_sum (I : Finset ι) {b : ℝ} (hb : 0 ≤ b) :
    (∑ i ∈ I, ∑ j ∈ I, |F.H i j|) ≤ (∑ i ∈ I, ∑ j ∈ I, |F.centeredEdge b i j|) +
      2*b*I.card*(∑ i ∈ I, |F.y i|) := by
  have he (i j : ι) : |F.H i j| ≤ |F.centeredEdge b i j| + b*(|F.y i|+|F.y j|) := by
    by_cases h : i = j
    · subst j; rw [show F.H i i = 0 by simp [H],abs_zero]; positivity
    have hh : F.H i j = F.centeredEdge b i j + b*(F.y i+F.y j) := by
      rw [centeredEdge,ite_eq_right h,sub_add_cancel]
    rw [hh]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hb
  have ht := sum_le_sum (s := I) fun i _ => sum_le_sum (s := I) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

/-- The absolute-edge budget follows from the fourth moment estimate at
*every* nonnegative score, not only at a fixed-cardinality maximum. -/
theorem edge_budget {m b C P : ℝ} (hm : 0 ≤ m) (hq : 4 ≤ q) (he : (q:ℝ)*m ≤ 0.001)
    (hb : b = 1+5*(q*m)) (hc : C = b*((q:ℝ)-1)+q/8)
    (hp : F.envelope q b C P) (hP : 0 < P) : F.EdgeBudget q b C P := by
  intro I hi a hf _
  let Z := F.surplus q P I
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb₁ : 1 ≤ b := by rw [hb]; exact le_add_of_nonneg_right (by positivity)
  have hb₀ := zero_le_one.trans hb₁
  have hb₂ : b ≤ 1.005 := by linarith only [he,hb]
  have hc₁ : 0.875*q ≤ C := by
    linarith only [hc,hq',mul_le_mul_of_nonneg_right hb₁ (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc₂ : C ≤ 1.13*q := by
    linarith only [hc,mul_le_mul_of_nonneg_right hb₂ (show 0 ≤ (q:ℝ)-1 by linarith)]
  have hc₀ : 0 ≤ C := by linarith only [hc₁,hq']
  have hZ : 0 ≤ Z := add_nonneg hP.le (mul_nonneg (Nat.cast_nonneg q) (le_max_left _ _))
  have hs (w : Sample ι) : F.quad b I w ≤ 4*Z := by
    have h := F.envelope_sign hp hi.le (fun i _ => choices w i)
    unfold quad Z surplus
    unfold a at hf
    linarith only [h,hf,mul_le_mul_of_nonneg_left (le_max_right 0 (-F.Y I)) hc₀,
      mul_le_mul_of_nonneg_right hc₂ (le_max_left 0 (-F.Y I)),
      mul_nonneg (Nat.cast_nonneg q) (le_max_left 0 (-F.Y I))]
  have hy : (∑ i ∈ I, |F.y i|) ≤ 3*Z := F.envelope_abs_y (by omega) hp hc₁ hi.le
  have hr : (I.card:ℝ) ≤ q := by exact_mod_cast hi.le
  refine (F.abs_edge_sum I hb₀).trans ?_
  change _ ≤ 51*q*Z
  linarith only [F.centered_abs_bound hZ hs,
    mul_le_mul_of_nonneg_left hy (mul_nonneg hb₀ (Nat.cast_nonneg I.card)),
    mul_le_mul_of_nonneg_right hb₂ (mul_nonneg (Nat.cast_nonneg I.card) hZ),
    mul_le_mul_of_nonneg_right hr hZ,mul_nonneg (Nat.cast_nonneg q) hZ]

/-- Small-weight selector with no EdgeBudget or other moment assumption. -/
theorem small_weight_selector {m : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q)
    (he : (q:ℝ)*m ≤ 0.001) (hn : ∃ i j : ι, i ≠ j ∧ F.x i j ≠ s n) :
    ∃ (I : Finset ι) (Z : ℝ), I.card = q ∧ 0 < Z ∧ Z/8 ≤ F.S I ∧
      (∑ i ∈ I, |F.y i|) ≤ 3*Z ∧
      ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) →
        F.signValue (1+5*(q*m)) I v ≤ 4*Z :=
  F.exchange_selector hw hq he hn (fun _ _ _ => F.edge_budget ((F.pos 0).le.trans (hw 0)) hq he)

end PachSelection.FacetWeights

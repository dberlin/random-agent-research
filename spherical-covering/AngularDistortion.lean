module

public import AngularRetention
public import AngularChange

@[expose] public section

namespace SphericalCovering.AngularLoss

open Module Finset MeasureTheory

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)}

/-- On each deleted direction, reflection bounds the numerator while
coordinate retention prevents a small deleted norm from inflating the ratio. -/
theorem exitH_second (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hn : 41 ≤ (n : ℝ)) (i : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    n*K*d*(1-4/(n:ℝ))*(∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)) ≤
      energy (gram 0 d a) K D := by
  intro τ
  have hn' : 0 < (n : ℝ) := by linarith
  have hm : Signed (gram (0 : Operator (Fin n)) d a) K :=
    regular_signed hd.le (by rwa [Fintype.card_fin])
  have hl := density_law hm (gram_continuous 0 d a) hK (by simpa using hn') D
  obtain ⟨hi, hret⟩ := exitH_retention hd.le ha hk hK D i
  have he := angularW_moment hm hn' hK (deformationSq_continuous D)
    (deformationSq_nonneg D) (by
      intro r x
      simp only [deformationSq, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum])
  have hle : (∫ w, n*K*d * (exitZSq d a K i w ^ 2 * exitH D d a i w ^ 2 * τ w)
      ∂orthant (Fin n)) ≤ ∫ w, deformationSq D (angularW 0 d a K w) * τ w ∂orthant (Fin n) := by
    apply integral_mono_ae (hi.const_mul _) he.1
    filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
    have href := exit_reflection_sq hs hz hd ha hk hK hw i
    rw [div_mul_eq_mul_div, le_div_iff₀ hd] at href
    have hp : n*K*d*(exitZSq d a K i w ^ 2 * exitH D d a i w ^ 2) ≤
        deformationSq D (angularW 0 d a K w) := by
      apply le_of_mul_le_mul_left _ (mul_pos hn' hK)
      linarith only [href]
    rw [← mul_assoc (n*K*d)]
    exact mul_le_mul_of_nonneg_right hp (hl.pos w).le
  rw [integral_const_mul] at hle
  unfold τ at hle ⊢
  rw [angularW_energy hm hn' hK D] at hle
  rw [mul_assoc ((n:ℝ)*K*d)]
  exact (mul_le_mul_of_nonneg_left hret (show 0 ≤ (n:ℝ)*K*d by positivity)).trans hle

/-- Summed mean-square distortion with no conditional-law assumptions. -/
theorem exitH_energy (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hn : 41 ≤ (n : ℝ)) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    K*d*(1-4/(n:ℝ))*(∑ i, ∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)) ≤
      energy (gram 0 d a) K D := by
  intro τ
  have hsum := sum_le_sum (s := univ) (fun i _ => exitH_second hs hz hd ha hk hK hn i)
  simp only [← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by linarith)
  unfold τ
  linarith only [hsum]

/-- The angular perturbation bound on the actual small-energy chamber. -/
theorem chamber_exitH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {r : ℝ} {R : Band}
    (hr : R.Covers n K) (hs : SignedCondition B r) (hK : K = n * Real.cos r ^ 2)
    (hu : ∀ i, ‖B i‖ = 1) :
    let d := regularD n K
    let a := regularA n K
    let D := chamberDeformation B d a
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let q₂ := energy (gram D d a) K D
    q₂ ≤ 1/25 → (∑ i, ∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)) ≤ q₂ := by
  intro d a D τ q₂ hsmall
  obtain ⟨hn, hk, _, hd, _, hkd, he⟩ := hr.bounds
  have hp : 0 < K := by linarith
  have hd' : 0 < d := by unfold d; linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hda : d + a = 1 := by
    unfold d a regularD regularA
    have hn' : 0 < (n:ℝ) - 1 := by linarith
    field_simp
    ring
  have hz : ZeroDiagonal D := chamber_zero_diagonal hu hda
  have hc := chamber_change_of_law hr hs hK
  have ht : energy (gram 0 d a) K D ≤ 3*q₂ := (hc.2 hsmall).1
  have hsum := exitH_energy (chamber_symmetric B d a) hz hd' ha he hp (by linarith)
  let S := ∑ i, ∫ w, exitH D d a i w ^ 2 * τ w ∂orthant (Fin n)
  have hS : 0 ≤ S := by
    have hl := density_law (regular_signed hd'.le (show d + (Fintype.card (Fin n) : ℝ)*a = K
      by rwa [Fintype.card_fin])) (gram_continuous 0 d a) hp
      (by rw [Fintype.card_fin]; linarith) D
    exact sum_nonneg fun _ _ => integral_nonneg fun w => mul_nonneg (sq_nonneg _) (hl.pos w).le
  have hlow : 3 ≤ K*d*(1-4/(n:ℝ)) := by
    have hfrac : 4/(n:ℝ) ≤ 2/5 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)
    have hkd' : 5 ≤ K*d := hkd
    linarith only [mul_le_mul hkd' (show 3/5 ≤ 1-4/(n:ℝ) by linarith) (by norm_num)
      (mul_pos hp hd').le]
  change K*d*(1-4/(n:ℝ))*S ≤ energy (gram 0 d a) K D at hsum
  change S ≤ q₂
  linarith only [hsum, ht, mul_le_mul_of_nonneg_right hlow hS]

end SphericalCovering.AngularLoss

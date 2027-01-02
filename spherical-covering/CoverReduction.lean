module

public import BasisDensity
public import FanData
public import RadiusRanges

@[expose] public section

namespace SphericalCovering

open MeasureTheory Module Finset
open scoped RealInnerProductSpace

variable {E I ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {v : ι → E} {B : I → Basis (Fin n) ℝ E} {r : ℝ}

/-- The local comparison is stated only for bases satisfying the signed inequality. -/
def SignedCondition (b : Basis (Fin n) ℝ E) (r : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, Real.cos r ^ 2 * (∑ i, x i)^2 ≤ basisForm b x

def RegularChamber (b : Basis (Fin n) ℝ E) (K : ℝ) : Prop :=
  ∀ i j, ⟪b i, b j⟫ = if i = j then 1 else (K-1) / (n-1 : ℝ)

theorem SupportedFan.signed [Nonempty ι] (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hr : r ∈ Set.Icc 0 (Real.pi/2)) (c : I) : SignedCondition (B c) r := by
  obtain ⟨y, hy, ht⟩ := hs.supporting c
  have hp := Real.pi_pos
  obtain ⟨i, hi⟩ := hc.support (by linarith [hr.2]) y
  have hlo := hi.trans (hy i)
  have hcos := Real.cos_nonneg_of_mem_Icc (show r ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hr.1], hr.2⟩)
  have hnorm : ‖Real.cos r • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcos]
    exact hlo
  intro x
  let z := (B c).equivFun.symm x
  have he : ⟪Real.cos r • y, z⟫ = Real.cos r * ∑ i, x i := by
    simp [z, Basis.equivFun_symm_apply, inner_sum, real_inner_smul_left, real_inner_smul_right, ht]
    rw [← Finset.sum_mul, mul_comm]
  have h := (norm_inner_le_norm (𝕜 := ℝ) (Real.cos r • y) z).trans
    (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  rw [he, Real.norm_eq_abs] at h
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The freed masses count distinct rays, with one unit of mass per ray, not
one unit per occurrence in a chamber or in the supplied list of centres. -/
theorem SupportedFan.average [Fintype I] [Fintype ι] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hs : SupportedFan v B) :
    ∃ w : I → ℝ, (∀ c, 0 < w c) ∧ (∑ c, w c) = 1 ∧
      (∑ c, w c * price (basisForm (B c))) ≤ Fintype.card ι := by
  classical
  obtain ⟨a, _⟩ := hs.fan.complete 0
  obtain ⟨μ, hprob, habs, hcone⟩ := gaussian_cone_measure (B a)
  let w := fun c => μ.real (basisInterior (B c))
  let f := fun c i => μ.real (basisFreed (B c) i)
  let rays := Finset.univ.image (fun p : I × Fin n => B p.1 p.2)
  have hmem (c : I) (i : Fin n) : B c i ∈ rays := mem_image.mpr ⟨(c,i), mem_univ _, rfl⟩
  have hcard : rays.card ≤ Fintype.card ι := by
    apply le_trans _ (show (Finset.univ.image v).card ≤ Fintype.card ι by
      simpa using (card_image_le (f := v) (s := Finset.univ)))
    apply card_le_card
    intro x hx
    obtain ⟨⟨c,i⟩, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj⟩ := hs.sites c i
    exact mem_image.mpr ⟨j, mem_univ _, hj⟩
  have one (x : E) (hx : x ∈ rays) :
      (∑ c, ∑ i, if B c i = x then f c i else 0) = 1 := by
    obtain ⟨⟨c,i⟩, _, h⟩ := mem_image.mp hx
    exact hs.fan.freed_sum habs ⟨c,i,h⟩
  refine ⟨w, fun c => (hcone (B c)).1, hs.fan.interior_sum habs, ?_⟩
  calc
    (∑ c, w c * price (basisForm (B c))) = ∑ c, ∑ i, f c i := by
      apply sum_congr rfl
      intro c _
      rw [← (hcone (B c)).2]
      exact mul_div_cancel₀ _ (hcone (B c)).1.ne'
    _ = ∑ x ∈ rays, ∑ c, ∑ i, if B c i = x then f c i else 0 := by
      rw [sum_comm (s := rays)]
      apply sum_congr rfl
      intro c _
      rw [sum_comm (s := rays)]
      simp [hmem]
    _ = ∑ _ ∈ rays, (1 : ℝ) := sum_congr rfl one
    _ = (rays.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

/-- A strict comparison on one chamber suffices. The hypothesis uses no
angle, volume or link accounting: those follow from `SupportedFan`. -/
theorem SupportedFan.strict [Fintype I] [Fintype ι] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hs : SupportedFan v B) {p : ℝ}
    (h : ∀ c, p ≤ price (basisForm (B c)))
    (he : ∃ c, p < price (basisForm (B c))) : p < Fintype.card ι := by
  obtain ⟨w, hw, hsum, hcount⟩ := hs.average
  obtain ⟨c, hc⟩ := he
  calc
    p = (∑ i, w i) * p := by rw [hsum, one_mul]
    _ = ∑ i, w i * p := sum_mul _ _ _
    _ < ∑ i, w i * price (basisForm (B i)) :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i).le)
        ⟨c, mem_univ _, mul_lt_mul_of_pos_left hc (hw c)⟩
    _ ≤ _ := hcount

end SphericalCovering

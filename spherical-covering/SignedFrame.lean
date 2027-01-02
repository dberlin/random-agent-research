module

public import SignedIntensity

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedFrame
open Module Set MeasureTheory ProbabilityTheory FrameProbability SignedPair SignedPerpLaw Real

/-- The auxiliary quantile belongs to the transverse sphere. All thresholds
in this structure are on unit spheres. -/
structure Test (n : ℕ) (d t R penalty : ℝ) where
  a : ℝ
  P : ℝ
  h : ℝ
  l : ℝ
  r : ℝ
  nonneg : 0 ≤ a
  prob : P ∈ Ioo (0:ℝ) 1
  clip : t ≤ h
  unit : h ≤ 1
  circle : l^2 + r^2 = 1
  left : 0 < l
  right : 0 < r
  level : t = l*h
  budgets : ∀ s ∈ Ioo (0:ℝ) 1, 2 * tail (n-1:ℝ) s = P →
    SignedIntensity.Test n d t h a P l r s R penalty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m n : ℕ} {d t R penalty : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem transverse (hd : finrank ℝ E = n) {u : E} (hu : ‖u‖ = 1) :
    finrank ℝ (ℝ ∙ u)ᗮ = n-1 := by
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),hd] at h
  omega

theorem Test.frame (h : Test n d t R penalty) (o : OrthonormalBasis (Fin n) ℝ E)
    (v : Fin m → E) (hn : 6 < n) (hd : 0 < d) (ht : 0 ≤ t) (hv : ∀ i, ‖v i‖ = 1)
    {u : E} (hu : ‖u‖ = 1) (hδ : 0 ≤ delta (Fin m) n (tail n t)) :
    R*(1+delta (Fin m) n (tail n t))-penalty*delta (Fin m) n (tail n t) ≤
      expectedFrame (stdGaussian E) o v d t := by
  have hd' : finrank ℝ E = n := by rw [finrank_eq_card_basis o.toBasis,Fintype.card_fin]
  have hn' : 4 < (n:ℝ) := by exact_mod_cast (show 4 < n by omega)
  have hp : 5 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 5 < n-1 by omega)
  have he : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := Nat.cast_sub (by omega) |>.trans (by norm_num)
  let F := (ℝ ∙ u)ᗮ
  have hF : finrank ℝ F = n-1 := transverse hd' hu
  have : Nontrivial F := (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hF]; omega)
  obtain ⟨b,hb⟩ := exists_ne (0 : F)
  obtain ⟨s,hs,hq⟩ := SignedUnit.quantile hF (by linarith) (NormedSpace.norm_normalize hb) h.prob
  rw [he] at hq
  have hZ (y : E) (hy : ‖y‖ = 1) : Zonal (ℝ ∙ y)ᗮ s h.P (tail (n-1:ℝ))
      (SignedUnit.error (n-1:ℝ) s) := by
    rw [← he]
    exact SignedUnit.zonal (transverse hd' hy) hp hs h.prob.1 (by rwa [he])
  exact SignedPair.frame o v (by omega) hd hv h.nonneg h.prob.1.le h.prob.2.le h.clip hs.1
    h.circle h.left h.right h.level hZ hu
    (SignedIntensity.integrable hd' hn' hu h.nonneg h.clip d h.P h.l h.r s)
    (SignedIntensity.lower hd' hn' hu h.nonneg ht h.clip h.unit h.prob.2.le hδ (h.budgets s hs hq))

end SphericalCovering.SignedFrame

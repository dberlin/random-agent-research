module

public import LogProduct

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSlope.Bary MeasureTheory Module Real

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {A B C : Set E}

private lemma log_area (hd : 0 < finrank ℝ E) (h : 0 < volume.real A) :
    log (volume.real A) = log (ballKappa (finrank ℝ E)) + finrank ℝ E * log (sectionRadius A) := by
  rw [← sectionRadius_volume hd h,log_mul (ballKappa_pos hd).ne'
    (pow_pos (sectionRadius_pos A) _).ne',log_pow]

lemma brunn_log (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (vA : Convex ℝ A) (vB : Convex ℝ B) (pA : 0 < volume.real A) (pB : 0 < volume.real B)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ A, ∀ y ∈ B, a • x+b • y ∈ C) :
    0 < volume.real C ∧ a*log (volume.real A)+b*log (volume.real B) ≤ log (volume.real C) := by
  obtain ⟨pos,rad⟩ := sectionRadius_concave hd hA hB vA vB pA pB hC ha hb hab sub
  have lhs : sectionRadius A ∈ Set.Ioi (0:ℝ) := sectionRadius_pos A
  have rhs : sectionRadius B ∈ Set.Ioi (0:ℝ) := sectionRadius_pos B
  have h := strictConcaveOn_log_Ioi.concaveOn
  have hp : 0 < a • sectionRadius A + b • sectionRadius B := h.1 lhs rhs ha hb hab
  have mid := (h.2 lhs rhs ha hb hab).trans (log_le_log hp rad)
  simp only [smul_eq_mul] at mid
  refine ⟨pos,?_⟩
  rw [log_area hd pA,log_area hd pB,log_area hd pos]
  linarith only [mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E)),
    congrArg (· * log (ballKappa (finrank ℝ E))) hab]

end

variable {k n : ℕ} {K L T : Set (Chart k)}

lemma trunc_log (hn : 0 < n) (cK : IsClosed K) (cL : IsClosed L) (cT : IsClosed T)
    (vK : Convex ℝ K) (vL : Convex ℝ L) (pK : 0 < trunc K n) (pL : 0 < trunc L n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ T) :
    a * log (trunc K n) + b * log (trunc L n) ≤ log (trunc T n) := by
  have hk := ballKappa_pos hn
  have h := brunn_log (dimension k hn) (region_compact cK n) (region_compact cL n) (region_compact cT n)
    (region_convex vK n) (region_convex vL n)
    (by rw [region_volume cK hn]; exact mul_pos hk pK)
    (by rw [region_volume cL hn]; exact mul_pos hk pL) ha hb hab (region_mix ha hb hab sub n)
  rw [region_volume cK hn,region_volume cL hn,region_volume cT hn] at h
  obtain ⟨pos,he⟩ := h
  have pT := pos_of_mul_pos_right pos hk.le
  rw [log_mul hk.ne' pK.ne',log_mul hk.ne' pL.ne',log_mul hk.ne' pT.ne'] at he
  linarith only [he,congrArg (· * log (ballKappa n)) hab]

end PachSelection.LogLift

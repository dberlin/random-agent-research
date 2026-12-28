module

public import ApexSectionRegular

@[expose] public section
noncomputable section
namespace PachSelection.ApexSection
open MeasureTheory Real Finset ApexSlope.Bary ApexProfile
open scoped RealInnerProductSpace Classical

/-- The weak Euclidean simplex–ball comparison attributed to Gábor Fejes Tóth,
with coordinates centered at the ball's center. The first simplex may have any
displacement. Positive volume and the vertex count give full dimension. -/
def FejesToth (m : ℕ) : Prop := ∀ (v w : Fin (m+1) → V m) (r : ℝ),
  0 < r → Regular w → 0 < volume.real (simplex v) →
  volume.real (simplex v) = volume.real (simplex w) →
  volume.real (Metric.closedBall 0 r ∩ simplex v) ≤ volume.real (Metric.closedBall 0 r ∩ simplex w)

private theorem norm_one (x : V 1) : ‖x‖ = |x 0| := by
  have h : ‖x‖^2 = |x 0|^2 := by rw [EuclideanSpace.norm_sq_eq,Fintype.sum_unique,Real.norm_eq_abs]; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h

/-- A two-vertex simplex with zero centroid is a centered interval. -/
theorem interval (w : Fin (1+1) → V 1) (hc : ∑ i, w i = 0) :
    simplex w = Metric.closedBall 0 ‖w 0‖ := by
  rw [Fin.sum_univ_two,add_eq_zero_iff_eq_neg'] at hc
  ext x
  rw [Metric.mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨c,hc',rfl⟩
    dsimp only
    rw [Fin.sum_univ_two,hc]
    have e := hc'.2
    rw [Fin.sum_univ_two] at e
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_neg,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (hc'.1 0),abs_of_nonneg (hc'.1 1),← add_mul,e,one_mul]
  · intro hx
    rw [norm_one,norm_one] at hx
    obtain ⟨t,ht,he⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ x = t • w 0 := by
      by_cases h : w 0 0 = 0
      · rw [h,abs_zero,abs_nonpos_iff] at hx
        refine ⟨0,by norm_num,?_⟩
        ext i; fin_cases i; simpa using hx
      · refine ⟨x 0/w 0 0,by rwa [abs_div,div_le_one (abs_pos.mpr h)],?_⟩
        ext i; fin_cases i
        exact (div_mul_cancel₀ _ h).symm
    obtain ⟨l,u⟩ := abs_le.mp ht
    let c : Chart 2 := ![(1+t)/2,(1-t)/2]
    refine ⟨c,⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i <;> simp [c] <;> linarith
    · rw [Fin.sum_univ_two]; simp [c]; ring
    · dsimp only
      rw [Fin.sum_univ_two,hc,he]
      change ((1+t)/2) • w 0 + ((1-t)/2) • (-w 0) = t • w 0
      module

theorem interval_comparison : FejesToth 1 := by
  intro v w r _ hw hpos eq
  have e := interval w hw.1
  rw [e] at eq ⊢
  rcases le_total r ‖w 0‖ with h|h
  · rw [Set.inter_eq_left.mpr (Metric.closedBall_subset_closedBall h)]
    exact measureReal_mono Set.inter_subset_left (isCompact_closedBall _ _).measure_lt_top.ne
  · rw [Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall h),← eq]
    exact measureReal_mono Set.inter_subset_right (ENNReal.toReal_pos_iff.mp hpos).2.ne

#check interval_comparison
#print axioms interval_comparison

end PachSelection.ApexSection

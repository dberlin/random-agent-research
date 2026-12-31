module

public import CapRealize

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset
open scoped Classical
variable {k n : ℕ} {α : Type} [Fintype α]
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

def points (x : Fin n → E) := univ.image x

/-- The coarser obstruction grid still controls every subset of a single
    sampled color. Counts are converted to masses using the common
    allocation bound for the refined grid. -/
lemma selected_mass (μ : Measure E) [IsProbabilityMeasure μ] (P : Partition k α)
    (A : Allocation (P.weight μ) n) (q : E → E)
    (hq : ∀ x y, P.tag x = P.tag y → q x = q y)
    (x : Fin n → E) (hx : ∀ i, P.tag (x i) = A.cell i) (Y : Finset E) (hy : Y ⊆ points x) :
    (Y.card:ℝ) ≤ ((n:ℝ)+Fintype.card α)*μ.real (q ⁻¹' (q '' (↑Y : Set E))) := by
  classical
  let S := Y.image P.tag
  let f := fun a => if a ∈ S then (1:ℝ) else 0
  have hc : Y ⊆ (univ.filter fun i => A.cell i ∈ S).image x := by
    intro y h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hy h)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x j,h,hx j⟩⟩,rfl⟩
  have hi : (Y.card:ℝ) ≤ ∑ i, f (A.cell i) := by
    have e : (∑ i, f (A.cell i)) = ((univ.filter fun i => A.cell i ∈ S).card:ℝ) := by
      simp only [f,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [e]
    exact Nat.cast_le.mpr ((card_le_card hc).trans card_image_le)
  have hsum : (∑ a, P.weight μ a * f a) = μ.real (P.tag ⁻¹' (↑S : Set α)) := by
    simp only [f,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact sum_measureReal_preimage_singleton S (fun a _ => P.measurable a)
  have hs : P.tag ⁻¹' (↑S : Set α) ⊆ q ⁻¹' (q '' (↑Y : Set E)) := by
    intro y h
    obtain ⟨z,hz,he⟩ := mem_image.mp (show P.tag y ∈ S from h)
    exact ⟨z,hz,hq z y he⟩
  refine (hi.trans (A.charge f (fun a => by unfold f; split <;> norm_num))).trans ?_
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)

/-- The same words that realize the moments and coupling are forced to
    lose one color at the advertised `4ρ` fraction. -/
theorem selected (μ : Measure E) [IsProbabilityMeasure μ] (P : Partition k α)
    (A : Allocation (P.weight μ) n) (q : E → E)
    (hq : ∀ x y, P.tag x = P.tag y → q x = q y)
    {K : Set E} (X : ι → Fin n → E) (hx : ∀ i j, X i j ∈ K ∧ P.tag (X i j) = A.cell j)
    (large : 7*Fintype.card α ≤ n) {r : ℝ} (hr : 0 < r)
    (grid : ∀ Y : ι → Finset E, (∀ i, (↑(Y i) : Set E) ⊆ K) → ∀ p : E,
      (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
      ∃ i, μ.real (q ⁻¹' (q '' (↑(Y i) : Set E))) < 7/2*r)
    (Y : ι → Finset E) (hy : ∀ i, Y i ⊆ points (X i)) (p : E)
    (hp : ∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) :
    ∃ i, ((Y i).card:ℝ) ≤ 4*r*n := by
  have hK (i : ι) : (↑(Y i) : Set E) ⊆ K := by
    intro y h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (hy i h)
    exact (hx i j).1
  obtain ⟨i,h⟩ := grid Y hK p hp
  have estimate := selected_mass μ P A q hq (X i) (fun j => (hx i j).2) (Y i) (hy i)
  have le : 7*(Fintype.card α:ℝ) ≤ n := by exact_mod_cast large
  refine ⟨i,estimate.trans ((mul_le_mul_of_nonneg_left h.le (by positivity)).trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right le hr.le]

end PachSelection.LiftBound.Cap

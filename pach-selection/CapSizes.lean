module

public import CapPopulation
public import LogObstruction

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset Metric
variable {k : ℕ} {M : ℝ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

def Obstructs {n : ι → ℕ} (X : ∀ i, Fin (n i) → E) (b : ℝ) :=
  ∀ Y : ι → Finset E, (∀ i, Y i ⊆ points (X i)) → ∀ p : E,
    (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
    ∃ i, ((Y i).card:ℝ) ≤ b * n i

/-- Fix the mesh, the common threshold, and the loss parameter before
    choosing any sample size. The allocation is exposed so it can also
    certify empirical moments and a coupling on exactly this sample. -/
theorem sized_grid (hk : 0 < k) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (K : ι → Set E)
    (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (α : Type) (_ : Fintype α) (P : Partition k α) (N : ℕ),
      (∀ i, ∀ x ∈ K i, ∀ y ∈ K i, P.tag x = P.tag y → dist (direction x).val (direction y).val ≤ η) ∧
      ∀ n : ι → ℕ, (∀ i, N ≤ n i) →
        ∃ (A : ∀ i, Allocation (P.weight (C i).μ) (n i)) (X : ∀ i, Fin (n i) → E),
          Joint X ∧ (∀ i j, X i j ∈ K i ∧ P.tag (X i j) = (A i).cell j) ∧
          Obstructs X (M * regularSolidAngle k + δ) := by
  let b := M * regularSolidAngle k + δ/2
  have hb : 0 < b := add_pos_of_nonneg_of_pos (mul_nonneg hM (regularSolidAngle_pos hk).le) (half_pos hδ)
  obtain ⟨q,hq,hf,bound⟩ := grid_obstruction C K hc hK hb (by
    intro S p hp
    obtain ⟨i,hi⟩ := density_selection hk hM C hC S p hp
    exact ⟨i,hi.trans_lt (lt_add_of_pos_right _ (half_pos hδ))⟩)
  obtain ⟨α,inst,P,coarse,mesh⟩ := refine_grid (isCompact_iUnion hc) q hq hf hη
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card α:ℝ) * b / (δ/2))
  refine ⟨α,inst,P,N,fun i x hx y hy => mesh x (Set.mem_iUnion.mpr ⟨i,hx⟩)
    y (Set.mem_iUnion.mpr ⟨i,hy⟩),?_⟩
  intro n hn
  let A (i : ι) := Classical.choice (allocate _ (fun _ => measureReal_nonneg)
    (P.total (C i).μ) (n i))
  obtain ⟨X,hx,mem⟩ := allocation_realize hk C hC K hc hK P n A
  refine ⟨A,X,hx,mem,?_⟩
  intro Y sub p hp
  have inside (i : ι) : (↑(Y i) : Set E) ⊆ K i := by
    intro x h
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub i h)
    exact (mem i j).1
  obtain ⟨i,hi⟩ := bound Y inside p hp
  have estimate := selected_mass (C i).μ P (A i) q coarse (X i) (fun j => (mem i j).2) (Y i) (sub i)
  have margin := (div_le_iff₀ (half_pos hδ)).mp (hN.le.trans (Nat.cast_le.mpr (hn i)))
  refine ⟨i,estimate.trans ((mul_le_mul_of_nonneg_left hi.le (by positivity)).trans ?_)⟩
  unfold b at margin ⊢
  linarith only [margin]

/-- Finite-sampling consequence for arbitrary compact supports, including
    distinct indexed points and joint general position across colors. -/
theorem joint_samples (hk : 0 < k) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (K : ι → Set E)
    (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ι → ℕ, (∀ i, N ≤ n i) → ∃ X : ∀ i, Fin (n i) → E,
      Joint X ∧ (∀ i, (points (X i)).card = n i ∧ (↑(points (X i)) : Set E) ⊆ K i) ∧
      Obstructs X (M * regularSolidAngle k + δ) := by
  obtain ⟨_,_,_,N,_,sample⟩ := sized_grid hk hM C hC K hc hK hδ zero_lt_one
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨_,X,hx,mem,obstruction⟩ := sample n hn
  refine ⟨X,hx,fun i => ⟨hx.card i,?_⟩,obstruction⟩
  intro x h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact (mem i j).1

end PachSelection.LiftBound.Cap

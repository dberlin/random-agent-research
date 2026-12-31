module

public import LogObstruction
public import PachLiftSample

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Filter Finset MeasureTheory
variable {k : ℕ} {M : ℝ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

/-- One common grid controls arbitrarily and independently chosen large
    sample sizes in all colors. No approximation premise is placed on
    the compact laws or on the subsequently selected subfamilies. -/
theorem density_samples (hk : 0 < k) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (K : ι → Set E)
    (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ι → ℕ, (∀ i, N ≤ n i) →
      ∃ X : ι → Finset E, (∀ i, (X i).card = n i ∧ (↑(X i) : Set E) ⊆ K i) ∧
        ∀ Y : ι → Finset E, (∀ i, Y i ⊆ X i) → ∀ p : E,
        (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
        ∃ i, ((Y i).card : ℝ) ≤ (M * regularSolidAngle k + δ) * n i := by
  let b := M * regularSolidAngle k + δ/2
  have hb : 0 < b := add_pos_of_nonneg_of_pos (mul_nonneg hM (regularSolidAngle_pos hk).le) (half_pos hδ)
  obtain ⟨q,hq,hfin,restrict⟩ := grid_obstruction C K hc hK hb (by
    intro S p hp
    obtain ⟨i,hi⟩ := density_selection hk hM C hC S p hp
    exact ⟨i,hi.trans_lt (lt_add_of_pos_right _ (half_pos hδ))⟩)
  choose m sample using fun i => cell_sample hk (C i) (K i) (hK i) q hq hfin
  have ev : ∀ᶠ s : ℕ in atTop, ∀ i, (m i:ℝ) * b ≤ s * (δ/2) := by
    refine eventually_all.mpr fun i => ?_
    exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((m i:ℝ)*b/(δ/2)))).mono
      fun _ h => (div_le_iff₀ (half_pos hδ)).mp h
  obtain ⟨N,large⟩ := eventually_atTop.1 ev
  refine ⟨N,fun n hn => ?_⟩
  choose X hX sub round using fun i => sample i (n i)
  refine ⟨X,fun i => ⟨hX i,sub i⟩,fun Y hY p hp => ?_⟩
  obtain ⟨i,hi⟩ := restrict Y (fun i => (coe_subset.mpr (hY i)).trans (sub i)) p hp
  have margin := large (n i) (hn i) i
  refine ⟨i,(round i _ (hY i)).trans ((mul_le_mul_of_nonneg_left hi.le
    (by positivity : 0 ≤ (n i:ℝ) + m i)).trans ?_)⟩
  unfold b at margin ⊢
  linarith only [margin]

end PachSelection.LiftBound

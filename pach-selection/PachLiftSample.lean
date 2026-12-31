module

public import PachLiftSharp
public import PachLiftCells

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Finset Filter Topology Metric
variable {k : ℕ} {M : ℝ}
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

/-- One finite partition detects all common-point configurations, uniformly
in the number of chosen points and the location of the apex. -/
theorem grid_obstruction (C : ι → CompactColor k) (K : ι → Set E)
    (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0)
    {b : ℝ} (hb : 0 < b)
    (hbound : ∀ S : ι → Set E, ∀ p : E,
      (∀ y : ι → E, (∀ i, y i ∈ S i) → p ∈ convexHull ℝ (Set.range y)) →
      ∃ i, (C i).μ.real (S i) < b) :
    ∃ q : E → E, Measurable q ∧ (Set.range q).Finite ∧
      ∀ Y : ι → Finset E, (∀ i, (↑(Y i) : Set E) ⊆ K i) → ∀ p : E,
      (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
      ∃ i, (C i).μ.real (q ⁻¹' (q '' (↑(Y i) : Set E))) < b := by
  classical
  obtain ⟨R,hR⟩ := (isCompact_iUnion hc).isBounded.subset_closedBall 0
  have hsub (i : ι) : K i ⊆ closedBall 0 R := (Set.subset_iUnion K i).trans hR
  obtain ⟨q,hq,hf,hlim⟩ := exists_finite_grid k
  let ε (j : ℕ) := 1/((j:ℝ)+1)
  have he (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n hn using fun j => (hlim R (ε j) (he j)).exists
  by_contra! h
  choose Y hY p hp hm using fun j => h (q (n j)) (hq _) (hf _)
  choose g hg hm' using fun j i => collapse (C i) (hK i) (q (n j)) (Y j i) (hY j i)
    (he j) (fun x hx => hn j x (hsub i hx))
  have hl (j : ℕ) (i : ι) : ENNReal.ofReal b ≤ (C i).μ (g j i ⁻¹' (↑(Y j i) : Set E)) :=
    (ENNReal.ofReal_le_ofReal (hm j i)).trans (by rw [ofReal_measureReal]; exact hm' j i)
  have hne (j : ℕ) (i : ι) : (Y j i).Nonempty := by
    by_contra! hem
    have h₀ := hl j i
    rw [hem,coe_empty,Set.preimage_empty,measure_empty] at h₀
    exact (ENNReal.ofReal_pos.mpr hb).not_ge h₀
  have hpb (j : ℕ) : p j ∈ closedBall 0 R := by
    choose y hy using hne j
    apply convexHull_min _ (convex_closedBall (0:E) R) (hp j y hy)
    rintro _ ⟨i,rfl⟩
    exact hsub i (hY j i (hy i))
  obtain ⟨u,z,hu,hz⟩ := exists_limit_hull p (fun j i => (↑(Y j i) : Set E))
    (Eventually.of_forall hpb) hp
  have hg' (i : ι) (_r δ : ℝ) (hδ : 0 < δ) : ∀ᶠ j in (u : Filter ℕ),
      ∀ x ∈ closedBall (0:E) _r, dist (g j i x) x ≤ δ := by
    filter_upwards [(ht.eventually (gt_mem_nhds (half_pos hδ))).filter_mono hu] with j hj x _
    exact (hg j i x).trans ((add_le_add hj.le hj.le).trans_eq (add_halves δ))
  choose S _ hmass hs using fun i => exists_closed_limit_color (C i).μ u (fun j => g j i)
    (fun j => (↑(Y j i) : Set E)) b (hg' i) (fun j => hl j i)
  obtain ⟨i,hi⟩ := hbound S z (fun y hy => hz y fun i => hs i _ (hy i))
  have h₁ := ENNReal.toReal_mono (measure_ne_top _ _) (hmass i)
  rw [ENNReal.toReal_ofReal hb.le] at h₁
  exact hi.not_ge h₁

/-- For every sufficiently large common size, take samples of distinct
points inside the original compact full-measure sets. Every common-point
selection loses some color down to `Mρₖ+ε` or less. -/
theorem finite_bound (hk : 0 < k) (pl : 2 ≤ k → ApexGap.PrekopaLeindler k)
    (ft : 3 ≤ k → ApexSection.FejesToth (k-1)) (hM : 0 ≤ M) (C : ι → CompactColor k)
    (hC : ∀ i, DensityBound (C i) M) (K : ι → Set E)
    (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ X : ι → Finset E, (∀ i, (X i).card = n ∧ (↑(X i) : Set E) ⊆ K i) ∧
      ∀ Y : ι → Finset E, (∀ i, Y i ⊆ X i) → ∀ p : E,
      (∀ y : ι → E, (∀ i, y i ∈ Y i) → p ∈ convexHull ℝ (Set.range y)) →
      ∃ i, ((Y i).card : ℝ) ≤ (M * regularSolidAngle k + δ) * n := by
  let b := M * regularSolidAngle k + δ/2
  have hb : 0 < b := add_pos_of_nonneg_of_pos (mul_nonneg hM (regularSolidAngle_pos hk).le) (half_pos hδ)
  obtain ⟨q,hq,hf,h⟩ := grid_obstruction C K hc hK hb (fun S p hp => by
    obtain ⟨i,hi⟩ := selection_bound hk pl ft hM C hC S p hp
    exact ⟨i,hi.trans_lt (lt_add_of_pos_right _ (half_pos hδ))⟩)
  choose m hsample using fun i => cell_sample hk (C i) (K i) (hK i) q hq hf
  have hnum : ∀ᶠ n : ℕ in atTop, ∀ i, (m i:ℝ) * b ≤ n * (δ/2) :=
    eventually_all.mpr fun i => (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((m i:ℝ) * b / (δ/2)))).mono fun _ hn => (div_le_iff₀ (half_pos hδ)).mp hn
  filter_upwards [hnum] with n hn
  choose X hcard hsub hround using fun i => hsample i n
  refine ⟨X,fun i => ⟨hcard i,hsub i⟩,?_⟩
  intro Y hY p hp
  obtain ⟨i,hi⟩ := h Y (fun i => (coe_subset.mpr (hY i)).trans (hsub i)) p hp
  refine ⟨i,(hround i (Y i) (hY i)).trans ((mul_le_mul_of_nonneg_left hi.le
    (by positivity : 0 ≤ (n:ℝ) + m i)).trans ?_)⟩
  have h₁ := hn i
  unfold b at h₁ ⊢
  linarith only [h₁]

end PachSelection.LiftBound

module

public import PachConeGame
public import PachBorelImage

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open MeasureTheory Finset Metric
variable {k : ℕ}
local notation "E" => PachPoint k

/-- Distinct representatives from a prescribed full-measure set. The
cardinality correction is at most the number of cells; no rounding cost
is charged to any individual selected subset. -/
theorem cell_sample (hk : 0 < k) (C : CompactColor k) (K : Set E) (hK : C.μ Kᶜ = 0)
    (q : E → E) (hq : Measurable q) (hf : (Set.range q).Finite) :
    ∃ m : ℕ, ∀ n : ℕ, ∃ X : Finset E, X.card = n ∧ (↑X : Set E) ⊆ K ∧
      ∀ Y : Finset E, Y ⊆ X → (Y.card:ℝ) ≤ ((n:ℝ)+m)*C.μ.real (q ⁻¹' (q '' (↑Y : Set E))) := by
  classical
  let : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let S := hf.toFinset
  let w (j : E) := C.μ.real (q ⁻¹' {j})
  have hs (s : Finset E) : ∑ j ∈ s, w j = C.μ.real (q ⁻¹' (↑s : Set E)) :=
    sum_measureReal_preimage_singleton s (fun j _ => hq (measurableSet_singleton j))
  have hw : ∑ j ∈ S, w j = 1 := by
    rw [hs,show (↑S : Set E) = Set.range q from hf.coe_toFinset,Set.preimage_range,probReal_univ]
  refine ⟨S.card,fun n => ?_⟩
  let N := (n:ℝ)+S.card
  have cell (j : E) : ∃ F : Finset E, (↑F : Set E) ⊆ K ∩ q ⁻¹' {j} ∧ F.card = ⌊N*w j⌋₊ := by
    rcases (K ∩ q ⁻¹' {j}).finite_or_infinite with h|h
    · have hm : C.μ (q ⁻¹' {j}) = 0 := by
        apply measure_mono_null (t := Kᶜ ∪ (K ∩ q ⁻¹' {j}))
        · exact fun x hx => (em (x ∈ K)).elim (fun h => Or.inr ⟨h,hx⟩) Or.inl
        · exact measure_union_null hK (C.ac (h.measure_zero volume))
      exact ⟨∅,by simp,by simp [w,Measure.real,hm]⟩
    · exact h.exists_subset_card_eq _
  choose F hF hf' using cell
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    exact (show q x = i from (hF i hi).2).symm.trans (show q x = j from (hF j hj).2)
  have htot : n ≤ (S.biUnion F).card := by
    rw [card_biUnion (hd.set_pairwise _)]
    have he := sum_le_sum (s := S) fun j _ => (Nat.lt_floor_add_one (N*w j)).le
    rw [← mul_sum,hw,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
    have h : (n:ℝ) ≤ ∑ j ∈ S, (⌊N*w j⌋₊:ℝ) := by unfold N at he; linarith only [he]
    simp only [hf']
    exact_mod_cast h
  obtain ⟨X,hX,hcard⟩ := exists_subset_card_eq htot
  refine ⟨X,hcard,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hX hx)
    exact (hF j hj).1
  · intro Y hY
    have hi : Y ⊆ (Y.image q).biUnion F := by
      intro y hy
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hX (hY hy))
      exact mem_biUnion.mpr ⟨j,mem_image.mpr ⟨y,hy,(hF j hj).2⟩,hj⟩
    apply (Nat.cast_le.mpr (card_le_card hi)).trans
    rw [card_biUnion (hd.set_pairwise _),Nat.cast_sum,← coe_image,← hs,mul_sum]
    apply sum_le_sum
    intro j _
    rw [hf']
    exact Nat.floor_le (mul_nonneg (by unfold N; positivity) measureReal_nonneg)

/-- Collapse each occupied fiber to a selected point of that fiber. On
unoccupied fibers keep the identity, so the distortion bound is global. -/
theorem collapse (C : CompactColor k) {K : Set E} (hK : C.μ Kᶜ = 0) (q : E → E)
    (Y : Finset E) (hY : (↑Y : Set E) ⊆ K) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ x ∈ K, dist (q x) x ≤ ε) :
    ∃ g : E → E, (∀ x, dist (g x) x ≤ ε + ε) ∧
      C.μ (q ⁻¹' (q '' (↑Y : Set E))) ≤ C.μ (g ⁻¹' (↑Y : Set E)) := by
  classical
  have pick (x : E) : ∃ y : E, dist y x ≤ ε + ε ∧
      (x ∈ K → q x ∈ q '' (↑Y : Set E) → y ∈ Y) := by
    by_cases h : x ∈ K ∧ q x ∈ q '' (↑Y : Set E)
    · obtain ⟨y,hy,he⟩ := h.2
      refine ⟨y,(dist_triangle_left y x (q x)).trans ?_,fun _ _ => hy⟩
      exact add_le_add (he ▸ hd y (hY hy)) (hd x h.1)
    · exact ⟨x,by rw [dist_self]; positivity,fun hx hq => (h ⟨hx,hq⟩).elim⟩
  choose g hg hg' using pick
  refine ⟨g,hg,?_⟩
  have hs : q ⁻¹' (q '' (↑Y : Set E)) ⊆ Kᶜ ∪ g ⁻¹' (↑Y : Set E) := by
    intro x hx
    exact (em (x ∈ K)).elim (fun h => Or.inr (hg' x h hx)) Or.inl
  exact (measure_mono hs).trans ((measure_union_le _ _).trans_eq (by rw [hK,zero_add]))

end PachSelection.LiftBound

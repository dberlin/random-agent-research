module

public import PachSharp
public import PachBorelGrid
public import PachBorelImage
public import PachBorelMass
public import PachBorelHull

/-! # Closed selections for arbitrary Borel probability measures -/

@[expose] public section
namespace PachSelection
open MeasureTheory Metric Filter Topology Finset Real

variable {k : ℕ} {c : ℝ}

/-- One common point for all transversals of closed sets of the indicated masses. -/
def MeasureGuarantees (k : ℕ) (c : ℝ) : Prop :=
  ∀ (μ : Fin (k+1) → Measure (PachPoint k)) [∀ i, IsProbabilityMeasure (μ i)],
    ∃ (S : Fin (k+1) → Set (PachPoint k)) (z : PachPoint k),
      (∀ i, IsClosed (S i) ∧ ENNReal.ofReal c ≤ μ i (S i)) ∧
      ∀ x : Fin (k+1) → PachPoint k, (∀ i, x i ∈ S i) → z ∈ convexHull ℝ (Set.range x)

private theorem grid_selection (h : WeightedGuarantees k c)
    (μ : Fin (k+1) → Measure (PachPoint k)) [∀ i, IsProbabilityMeasure (μ i)]
    (q : PachPoint k → PachPoint k) (hq : Measurable q) (hf : (Set.range q).Finite) :
    ∃ (Y : Fin (k+1) → Set (PachPoint k)) (z : PachPoint k),
      (∀ i, ENNReal.ofReal c ≤ μ i (q ⁻¹' Y i)) ∧
      ∀ x : Fin (k+1) → PachPoint k, (∀ i, x i ∈ Y i) → z ∈ convexHull ℝ (Set.range x) := by
  classical
  choose S p hp hs he using fun i => exists_image_law (μ i) q hq hf
  let : ∀ i, Nonempty ↥(S i) := by
    intro i
    by_contra ht
    let : IsEmpty ↥(S i) := not_nonempty_iff.mp ht
    have hh := hs i
    simp at hh
  obtain ⟨T, z, hT, hz⟩ := h (fun i => ↥(S i)) p hp hs (fun _ j => j.val)
  refine ⟨fun i => Subtype.val '' (T i : Set ↥(S i)), z, fun i => ?_, fun x hx => ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (hT i)).trans_eq (he i (T i))
  · choose j hj hje using hx
    have hje' : (fun i => (j i).val) = x := funext hje
    rw [← hje']
    exact hz j hj

/-- Transfer the exact retained fraction. One ultrafilter is used for all colors and
all neighborhoods, so the limiting sets still admit simultaneous transversals. -/
theorem WeightedGuarantees.measures (h : WeightedGuarantees k c) (hc : 0 < c) :
    MeasureGuarantees k c := by
  classical
  intro μ _
  obtain ⟨q, hq, hf, hlim⟩ := exists_finite_grid k
  choose Y p hmass hp using fun j => grid_selection h μ (q j) (hq j) (hf j)
  obtain ⟨R, _, hR⟩ := exists_common_ball μ hc
  have hb : ∀ᶠ j : ℕ in atTop, p j ∈ closedBall 0 (R + 1) := by
    filter_upwards [hlim R 1 zero_lt_one] with j hj
    have hmeet (i) : ∃ x ∈ closedBall (0 : PachPoint k) R, q j x ∈ Y j i := by
      by_contra! hn
      have hs : q j ⁻¹' Y j i ⊆ (closedBall 0 R)ᶜ := fun x hx hball => hn x hball hx
      exact (hR i).not_ge ((hmass j i).trans (measure_mono hs))
    choose x hx hy using hmeet
    apply convexHull_min _ (convex_closedBall (0 : PachPoint k) (R + 1)) (hp j _ hy)
    rintro _ ⟨i, rfl⟩
    exact mem_closedBall.mpr ((dist_triangle _ (x i) _).trans
      ((add_le_add (hj _ (hx i)) (mem_closedBall.mp (hx i))).trans_eq (add_comm _ _)))
  obtain ⟨u, z, hu, hz⟩ := exists_limit_hull p Y hb hp
  choose S hclosed hmass' hclose using fun i => exists_closed_limit_color (μ i) u q
    (fun j => Y j i) c (fun r ε hε => (hlim r ε hε).filter_mono hu) (fun j => hmass j i)
  exact ⟨S, z, fun i => ⟨hclosed i, hmass' i⟩, fun x hx => hz x fun i => hclose i _ (hx i)⟩

/-- The sharp lower estimate is uniform in arbitrary Borel probability measures,
including measures with atoms and coincident supports. -/
theorem eventually_measure_guarantees : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    MeasureGuarantees k (exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1))) := by
  obtain ⟨A, hA, h⟩ := eventually_weighted_guarantees
  refine ⟨A, hA, h.mono fun k hk => hk.measures ?_⟩
  exact div_pos (exp_pos _) (mul_pos (by exact_mod_cast Nat.factorial_pos k)
    (ballKappa_pos (Nat.succ_pos k)))

end PachSelection

end

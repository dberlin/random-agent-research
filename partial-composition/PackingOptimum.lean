module
public import PackingSupport
public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset Real
open ProductLaw (walshCoeff walsh_expansion HasWeightedDeg)
open scoped Classical

variable {I : Type} [Fintype I] {f : Promise (Cube I)} {x : Cube I} {b : Bool}

def active (Q : Cube I → ℝ) : Finset (Finset I) :=
  univ.filter fun s => walshCoeff Q s ≠ 0

private theorem expand (Q : Cube I → ℝ) (y : Cube I) :
    Q y = ∑ s ∈ active Q, walshCoeff Q s * Interpolate.χ s y := by
  refine (walsh_expansion Q y).trans ?_
  symm
  exact sum_subset (filter_subset _ _) fun s hs hout => by
    have eq : walshCoeff Q s = 0 := by simpa [active] using hout
    rw [eq, zero_mul]

/-- The maximizing monomial is in the intrinsic, nonzero multilinear support. -/
theorem support_sensitive {p : Cube I → ℝ} (hx : f x = some b) (nn : ∀ y, 0 ≤ p y)
    (legal : ∀ y, ¬ Opposite f x y → p y = 0)
    (Q : Cube I → ℝ) (hb : ∀ y, |Q y| ≤ 1)
    (hq : ∀ y t, f y = some t → 1/3 ≤ sgn t * Q y) :
    let price := fun s : Finset I => ∑ i ∈ s, √(load (ordinary I) x p i)
    ∃ s ∈ active Q, (∀ t ∈ active Q, price t ≤ price s) ∧
      ∑ y, p y ≤ 3 * π^2 / 4 * (price s)^2 :=
  support_max hx nn legal Q (active Q) (walshCoeff Q) (expand Q) hb hq

/-- Weighted approximate degree on the sign cube, using the unique multilinear expansion. -/
def weightedDegrees (w : I → ℝ) (f : Promise (Cube I)) : Set ℝ :=
  {L | ∃ Q, HasWeightedDeg w L Q ∧ (∀ y, |Q y| ≤ 1) ∧
    ∀ y t, f y = some t → 1/3 ≤ sgn t * Q y}

private theorem attained_price (w : I → ℝ) (hx : f x = some b) {L : ℝ}
    (h : L ∈ weightedDegrees w f) :
    ∃ s : Finset I, (∑ i ∈ s, w i) ∈ weightedDegrees w f ∧ ∑ i ∈ s, w i ≤ L := by
  obtain ⟨Q,deg,hb,hq⟩ := h
  have ne : (active Q).Nonempty := by
    by_contra! he
    have pos := hq x b hx
    rw [expand Q x, he, sum_empty, mul_zero] at pos
    norm_num at pos
  obtain ⟨s,hs,best⟩ := exists_max_image (active Q) (fun t => ∑ i ∈ t, w i) ne
  refine ⟨s,⟨Q,?_,hb,hq⟩,le_of_not_gt fun bad => (mem_filter.mp hs).2 (deg s bad)⟩
  intro t ht
  by_contra hn
  exact ht.not_ge (best t (mem_filter.mpr ⟨mem_univ _,hn⟩))

/-- The minimum exists even with zero and incommensurable weights, and the
    packing inequality holds at that very minimum. -/
theorem weighted_minimum {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : f x = some b) :
    ∃ L, IsLeast (weightedDegrees w f) L ∧
      cost (ordinary I) f x (fun i => w i ^ 2) ≤ 3 * π^2 / 4 * L^2 := by
  let S := (univ : Finset (Finset I)).filter fun s => (∑ i ∈ s, w i) ∈ weightedDegrees w f
  have nonempty : S.Nonempty := by
    obtain ⟨_,Q,_,hb,hq⟩ := exists_degree (ordinary I) f
    have full : (∑ i, w i) ∈ weightedDegrees w f := by
      refine ⟨Q,fun s hs => False.elim (hs.not_ge ?_),hb,hq⟩
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hw i
    exact ⟨univ,mem_filter.mpr ⟨mem_univ _,full⟩⟩
  obtain ⟨s,hs,best⟩ := exists_min_image S (fun t => ∑ i ∈ t, w i) nonempty
  have good := (mem_filter.mp hs).2
  refine ⟨_,⟨good,?_⟩,?_⟩
  · intro L hL
    obtain ⟨t,ht,le⟩ := attained_price w hx hL
    exact (best t (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans le
  obtain ⟨Q,deg,hb,hq⟩ := good
  obtain ⟨p,feas,eq⟩ := (maximum (ordinary I) f x (fun i => sq_nonneg (w i))).1
  rw [← eq]
  refine feas.support_bound (fun i => sq_nonneg (w i)) hx Q (active Q) (walshCoeff Q)
    (expand Q) hb hq (sum_nonneg fun i _ => hw i) ?_
  intro t ht
  simp only [Real.sqrt_sq (hw _)]
  exact le_of_not_gt fun bad => (mem_filter.mp ht).2 (deg t bad)

#check support_sensitive
#print axioms support_sensitive
#check weighted_minimum
#print axioms weighted_minimum
end PartialComposition.FractionalPacking

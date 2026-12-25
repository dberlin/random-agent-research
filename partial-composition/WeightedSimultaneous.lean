module
public import WeightedClosed
public import WeightedFinite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Certificate

variable {N : ℕ} {w : Fin N → ℕ} {W : ℝ} {f : Promise (Cube (Fin N))} {γ : Fin N → ℝ}

/-- One mean for every forced real input, including all cube faces. -/
theorem HasWitness.simultaneous
    (h : HasWitness (fun i => (w i : ℝ) / γ i) {x | f x = some false} {y | f y = some true} W)
    (pos : ∀ i, 0 < w i) (hg : ∀ i, 0 < γ i) (nn : 0 ≤ W) :
    ∃ (D : ℕ) (m : (Fin N → ℝ) → ℝ), ((2*D : ℕ) : ℝ) ≤ 19300*W ∧
      Budget w (fun i z => z i) D m ∧ Cone w (fun i z => z i) D (fun z => 1 - m z ^ 2) ∧
      ∀ t b, Forced f γ t b → 3/5 ≤ sgn b * (2 * m t^2 - 1) := by
  classical
  obtain ⟨D,cost,tests⟩ := h.finite_margins pos hg nn
  let J := {x : (Fin N → ℝ) × Bool // Forced f γ x.1 x.2}
  let C (x : J) := {m : (Fin N → ℝ) → ℝ | 3/5 ≤ sgn x.val.2 * (2 * m x.val.1 ^ 2 - 1)}
  have closed (x : J) : IsClosed (C x) := isClosed_le continuous_const (by fun_prop)
  obtain ⟨m,⟨hm,hc⟩,all⟩ := (compact_means pos D).inter_iInter_nonempty C closed (by
    intro s
    obtain ⟨m,hm,hc,good⟩ := tests s (fun j => j.val.val.1) (fun j => j.val.val.2)
      (fun j => j.val.property)
    exact ⟨m,⟨hm,hc⟩,Set.mem_iInter₂.mpr fun j hj => good ⟨j,hj⟩⟩)
  exact ⟨D,m,cost,hm,hc,fun t b ht => Set.mem_iInter.mp all ⟨(t,b),ht⟩⟩

/-- Integer-cost form of the unequal-margin theorem. The cost includes the
multipliers, and the identities are identities of functions on real space. -/
theorem HasWitness.integer_margins
    (h : HasWitness (fun i => (w i : ℝ) / γ i) {x | f x = some false} {y | f y = some true} W)
    (pos : ∀ i, 0 < w i) (hg : ∀ i, 0 < γ i) (nn : 0 ≤ W) :
    ∃ (D : ℕ) (P m : (Fin N → ℝ) → ℝ), ((2*D : ℕ) : ℝ) ≤ 19300*W ∧
      Budget w (fun i z => z i) (2*D) P ∧ Budget w (fun i z => z i) D m ∧
      (∀ z, (1 + P z)/2 = m z ^ 2) ∧ Cone w (fun i z => z i) D (fun z => (1 - P z)/2) ∧
      (∀ t, (∀ i, |t i| ≤ 1) → |P t| ≤ 1) ∧ ∀ t b, Forced f γ t b → 3/5 ≤ sgn b * P t := by
  obtain ⟨D,m,cost,hm,hc,good⟩ := h.simultaneous pos hg nn
  refine ⟨D,fun t => 2*m t ^ 2 - 1,m,cost,?_,hm,fun z => by ring,?_,?_,good⟩
  · simpa only [two_mul, sq] using ((hm.mul hm).smul 2).sub (Budget.constant 1)
  · convert hc using 1
    funext z; ring
  · intro t ht
    have e : 0 ≤ 1 - m t ^ 2 := hc.nonneg (z:=t) ht
    exact abs_le.mpr ⟨by linarith [sq_nonneg (m t)],by linarith⟩

#check HasWitness.simultaneous
#print axioms HasWitness.simultaneous
#check HasWitness.integer_margins
#print axioms HasWitness.integer_margins
end PartialComposition.Weighted

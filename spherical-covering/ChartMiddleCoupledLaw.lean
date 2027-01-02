module

public import ChartMiddleCoupledChoice

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled
open ChartQuotient ChartHighQuotient ChartGaussian.Moments.Mass.Taylor
open Cost (Pattern)

/-- The total degree-six witness is checked once per sign, irrespective
of how many angular rows or tangent choices will reuse it. -/
structure Proposal where
  e : Bool → Dyad
  ell : Bool → Dyad
  cubic : Bool → Pattern → Dyad

noncomputable def Proposal.law (g : Proposal) : Law :=
  ⟨fun j => (g.e j).ball,fun j => (g.ell j).ball,fun j p => (g.cubic j p).ball⟩

def Proposal.side (g : Proposal) (n : ℕ) (x : Bank) (j : Bool) :=
  let D := x n j []
  Compute.close (Compute.E x n j) D (g.e j).model &&
  Compute.close (Compute.L x n j) D (g.ell j).model &&
  (Regular.patterns 6).all fun p => if p.sum = 6 ∧ p.SortedGE then
    Compute.close (x n j p) D (g.cubic j p).model else true

def Proposal.accepts (g : Proposal) (n : ℕ) (x : Bank) :=
  [false,true].all (g.side n x)

theorem Proposal.checked {g : Proposal} {n : ℕ} {x : Bank} {b : Table} (h : Fits x b)
    (ht : g.accepts n x = true) : g.law.Checks b n := by
  have hj (j : Bool) := List.all_eq_true.mp ht j (by cases j <;> simp)
  simp only [Proposal.side,Bool.and_eq_true] at hj
  refine ⟨fun j => Compute.close_sound (Compute.E_fits h _ _) (h ..) (g.e j).fits (hj j).1.1,
    fun j => Compute.close_sound (Compute.L_fits h _ _) (h ..) (g.ell j).fits (hj j).1.2,?_⟩
  intro j p hs hp he
  have hh := List.all_eq_true.mp (hj j).2 _ (Regular.patterns_mem hp he.le)
  rw [ite_eq_left ⟨he,hs⟩] at hh
  exact Compute.close_sound (h ..) (h ..) (g.cubic j p).fits hh

namespace Compute

def slice (n : ℕ) (x : Bank) (a : Model) (j : Bool) (t : ℕ) :=
  let m := n-t-1
  (Regular.patterns (6-t)).all fun p =>
    if Active n (m+1) p ∧ p.SortedGE then
      p.dedup.all fun e => close (num x a m j p e) (den a m) (x (m+1) j p)
    else true

lemma assemble {n : ℕ} {x : Bank} {a : Model}
    (h : ∀ j, (List.range 6).all (slice n x a j) = true) : accepts n x a = true := by
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  apply List.all_eq_true.mpr
  intro p hp
  split
  · next he =>
    apply List.all_eq_true.mpr
    intro j _
    have hs := List.all_eq_true.mp (List.all_eq_true.mp (h j) _ ht) _ hp
    rw [ite_eq_left he] at hs
    exact hs
  · rfl

def positive (x : Bank) (n : ℕ) := [false,true].all fun j =>
  let D := (x n j []).lower
  decide ((D.err:ℤ) < D.mid)

lemma pos {x : Bank} {b : Table} {n : ℕ} (h : Fits x b) (hp : positive x n = true) (j : Bool) :
    0 < (b n j []).lower ((-1+1)/2) ((1- -1)/2) := by
  have hx := of_decide_eq_true (List.all_eq_true.mp hp j (by cases j <;> simp))
  have hh : 0 < (x n j []).lower.span.lo := div_pos (sub_pos.mpr (by exact_mod_cast hx)) JetBall.pos
  exact hh.trans_le (JetBall.has_iff.mp (h n j []).lower).1

end Compute
end SphericalCovering.ChartMiddle.Coupled

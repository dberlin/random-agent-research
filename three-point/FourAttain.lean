module
public import FourMetric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace ThreePoint.Four
open Finset
open scoped Classical
noncomputable section

private abbrev Blocks (h r : ℕ) := Fin h ⊕ Fin h ⊕ Fin h ⊕ Fin h ⊕ Fin r
variable {h r n : ℕ}

private def bundle (a b c d : Tag) : Blocks h r → Tag :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b)
    (Sum.elim (fun _ => c) (Sum.elim (fun _ => d) (fun _ => zero))))

private def rowsOf (e : Fin n ≃ Blocks h r) (a b c d : Tag) : Rows (Fin n) :=
  fun j i => bit (bundle a b c d (e i)) j

private theorem totals (e : Fin n ≃ Blocks h r) (a b c d : Tag) (g : Tag → ℕ) :
    (∑ i, g (bundle a b c d (e i))) =
      h * g a + (h * g b + (h * g c + (h * g d + r * g zero))) := by
  rw [Equiv.sum_comp e (fun i => g (bundle a b c d i))]
  simp [Blocks, bundle, Fintype.sum_sum_type]

private theorem counts (e : Fin n ≃ Blocks h r) (a b c d t : Tag) :
    cutCount (rowsOf e a b c d) t =
      h * (if a = t then 1 else 0) + (h * (if b = t then 1 else 0) +
        (h * (if c = t then 1 else 0) + (h * (if d = t then 1 else 0) +
          r * (if zero = t then 1 else 0)))) := by
  have back (v : Tag) : norm (bit v) = v := by simp [norm,bit]
  have col (i : Fin n) : tag (rowsOf e a b c d) (input i) = bundle a b c d (e i) := back _
  unfold cutCount
  rw [card_filter]
  simp only [col]
  exact totals e a b c d (fun u => if u = t then 1 else 0)

private def units (e : Fin n ≃ Blocks h r) := rowsOf e
  (true,true,true) (true,false,false) (false,true,false) (false,false,true)
private def pairs (e : Fin n ≃ Blocks h r) := rowsOf e
  (false,true,true) (true,false,true) (true,true,false) zero

private theorem lengths (e : Fin n ≃ Blocks h r) (j k : Row) :
    distance (units e) j k = (if j = k then 0 else 2*h) ∧
    distance (pairs e) j k = (if j = k then 0 else 2*h) := by
  have dist (a b c d : Tag) : distance (rowsOf e a b c d) j k =
      let g := fun t : Tag => if bit t j ≠ bit t k then 1 else 0
      h * g a + (h * g b + (h * g c + (h * g d + r * g zero))) := by
    unfold distance
    rw [card_filter]
    exact totals e a b c d (fun t => if bit t j ≠ bit t k then 1 else 0)
  unfold units pairs
  rw [dist,dist]
  fin_cases j <;> fin_cases k <;> simp +decide [two_mul]

private theorem distinct {X : Rows (Fin n)} (pos : 0 < h)
    (eq : ∀ j k, distance X j k = (if j = k then 0 else 2*h)) : Function.Injective X := by
  intro j k same
  by_contra ne
  have d := eq j k
  simp [distance,same,ne] at d
  omega

/-- Every ambient size at least four attains the metric bound on equidistant sets. -/
theorem distance_attained (n : ℕ) (hn : 4 ≤ n) :
    ∃ X Y : Rows (Fin n), Function.Injective X ∧ Function.Injective Y ∧
      (∀ j k, distance X j k = distance Y j k ∧
        distance X j k = if j = k then 0 else 2*(n/4)) ∧
      price X = price Y + n/4 + 3 := by
  let h := n/4
  have pos : 0 < h := by unfold h; omega
  let e : Fin n ≃ Blocks h (n%4) := Fintype.equivOfCardEq (by
    simp only [Blocks, Fintype.card_sum, Fintype.card_fin]; unfold h; omega)
  refine ⟨units e,pairs e,distinct pos (fun j k => (lengths e j k).1),
    distinct pos (fun j k => (lengths e j k).2),fun j k => ?_,?_⟩
  · obtain ⟨u,p⟩ := lengths e j k
    exact ⟨u.trans p.symm,u⟩
  rw [price_counts,price_counts]
  simp [units,pairs,counts,zero,pos]
  unfold h
  omega

#check distance_attained
#print axioms distance_attained
end
end ThreePoint.Four

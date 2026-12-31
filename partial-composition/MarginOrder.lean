module

public import LayerOrder
public import WeightedOptimum
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Ordering
open Finset
open scoped Classical InnerProductSpace
variable {n : ℕ} {f : Promise (Cube (Fin n))} (e : Equiv.Perm (Fin n))
variable {μ γ w : Fin n → ℝ} {B : ℝ} {P : (Fin n → ℝ) → ℝ}

lemma cost (h : Cost μ B P) :
    Cost (fun i => μ (e i)) B (fun t => P (fun j => t (e.symm j))) := by
  induction h with
  | const a => exact .const a
  | var i =>
    have t := Cost.var (μ:=fun j => μ (e j)) (e.symm i)
    rw [e.apply_symm_apply] at t
    exact t
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ le ih => exact ih.mono le

lemma known (layer : Layered f) (h : Known f γ P) :
    Known f (fun i => γ (e i)) (fun t => P (fun j => t (e.symm j))) := by
  refine ⟨fun t ht => h.1 _ (fun j => ht (e.symm j)),?_⟩
  intro t ht z b hz price
  refine h.2 _ (fun j => ht (e.symm j)) (move e.symm z) b
    ((invariant _ layer z).trans hz) ?_
  intro i
  simpa only [move,e.apply_symm_apply] using price (e.symm i)

/-- The reindexed disagreement vectors are on the original input cube,
    with exactly the same cost on each side, including all ties. -/
lemma witness (layer : Layered f) (h : HasWitness (fun i => w (e i))
    {x | f x = some false} {y | f y = some true} B) :
    HasWitness w {x | f x = some false} {y | f y = some true} B := by
  obtain ⟨H,U,V,hu,hv,cross⟩ := h
  refine ⟨H,fun x i => U (move e x) (e.symm i),fun y i => V (move e y) (e.symm i),?_,?_,?_⟩
  · intro x hx
    rw [← Equiv.sum_comp e]
    simp only [e.symm_apply_apply]
    exact hu _ ((invariant e layer x).trans hx)
  · intro y hy
    rw [← Equiv.sum_comp e]
    simp only [e.symm_apply_apply]
    exact hv _ ((invariant e layer y).trans hy)
  intro x hx y hy
  have a := cross _ ((invariant e layer x).trans hx) _ ((invariant e layer y).trans hy)
  rw [sum_filter,← Equiv.sum_comp e]
  rw [sum_filter] at a
  refine Eq.trans ?_ a
  refine sum_congr rfl ?_
  intro i _
  by_cases h : x (e i) = y (e i)
  · simp [move,h]
  · simp [move,h]

def ranked (w : Fin n → ℝ) (i : Fin n) := w (Tuple.sortDesc w i)

lemma ranked_witness (layer : Layered f) (pos : ∀ i, 0 < w i) :
    HasWitness w {x | f x = some false} {y | f y = some true}
      (307200 * realFormula f (ranked w)) :=
  witness (Tuple.sortDesc w) layer (real_witness (u:=ranked w) layer
    (fun i => pos (Tuple.sortDesc w i)) (Tuple.antitone_sortDesc w))

lemma ranked_lower (layer : Layered f) (hμ : ∀ i, 0 < μ i)
    (hg : ∀ i, 0 < γ i) (one : ∀ i, γ i ≤ 1) (hp : Cost μ B P) (h : Known f γ P) :
    realFormula f (ranked (fun i => μ i / γ i)) ≤ 8 * lowerPrice^2 * B := by
  let e := Tuple.sortDesc (fun i => μ i / γ i)
  exact (known e layer h).lower (cost e hp) (fun i => hμ (e i))
    (fun i => hg (e i)) (fun i => one (e i)) (Tuple.antitone_sortDesc (fun i => μ i / γ i))

end PartialComposition.Weighted.Ordering

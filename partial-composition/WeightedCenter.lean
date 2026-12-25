module
public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
open scoped Classical

private theorem unit_budget {n d : ℕ} {q : Cube (Fin n) → ℝ} (h : Deg bit d q) :
    Budget (fun _ => 1) bit d q := by
  induction h with
  | const a => exact Budget.const a
  | var i => exact Budget.var i
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ e a => exact a.mono e

private theorem unit_degree {n : ℕ} (f : Promise (Cube (Fin n)))
    {F : Fintype (Blocks (fun _ : Fin n => Fin 1))} {d : ℕ}
    (h : d ≤ @degree _ _ _ F (blocks (fun _ => Fin 1))
      (composition f (fun _ => parity 1))) : d ≤ bdeg f := by
  rw [Subsingleton.elim F (inferInstance : Fintype (Blocks (fun _ : Fin n => Fin 1)))] at h
  apply h.trans
  apply (parity_degree_iff (fun _ => 1) (fun _ => by decide) f _).mpr
  obtain ⟨q,deg,bound,margin⟩ := optimal (ordinary _) f
  exact ⟨q,unit_budget deg,bound,margin⟩

theorem center_price (p : ℕ) (hp : 0 < p) :
    (p : ℝ) ≤ lowerPrice * bdeg (twoLayers (2*p-1) (p-1) p false) := by
  let f := twoLayers (2*p-1) (p-1) p false
  let g := fun _ : Fin (2*p-1) => parity 1
  have lo := formula_le_pair f g (fun _ => by simp [g, bdeg_parity]) (fun _ _ _ => le_rfl)
  refine le_trans ?_ (lo.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (unit_degree f (pairDegree_le f g)))
    (by unfold lowerPrice incidencePrice; positivity)))
  have lt : p-1 < p := by omega
  have pair : (p-1,p,false) ∈ layerPairs f := by
    refine mem_pairs.mpr ⟨lt,by omega,fun s e => ?_,fun s e => ?_⟩
    · simp [f,twoLayers,e]
    · simp [f,twoLayers,e,lt.ne']
  refine le_trans (b := layerCost (fun i => bdeg (g i)) (p-1) p) ?_ ?_
  swap
  ·
    unfold formula
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨_,pair,rfl⟩)
  rw [layerCost, dite_eq_left lt]
  apply le_inf'
  intro h hh
  have small := mem_range.mp hh
  have zero : h = 0 := by omega
  subst h
  rw [deletionCost, show min p (2*p-1-(p-1)) - 0 = p by omega,
    show p-(p-1)-0 = 1 by omega, Nat.cast_one, div_one, gauge]
  apply le_add_of_le_of_nonneg _ (Real.sqrt_nonneg _)
  simp [suffix,g,bdeg_parity,Fin.card_filter_val_lt,min_eq_right (show p ≤ 2*p-1 by omega)]

#check center_price
#print axioms center_price
end PartialComposition.Weighted

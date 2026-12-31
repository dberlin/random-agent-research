module

public import PlaneDeletions
import all PachClusterExact

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open Finset Matrix
variable {n : ℕ} {κ : Type} [Fintype κ]
local notation "ι" => Fin n

/-- Proposition 15, coplanar upper envelope. At most two deletions
    contribute an increase; the sum of those two probabilities is at most
    one half plus the original volume. -/
theorem Planar.product {u : ι → κ → ℝ} (hu : Planar u) (hn : 3 ≤ n) (hp : 0 < chance univ u) :
    (∏ i, deletion u i) ≤ chance univ u^(n-2) * (1/4 + chance univ u/2)^2 := by
  obtain ⟨i,j,hij,pair⟩ := hu.extremes (by omega) hp
  let S := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hc : S.card = n-2 := by
    unfold S
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  have hS : S.Nonempty := card_pos.mp (by omega)
  have ne (k) (hk : k ∈ S) : k ≠ i ∧ k ≠ j :=
    ⟨(mem_erase.mp (mem_erase.mp hk).2).1,(mem_erase.mp hk).1⟩
  have hprod : ∏ k ∈ S, deletion u k = chance univ u^(n-2) := by
    rw [← hc,← prod_const]
    exact prod_congr rfl fun k hk => other_deletion u pair (ne k hk).1 (ne k hk).2
  obtain ⟨k,hk⟩ := hS
  have hsum := deletion_pair u hij (ne k hk).1 (ne k hk).2
  have h₀ := chance_nonneg (univ.erase i) u
  have h₁ := chance_nonneg (univ.erase j) u
  have hnn : 0 ≤ deletion u i + deletion u j := add_nonneg h₀ h₁
  have hsq := pow_le_pow_left₀ hnn hsum 2
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase _ _ hj,hprod,
    ← mul_assoc,mul_comm _ (chance univ u^(n-2))]
  exact mul_le_mul_of_nonneg_left (by linarith only [hsq,sq_nonneg (deletion u i-deletion u j)])
    (by positivity)

namespace Cluster

lemma planar_rows (m : ℕ) (t : ℝ) : Planar (rows m 0 t) := by
  let a : Fin (m+2) → ℝ := Fin.cons 1 0
  let b : Fin (m+2) → ℝ := Fin.cons 0 (Fin.cons 1 0)
  refine ⟨a,b,fun i => ⟨rows m 0 t i 0,rows m 0 t i (Fin.succ 0),?_⟩⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [a,b]
  | succ j =>
    cases j using Fin.cases with
    | zero => simp [a,b]
    | succ j =>
      cases i using Fin.cases with
      | zero => simp [a,b,rows]
      | succ i => cases i using Fin.cases <;> simp [a,b,rows]

/-- At each prescribed positive volume below 1/2 the unperturbed cluster
    is a maximizer, with product exactly equal to the envelope. -/
theorem planar_maximum (hn : 3 ≤ n) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ u : ι → ι → ℝ, Planar u ∧ (∀ i, u i ≠ 0) ∧ chance univ u = p ∧
      (∏ i, deletion u i) = p^(n-2)*(1/4+p/2)^2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  have hc : Continuous (fun t => chance univ (rows m 0 t)) := (sections (continuous_volume m) 0).2
  have hlo : p < chance univ (rows m 0 0) := hp'.trans_eq (initial m).symm
  obtain ⟨t,_,lt,he⟩ := interior_value hc hp hlo (opposed m 0)
  have hi := (planar_rows m t).product hn (hp.trans_eq he.symm)
  have lo := product_bound m 0 lt
  rw [he] at hi lo
  rw [initial,show ((1:ℝ)/2+p)/2 = 1/4+p/2 by ring] at lo
  exact ⟨_,planar_rows m t,nonzero m 0 t,he,le_antisymm hi lo⟩

end Cluster
end PachSelection.Spherical

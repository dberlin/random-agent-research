module
public import WeightedCompress
public import WeightedCompact
public import WeightedSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Certificate
open Finset

variable {I : Type} {w : I → ℕ} {D : ℕ} {c : (I → ℝ) → ℝ}

/-- One family of squares sharing a multiplier. Only interior evaluations are
bounded, so even a multiplier vanishing on a face causes no singularity. -/
def packet (w : I → ℕ) (D : ℕ) (c : (I → ℝ) → ℝ) : Set ((I → ℝ) → ℝ) :=
  let J := Fin (Module.finrank ℝ (budgetSpace w D))
  let K := {p : (I → ℝ) → ℝ | p ∈ budgetSpace w D ∧
    ∀ z, (∀ i, |z i| < 1) → |p z| ≤ Real.sqrt (1 / c z)}
  (fun (a : J → (I → ℝ) → ℝ) z => c z * ∑ j, a j z ^ 2) '' (Set.univ.pi fun _ => K)

theorem packet_compact [Fintype I] (pos : ∀ i, 0 < w i) (D : ℕ) (c : (I → ℝ) → ℝ) :
    IsCompact (packet w D c) := by
  apply IsCompact.image (isCompact_univ_pi fun _ => root_compact w pos D (fun z => Real.sqrt (1 / c z)))
  apply continuous_pi
  intro z
  fun_prop

theorem packet_mem [Fintype I] (pos : ∀ i, 0 < w i)
    (hc : ∀ z, (∀ i, |z i| < 1) → 0 < c z)
    {J : Type} [Fintype J] (p : J → (I → ℝ) → ℝ)
    (hp : ∀ j, Budget w (fun i z => z i) D (p j))
    (bound : ∀ z, (∀ i, |z i| < 1) → c z * ∑ j, p j z ^ 2 ≤ 1) :
    (fun z => c z * ∑ j, p j z ^ 2) ∈ packet w D c := by
  let := budget_finite w pos D
  obtain ⟨q,hq,he⟩ := compress_squares (budgetSpace w D) p hp
  refine ⟨q,fun j _ => ⟨hq j,?_⟩,funext fun z => congrArg (c z * ·) (he z)⟩
  intro z hz
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (single_le_sum (f:=fun k => q k z ^ 2) (fun k _ => sq_nonneg _) (mem_univ j)).trans ?_
  rw [he z, le_div_iff₀ (hc z hz), mul_comm]
  exact bound z hz

theorem packet_cone {p : (I → ℝ) → ℝ} (hp : p ∈ packet w D c) {d : ℕ}
    (make : ∀ q, Budget w (fun i z => z i) D q →
      Cone w (fun i z => z i) d (fun z => c z * q z ^ 2)) :
    Cone w (fun i z => z i) d p := by
  obtain ⟨q,hq,rfl⟩ := hp
  simp only [mul_sum]
  exact Cone.sum univ (fun j z => c z * q j z ^ 2) fun j _ => make _ (hq j (Set.mem_univ j)).1

#check packet_compact
#print axioms packet_compact
#check packet_mem
#print axioms packet_mem
#check packet_cone
#print axioms packet_cone
end PartialComposition.Weighted.Certificate

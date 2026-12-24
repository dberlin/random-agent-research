module

public import SubfieldDirection

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F D J : Type} [Field F] [Fintype D] [Fintype J]

private def row (a : D → F) : (D → F) →ₗ[F] F :=
  ∑ i, a i • LinearMap.proj i

private theorem row_apply (a v : D → F) : row a v = ∑ i, a i * v i :=
  LinearMap.sum_apply _ _ _

/-- A single row over `B` cuts down every nonzero member of the family. -/
private theorem cutting_row (B : Subfield F) [Infinite B] (W : J → Submodule F (D → F)) :
    ∃ a : D → F, (∀ i, a i ∈ B) ∧ ∀ j, W j ≠ ⊥ → W j ⊓ LinearMap.ker (row a) < W j := by
  cases isEmpty_or_nonempty D with
  | inl h =>
    refine ⟨0, fun _ => B.zero_mem, fun j hj => ?_⟩
    obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    exact (hv (Subsingleton.elim v 0)).elim
  | inr h =>
    obtain ⟨u⟩ := h
    let K := {j : J // W j ≠ ⊥}
    choose v mem nz using fun j : K => Submodule.exists_mem_ne_zero_of_ne_bot j.property
    have small (j : K) : finrank F (LinearMap.ker (row (v j))) < (Finset.univ : Finset D).card := by
      have proper : LinearMap.ker (row (v j)) < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro ht
        apply nz j
        funext i
        have hi : Pi.single i 1 ∈ LinearMap.ker (row (v j)) := ht.symm ▸ Submodule.mem_top
        simpa [LinearMap.mem_ker, row_apply, Pi.single_apply] using hi
      simpa [finrank_pi] using Submodule.finrank_lt_finrank_of_lt proper
    obtain ⟨a, ha, _, _, escapes⟩ := escape_columns B Finset.univ u (Finset.mem_univ _)
      (fun j : K => LinearMap.ker (row (v j))) small
    refine ⟨a, ha, fun j hj => lt_of_le_not_ge inf_le_left ?_⟩
    let k : K := ⟨j, hj⟩
    intro le
    have hz : row a (v k) = 0 := (le (mem k)).2
    apply escapes k
    rw [LinearMap.mem_ker, row_apply]
    simpa only [row_apply, mul_comm] using hz

/-- Simultaneously inject a finite family of subspaces into `n` coordinates
using a linear map preserving vectors over the infinite subfield. -/
theorem band_map (B : Subfield F) [Infinite B] (W : J → Submodule F (D → F))
    (n : ℕ) (small : ∀ j, finrank F (W j) ≤ n) :
    ∃ P : (D → F) →ₗ[F] (Fin n → F), (∀ j v, v ∈ W j → P v = 0 → v = 0) ∧
      (∀ v : D → F, (∀ i, v i ∈ B) → ∀ i, P v i ∈ B) := by
  induction n generalizing W with
  | zero =>
    refine ⟨0, fun j v hv _ => ?_, fun _ _ _ => B.zero_mem⟩
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (small j)), Submodule.mem_bot] at hv
  | succ n ih =>
    obtain ⟨a, ha, cuts⟩ := cutting_row B W
    have smaller (j : J) : finrank F (W j ⊓ LinearMap.ker (row a) : Submodule F (D → F)) ≤ n := by
      by_cases hj : W j = ⊥
      · exact (Submodule.finrank_mono inf_le_left).trans
          ((Submodule.finrank_eq_zero.mpr hj).le.trans (Nat.zero_le n))
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt (cuts j hj)).trans_le (small j))
    obtain ⟨P, detect, over⟩ := ih (fun j => W j ⊓ LinearMap.ker (row a)) smaller
    let rows : Fin (n + 1) → (D → F) →ₗ[F] F :=
      Fin.cons (row a) (fun i => (LinearMap.proj i).comp P)
    refine ⟨LinearMap.pi rows, fun j v hv hz => ?_, fun v hv i => ?_⟩
    · exact detect j v ⟨hv, congrFun hz 0⟩ (funext fun i => congrFun hz i.succ)
    · cases i using Fin.cases with
      | zero =>
        change row a v ∈ B
        rw [row_apply]
        exact B.sum_mem fun i _ => B.mul_mem (ha i) (hv i)
      | succ i => exact over v hv i

#check band_map
#print axioms band_map
end SliceCore.Block

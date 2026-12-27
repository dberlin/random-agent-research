module

public import AffineMem.Grouping

/-! # Separating copies: equation (5)

For `U ≤ C^N` let `V_n ≤ C` be the set of `n`th copies of words of `U` whose earlier copies
vanish.  Successive kernels of the coordinate maps give
`dim U = ∑ d(V_n)` and `r_B(U) ≥ ∑ r_B(V_n)`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {N : ℕ}

/-- `V_n`: the `n`-th copies of words of `U` whose earlier copies (`c < n`) vanish. -/
def sepV (U : Submodule (ZMod 2) (Blocks (κN N κ))) (n : Fin N) :
    Submodule (ZMod 2) (Blocks κ) :=
  (U ⊓ ⨅ c : Fin N, ⨅ (_ : c < n), LinearMap.ker (copyMap N κ c)).map (copyMap N κ n)

omit [∀ i, DecidableEq (κ i)] in
/-- First half of (5): `dim U = ∑ₙ d(Vₙ)`. -/
theorem finrank_sepV (U : Submodule (ZMod 2) (Blocks (κN N κ))) :
    finrank (ZMod 2) U = ∑ n, finrank (ZMod 2) (sepV U n) :=
  grp_finrank_filtration (copyMap N κ) (copyMap_bijective N κ).injective U

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The filtration of `π_B U` requires only earlier projections to vanish, so its `n`th
graded piece contains `π_B V_n`. -/
theorem map_projB_sepV_le (U : Submodule (ZMod 2) (Blocks (κN N κ))) (B : Finset (Fin s))
    (n : Fin N) :
    (sepV U n).map (projB κ B) ≤
      ((U.map (projB (κN N κ) B)) ⊓
        ⨅ c : Fin N, ⨅ (_ : c < n), LinearMap.ker (copyB N κ B c)).map (copyB N κ B n) := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have hu' := hu
  simp only [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at hu'
  refine ⟨projB (κN N κ) B u, ?_, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨⟨u, hu'.1, rfl⟩, fun c hc => ?_⟩
  rw [copyB_projB, hu'.2 c hc, map_zero]

omit [∀ i, DecidableEq (κ i)] in
/-- Second half of (5): `r_B(U) ≥ ∑ₙ r_B(Vₙ)`. -/
theorem rankB_sepV_le (U : Submodule (ZMod 2) (Blocks (κN N κ))) (B : Finset (Fin s)) :
    ∑ n, rankB B (sepV U n) ≤ rankB B U := by
  unfold rankB
  rw [grp_finrank_filtration (copyB N κ B) (copyB_bijective N κ B).injective
    (U.map (projB (κN N κ) B))]
  exact Finset.sum_le_sum fun n _ => Submodule.finrank_mono (map_projB_sepV_le U B n)

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem sepV_le {C : Submodule (ZMod 2) (Blocks κ)} {U : Submodule (ZMod 2) (Blocks (κN N κ))}
    (h : U ≤ powN N C) (n : Fin N) : sepV U n ≤ C := by
  rintro _ ⟨u, hu, rfl⟩
  have := h hu.1
  rw [powN, Submodule.mem_iInf] at this
  exact this n

omit [∀ i, DecidableEq (κ i)] in
/-- Consequence of (5): the gaps of the separated copies sum to at most the gap of `U`. -/
theorem gapJ_sepV_le (U : Submodule (ZMod 2) (Blocks (κN N κ))) (J : Finset ℕ) :
    ∑ n, gapJ J (sepV U n) ≤ gapJ J U := by
  unfold gapJ
  rw [Finset.sum_sub_distrib, Finset.sum_comm, finrank_sepV U]
  push_cast
  refine sub_le_sub_right (Finset.sum_le_sum fun B _ => ?_) _
  exact_mod_cast rankB_sepV_le U B

end AffineMemory

end

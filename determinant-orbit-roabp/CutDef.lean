module

public import Mathlib
public import Basic

@[expose] public section

/-!
# The cut rank `R_f(U, V) ≤ w` on a coordinate space

The ambient space is `ι → K` for a finite type `ι` of coordinates (cells `Fin d × Fin d` for the
determinant, edges for the Pfaffian), and `f` is a polynomial in the coordinates.

* `restr f Z A B` is `f (Z + Σ_i a_i A_i + Σ_j b_j B_j)` as a polynomial in the independent
  variables `a = (Sum.inl i)_i`, `b = (Sum.inr j)_j`.
* `CutLE f U V w` says that for every translation `Z` and all finite families `A_i ∈ U`,
  `B_j ∈ V`, `restr f Z A B` is a sum of at most `w` products of a polynomial in the `a`
  variables and one in the `b` variables.  By Lemma `le:rank`(a),(b) of the paper this is
  `R_f(U, V) ≤ w` (testing on all families is the same as testing on bases).
* `coordSpace D` is the coordinate subspace spanned by the unit vectors of `D`.
-/

namespace DetOrbit

open MvPolynomial

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- `f (Z + Σ_i a_i A_i + Σ_j b_j B_j)` in the variables `Fin m ⊕ Fin m'`. -/
noncomputable def restr (f : MvPolynomial ι K) (Z : ι → K) {m m' : ℕ} (A : Fin m → ι → K)
    (B : Fin m' → ι → K) : MvPolynomial (Fin m ⊕ Fin m') K :=
  aeval (fun x => C (Z x) + ∑ i, C (A i x) * X (Sum.inl i) + ∑ j, C (B j x) * X (Sum.inr j)) f

/-- `R_f(U, V) ≤ w`: for every translation and all finite families in `U` and in `V`, the
restricted polynomial is a sum of at most `w` separated products. -/
def CutLE (f : MvPolynomial ι K) (U V : Submodule K (ι → K)) (w : ℕ) : Prop :=
  ∀ (Z : ι → K) (m m' : ℕ) (A : Fin m → ι → K) (B : Fin m' → ι → K),
    (∀ i, A i ∈ U) → (∀ j, B j ∈ V) → Sep (Set.range Sum.inl) (restr f Z A B) w

/-- The coordinate subspace of the coordinates in `D`. -/
noncomputable def coordSpace [DecidableEq ι] (D : Finset ι) : Submodule K (ι → K) :=
  Submodule.span K ((fun x => (Pi.single x (1 : K) : ι → K)) '' (D : Set ι))

end DetOrbit

module

public import GuardSparse2Mask
public import GuardSparse2Rows

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

structure SparseCache (ι D : Type) where
  coeff : ι → ℚ
  residual : D → ℚ
  scope : Finset D

variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι] [DecidableEq D]

/-- Share one Gram solution between both differences. Only the scope of the
    offset difference is retained; the offset rows themselves may be dense. -/
def sparseCache (L E : ι → D → ℚ) (R : Finset ι) (st : State ι D) (pin : Finset D)
    (j : ι) : Counted (SparseCache ι D) := do
  let a ← sparseCoeff L R st j
  let r ← sparseDiff L R j a
  let e ← sparseDiff E R j a
  let S ← sparseScope pin r e
  pure ⟨a, r, S⟩

variable {L E : ι → D → ℚ} {R : Finset ι} {st : State ι D} {pin : Finset D}

theorem sparseCache_coeff_val (I : IndependentSet (realRows L)) (j : ι) (i : ↥I.val) :
    (sparseCache L E I.val (gsolve L I.val.toList).val pin j).val.coeff i.val =
      solve L I.val (crossQ I j) i :=
  sparseCoeff_val I j i

theorem sparseCache_residual_val (I : IndependentSet (realRows L)) (j : ι) :
    (sparseCache L E I.val (gsolve L I.val.toList).val pin j).val.residual = residualQ I j :=
  sparseResidual_val I j

theorem sparseCache_scope_val {d : ℕ} (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (j : ι) (hp : pin = H.pin I) :
    (sparseCache L E I.val (gsolve L I.val.toList).val pin j).val.scope = scopeQ H I j :=
  sparseScope_eq H I j hp (sparseResidual_val I j) (sparseDiff_val E I j)

variable {b s : ℕ}

theorem sparseCache_coeff_fits (hL : ∀ p k, Fits (L p k) b) (hst : ∀ p i, Fits (st.2 p i) s)
    (j i : ι) : Fits ((sparseCache L E R st pin j).val.coeff i)
      (sparseCoeffBits b s (Fintype.card ι) (Fintype.card D)) :=
  sparseCoeff_fits (R := R) hL hst j i

theorem sparseCache_residual_fits (hL : ∀ p k, Fits (L p k) b) (hst : ∀ p i, Fits (st.2 p i) s)
    (j : ι) (k : D) : Fits ((sparseCache L E R st pin j).val.residual k)
      (sparseDiffBits b (sparseCoeffBits b s (Fintype.card ι) (Fintype.card D)) (Fintype.card ι)) :=
  sparseDiff_fits (R := R) hL (sparseCoeff_fits (R := R) hL hst j) j k

def sparseCacheCost (m n G W : ℕ) :=
  sparseCoeffCost m n G W + (sparseDiffCost m n G W +
    (sparseDiffCost m n G W + sparseScopeCost n G W))

def sparseCacheBits (b s m n : ℕ) :=
  let a := sparseCoeffBits b s m n
  max (max (2*b) (crossBits b n + s)) (max (a+b) (sparseDiffBits b a m))

theorem sparseCache_cost {G W : ℕ} (hL : ∀ p k, Fits (L p k) b) (hE : ∀ p k, Fits (E p k) b)
    (hst : ∀ p i, Fits (st.2 p i) s)
    (hg : sparseCacheBits b s (Fintype.card ι) (Fintype.card D) ≤ G)
    (hm : Fintype.card ι ≤ W) (hn : Fintype.card D ≤ W) (j : ι) :
    (sparseCache L E R st pin j).cost ≤ sparseCacheCost (Fintype.card ι) (Fintype.card D) G W := by
  simp only [sparseCacheBits, max_le_iff] at hg
  obtain ⟨⟨hb, hc⟩, ha, hd⟩ := hg
  have hf := sparseCoeff_fits (R := R) hL hst j
  have hs : (sparseCoeffBits b s (Fintype.card ι) (Fintype.card D) + b + 1) * Fintype.card ι ≤ G := by
    unfold sparseDiffBits at hd
    omega
  unfold sparseCache sparseCacheCost
  refine bind_add_le _ _ (sparseCoeff_cost hL hst hb hc hm hn j) ?_
  refine bind_add_le _ _ (sparseDiff_cost hL hf ha hs hm j) ?_
  refine bind_add_le _ _ (sparseDiff_cost hE hf ha hs hm j) ?_
  rw [bind_cost, pure_cost, Nat.add_zero]
  exact sparseScope_cost (fun k => (sparseDiff_fits (R := R) hL hf j k).mono hd)
    (fun k => (sparseDiff_fits (R := R) hE hf j k).mono hd)

#print axioms sparseCache_coeff_val
#print axioms sparseCache_residual_val
#print axioms sparseCache_scope_val
#print axioms sparseCache_coeff_fits
#print axioms sparseCache_residual_fits
#print axioms sparseCache_cost

end
end ThresholdCounting.Gcost

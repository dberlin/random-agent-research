module

public import GuardSparse2Scan

@[expose] public section

/-! The stored inverse Gram matrix gives one coefficient vector per row.
The same coefficients are used for the normal and the offset differences.
Neither the original offset rows nor the intermediate vectors are sparse. -/
namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section
variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι]

def sparseCoeff (L : ι → D → ℚ) (R : Finset ι) (st : State ι D) (j : ι) : Counted (ι → ℚ) := do
  -- Each of at most m² products reads γ and both levels of the stored dual.
  tick (Fintype.card ι ^ 2 * (3 * Fintype.card ι + 1))
  let γ ← cgam L j
  ctotal 0 fun i => csumFin (fun p => cmul (γ p) (st.2 p i)) R

variable {L : ι → D → ℚ}

theorem sparseCoeff_val [DecidableEq D] (I : IndependentSet (realRows L)) (j : ι) (i : ↥I.val) :
    (sparseCoeff L I.val (gsolve L I.val.toList).val j).val i.val = solve L I.val (crossQ I j) i := by
  have hi : LinearIndependent ℚ (fun a : I.val => L a) := indep_rat I.property
  simp only [sparseCoeff,bind_val,cgam_val,ctotal_val,csumFin_val]
  rw [gsolve_val I.val hi]
  rw [← Finset.sum_coe_sort I.val (fun p => (cmul (L p ⬝ᵥ L j)
    ((gsolve L I.val.toList).val.2 p i.val)).val)]
  exact sum_congr rfl fun p _ => by simp [crossQ,dotProduct_comm (L p.val) (L j)]

def crossBits (b n : ℕ) := (2*b+1)*n
def sparseCoeffBits (b s m n : ℕ) := (crossBits b n+s+1)*m

theorem sparseCoeff_fits {R : Finset ι} {st : State ι D} {b s : ℕ}
    (hL : ∀ p k, Fits (L p k) b) (hst : ∀ p i, Fits (st.2 p i) s) (j i : ι) :
    Fits ((sparseCoeff L R st j).val i) (sparseCoeffBits b s (Fintype.card ι) (Fintype.card D)) := by
  rw [sparseCoeff,bind_val,bind_val,ctotal_val]
  refine (csumFin_fits _ _ (g := crossBits b (Fintype.card D) + s) ?_).mono
    (Nat.mul_le_mul_left _ (card_le_univ R))
  intro p _
  have hp := cdot_fits (hL p) (hL j)
  rw [cdot_val] at hp
  rw [cgam_val]
  simpa only [crossBits,cmul] using hp.mul (hst p i)

def sparseCoeffCost (m n G W : ℕ) :=
  m^2 * (3*m+1) + (m * (n * (chg G W + chg G W) + 1) + m * (m * (chg G W + chg G W) + 1))

theorem sparseCoeff_cost {R : Finset ι} {st : State ι D} {b s G W : ℕ}
    (hL : ∀ p k, Fits (L p k) b) (hst : ∀ p i, Fits (st.2 p i) s)
    (hb : 2*b ≤ G) (hg : crossBits b (Fintype.card D) + s ≤ G)
    (hm : Fintype.card ι ≤ W) (hn : Fintype.card D ≤ W) (j : ι) :
    (sparseCoeff L R st j).cost ≤ sparseCoeffCost (Fintype.card ι) (Fintype.card D) G W := by
  unfold sparseCoeff sparseCoeffCost
  refine bind_add_le _ _ le_rfl ?_
  refine bind_add_le _ _ (cgam_cost hL hb hn) ?_
  refine ctotal_cost _ _ fun i => ?_
  have hf (p : ι) : Fits ((cgam L j).val p) (crossBits b (Fintype.card D)) := by
    rw [cgam_val]
    simpa only [crossBits,cdot_val] using cdot_fits (hL p) (hL j)
  exact (csumFin_cost _ _ (fun p _ => op_le_chg ((hf p).mono (by omega))
    ((hst p i).mono (by omega))) (fun p _ => (hf p).mul (hst p i)) (card_le_univ R)).trans
    (sumB_le_chg hg hm)

variable [DecidableEq D]

def sparseDiff (F : ι → D → ℚ) (R : Finset ι) (j : ι) (a : ι → ℚ) : Counted (D → ℚ) :=
  do
    tick (Fintype.card D * Fintype.card ι * (Fintype.card ι + 1))
    cu F R (F,0) j a

theorem sparseDiff_val (F : ι → D → ℚ) (I : IndependentSet (realRows L)) (j : ι) :
    (sparseDiff F I.val j (sparseCoeff L I.val (gsolve L I.val.toList).val j).val).val =
      rowDiffQ I j F := by
  rw [sparseDiff,bind_val,cu_val]
  funext k
  rw [rowDiffQ, ← Finset.sum_coe_sort I.val (fun p =>
    (sparseCoeff L I.val (gsolve L I.val.toList).val j).val p * F p k)]
  exact congrArg (F j k - ·) (sum_congr rfl fun p _ => by rw [sparseCoeff_val I j p])

theorem sparseResidual_val (I : IndependentSet (realRows L)) (j : ι) :
    (sparseDiff L I.val j (sparseCoeff L I.val (gsolve L I.val.toList).val j).val).val =
      residualQ I j := (sparseDiff_val L I j).trans (rowDiffQ_self I j)

def sparseDiffCost (m n G W : ℕ) := n * m * (m+1) + n * (m * (chg G W + chg G W) + chg G W + 1)

omit [DecidableEq ι] in
theorem sparseDiff_cost {F : ι → D → ℚ} {R : Finset ι} {a : ι → ℚ} {b s G W : ℕ}
    (hF : ∀ p k, Fits (F p k) b) (ha : ∀ i, Fits (a i) s)
    (hg : s+b ≤ G) (hs : (s+b+1)*Fintype.card ι ≤ G) (hm : Fintype.card ι ≤ W) (j : ι) :
    (sparseDiff F R j a).cost ≤ sparseDiffCost (Fintype.card ι) (Fintype.card D) G W := by
  unfold sparseDiff sparseDiffCost
  refine bind_add_le _ _ le_rfl ?_
  exact cu_cost (st := (F,0)) ha hF (fun p k => (hF p k).mono (by omega)) hg hs (card_le_univ R) hm

end
end ThresholdCounting.Gcost

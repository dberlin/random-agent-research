module

public import GuardSparse2Prepare
public import GuardSparse2Words

@[expose] public section

/-! A row table stores its computed scope together with every key and answer.
No function on a Boolean cube is enumerated implicitly. -/
namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι] [DecidableEq D]
variable {L E : ι → D → ℚ} {d b : ℕ} {θ : ι → ℚ}

structure LocalBits (D : Type) where
  scope : Finset D
  entries : List ((scope → Bool) × Bool)

def LocalBits.read (t : LocalBits D) (x : D → Bool) : Counted (Option Bool) := do
  tick (t.scope.card * (Fintype.card D + 1))
  cwordLookup t.scope (restrictBits t.scope x) t.entries

def sparseLocal (E : ι → D → ℚ) (θ : ι → ℚ) (R : Finset ι) (j : ι)
    (pin : Finset D) (a : pin → Bool) (r : SparseCache ι D) : Counted (LocalBits D) := do
  let t ← cwordTable r.scope (sparseEntry E θ R j r.coeff r.residual pin r.scope a)
  pure ⟨r.scope,t⟩

def sparseSheet (E : ι → D → ℚ) (θ : ι → ℚ) (R : Finset ι) (p : SparsePrep ι D)
    (pin : Finset D) (a : pin → Bool) : Counted (ι → LocalBits D) :=
  ctotal ⟨∅,[]⟩ fun j => sparseLocal E θ R j pin a (p.rows j)

def sparseSheets (E : ι → D → ℚ) (θ : ι → ℚ) (R : Finset ι) (p : SparsePrep ι D)
    (pin : Finset D) := cwordTable pin (sparseSheet E θ R p pin)

def sparseLocalCost (b m n d : ℕ) :=
  2^d * (3*(n+1)*(n+3) + sparseEntryCost m n (sparseWidth b m n) (m+n) + 1)

def sparseSheetsCost (b m n d r : ℕ) :=
  2^(d*r) * (3*(n+1)*(n+3) + m*(sparseLocalCost b m n d+1) + 1)

variable {H : SparseDiff (realRows L) (realRows E) d} {I : IndependentSet (realRows L)}
    {p : SparsePrep ι D}

theorem sparseLocal_read (θ : ι → ℚ) (hp : Prepared H I b p) (a : H.pin I → Bool)
    (j : ι) (x : D → Bool) :
    ((sparseLocal E θ I.val j (H.pin I) a (p.rows j)).val.read x).val =
      some (tableQ θ H I a j (restrictBits (scopeQ H I j) x)) := by
  have he (s : Finset D) (hs : s = scopeQ H I j) :
      (sparseEntry E θ I.val j (p.rows j).coeff (p.rows j).residual (H.pin I) s a
        (restrictBits s x)).val = tableQ θ H I a j (restrictBits (scopeQ H I j) x) := by
    subst s
    exact sparseEntry_val θ H I a j _ (hp.coeff j) (hp.residual j)
  simp only [sparseLocal,bind_val,pure_val,LocalBits.read,cwordLookup_table,he _ (hp.scope j)]

theorem sparseLocal_cost (hp : Prepared H I b p) (hE : ∀ i k, Fits (E i k) b)
    (hθ : ∀ i, Fits (θ i) b) (a : H.pin I → Bool) (j : ι) :
    (sparseLocal E θ I.val j (H.pin I) a (p.rows j)).cost ≤
      sparseLocalCost b (Fintype.card ι) (Fintype.card D) d := by
  let m := Fintype.card ι
  let n := Fintype.card D
  have hs : (p.rows j).scope.card ≤ d := by rw [hp.scope]; exact scopeQ_card I j H
  have hb : 2*b ≤ sparseWidth b m n := by
    simp only [sparseWidth,sparseCacheBits]
    exact le_trans (le_trans (le_max_left ..) (le_max_left ..))
      (le_trans (le_max_left ..) (le_max_right ..))
  have hg : sparseOffsetBits b (sparseCoeffBits b (solveBits b m n) m n) m n ≤
      sparseWidth b m n := le_trans (le_max_right ..) (le_max_right ..)
  unfold sparseLocal sparseLocalCost
  rw [bind_cost,pure_cost,Nat.add_zero]
  refine (cwordTable_cost _ _ (sparseEntry_cost hE hθ (hp.bits j) (hp.residualBits j) hb hg
    (Nat.le_add_right m n) (Nat.le_add_left n m) I.val j _ _ a)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)

theorem sparseSheets_cost (hp : Prepared H I b p) (hE : ∀ i k, Fits (E i k) b)
    (hθ : ∀ i, Fits (θ i) b) :
    (sparseSheets E θ I.val p (H.pin I)).cost ≤
      sparseSheetsCost b (Fintype.card ι) (Fintype.card D) d I.val.card := by
  refine (cwordTable_cost _ _ (fun a => ctotal_cost _ _ (sparseLocal_cost hp hE hθ a))).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.pin_card I))

theorem sparseSheets_read (θ : ι → ℚ) (hp : Prepared H I b p) (a : H.pin I → Bool) :
    ∃ t, (a,t) ∈ (sparseSheets E θ I.val p (H.pin I)).val ∧
      ∀ j, (t j).scope = scopeQ H I j ∧ ∀ x : D → Bool,
        ((t j).read x).val = some (tableQ θ H I a j (restrictBits (scopeQ H I j) x)) := by
  refine ⟨(sparseSheet E θ I.val p (H.pin I) a).val,(cwordTable_mem ..).mpr rfl,?_⟩
  intro j
  rw [sparseSheet,ctotal_val]
  exact ⟨hp.scope j,sparseLocal_read θ hp a j⟩

#print axioms sparseLocal_read
#print axioms sparseLocal_cost
#print axioms sparseSheets_cost
#print axioms sparseSheets_read
end
end ThresholdCounting.Gcost

module

public import AngularRootIntegerMatrix
public import AngularRootIntegerBatch
public import AngularMiddleProof.Powers

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
open IntegerMatrix

def weight (b : Box) : List ℤ := if b = .positive then wPos else wNeg

noncomputable def tables : Tables 88 124 :=
  ⟨coeff₂ den d,coeff₂ den e,coeff₁ den n,fun b => coeff₁ den (weight b)⟩

/-- Each pair of matrices is used for both signed fields and both scalar
rows; the check runs entirely on integers with a common denominator. -/
def check (b : Box) (T X : Basis) : Bool :=
  IntegerScan.scan 88 124 (IntegerMatrix.scale T X den) (apply₂ T X d) (apply₂ T X e)
    (apply₁ T X (weight b)) (apply₁ T X n)

theorem checked {b : Box} {T X : Basis} (ht : T.Valid 88 0 b.top)
    (hx : X.Valid 124 b.lo b.hi) (h : check b T X = true) : tables.Checked b :=
  IntegerScan.checked (scale_pos ht hx (by decide : 0 < den)) h
    (apply₂_eq ht hx den d) (apply₂_eq ht hx den e)
    (apply₁_eq ht hx den (weight b)) (apply₁_eq ht hx den n)

def timeBasis : Box → Basis
  | .far => Basis.matrix 88 0 4 5
  | _ => Basis.matrix 88 0 1 1

def exitBasis : Box → Basis
  | .far => Basis.matrix 124 (-2) (-1) 2
  | .near => Basis.matrix 124 (-1) 0 2
  | .positive => Basis.matrix 124 0 1 1

def tested (b : Box) (start count : ℕ) : Prop :=
  let T := timeBasis b
  let X := exitBasis b
  IntegerScan.batch start count 124 (IntegerMatrix.scale T X den) (apply₂ T X d) (apply₂ T X e)
    (apply₁ T X (weight b)) (apply₁ T X n) = true

theorem join {b : Box} {s k m : ℕ} (h : tested b s k) (h' : tested b (s+k) m) :
    tested b s (k+m) :=
  IntegerScan.batch_join h h'

theorem checked_box (b : Box) (hc : check b (timeBasis b) (exitBasis b) = true) :
    tables.Checked b := by
  refine checked ?_ ?_ hc
  · suffices h : ∀ (k : ℤ) (q : ℕ), 0 < q → (b.top:ℝ) = k/(q:ℝ) →
        (Basis.matrix 88 0 k q).Valid 88 0 b.top by
      cases b
      · exact h 4 5 (by decide) (by norm_num [Box.top])
      · exact h 1 1 (by decide) (by norm_num [Box.top])
      · exact h 1 1 (by decide) (by norm_num [Box.top])
    intro k q hq he
    rw [he,show (0:ℝ) = ((0:ℤ):ℝ)/q by simp]
    exact Basis.matrix_valid 88 0 k hq
  suffices h : ∀ (l k : ℤ) (q : ℕ), 0 < q → (b.lo:ℝ) = l/(q:ℝ) → (b.hi:ℝ) = k/(q:ℝ) →
      (Basis.matrix 124 l k q).Valid 124 b.lo b.hi by
    cases b
    · exact h (-2) (-1) 2 (by decide) (by norm_num [Box.lo]) (by norm_num [Box.hi])
    · exact h (-1) 0 2 (by decide) (by norm_num [Box.lo]) (by norm_num [Box.hi])
    · exact h 0 1 1 (by decide) (by norm_num [Box.lo]) (by norm_num [Box.hi])
  intro l k q hq hl hu
  rw [hl,hu]
  exact Basis.matrix_valid 124 l k hq

theorem of_batches {b : Box} (h : tested b 0 89) : tables.Checked b :=
  checked_box b (IntegerScan.scan_of_batch (dt := 88) h)

end SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks

module

public import GcostMainPatch
public import GcostExecGuard

@[expose] public section

/-! Auxiliary inputs to the sign scan: rational offsets and the original comparison widths.
The widths are computed before substituting the residual tables. -/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

section Rows
variable {I J : Type} [Fintype J] [DecidableEq J]

/-- Instrument the original linear rows as unary local fractions. -/
def linearFrac [Fintype I] (W : I → J → ℚ) (θ : I → ℚ) (V : ℕ)
    (h : ∀ i, scalarBits (θ i) + ∑ j, scalarBits (W i j) ≤ V) :
    CFrac (fun _ : J => Bool) 1 (fun _ : I => J) θ (V + 1) (Fintype.card I + 2 * Fintype.card J + 1) where
  frac := literal W
  cscope _ j := ⟨{j},1⟩
  scope_val _ _ := rfl
  scope_cost _ _ := Nat.le_add_left 1 _
  cden i j := ⟨(W i j).den, Fintype.card I + Fintype.card J + 1⟩
  ccap i j := ⟨(W i j).num.natAbs, Fintype.card I + Fintype.card J + 1⟩
  cnum i j x := ⟨if x j then (W i j).num else 0, Fintype.card I + 2 * Fintype.card J + 1⟩
  den_val _ _ := rfl
  cap_val _ _ := rfl
  num_val _ _ _ := rfl
  den_cost _ _ := by
    change Fintype.card I + Fintype.card J + 1 ≤ Fintype.card I + 2 * Fintype.card J + 1
    omega
  cap_cost _ _ := by
    change Fintype.card I + Fintype.card J + 1 ≤ Fintype.card I + 2 * Fintype.card J + 1
    omega
  num_cost _ _ _ := le_rfl
  thrBits i := ((Nat.le_add_right _ _).trans (h i)).trans (Nat.le_succ _)
  cd_le i := (row_bounds W θ i (h i)).2.2.2.2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ V))
  sb_le i := scoreBound_le W θ i (h i)

variable [Fintype I] [DecidableEq I] (W : I → J → ℚ) (θ : I → ℚ) {V : ℕ}
    (h : ∀ i, scalarBits (θ i) + ∑ j, scalarBits (W i j) ≤ V)

def cwidths := ctotal (0,0) fun i => (linearFrac W θ V h).ccompSetup (fun _ => panelOrder J) i

omit [DecidableEq J] in
lemma cwidths_val (i : I) : ((cwidths W θ h).val i).2 = bits W θ i := by
  simp only [cwidths, ctotal_val, CFrac.ccompSetup_val]; rfl

abbrev widthsB (m v g : ℕ) := m * (CFrac.mcompB (g+1) (m+2*v+1) v + 1)

lemma cwidths_cost : (cwidths W θ h).cost ≤ widthsB (Fintype.card I) (Fintype.card J) V :=
  ctotal_cost _ _ fun i => CFrac.ccompSetup_cost _ _ i (panelOrder J).length.le
end Rows

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D]
    {L E : ι → D → ℚ} {θ : ι → ℚ}

/-- Charge the subtraction and all coordinates, including those equal to zero. -/
def coffset (E : ι → D → ℚ) (θ : ι → ℚ) (x : D → Bool) (i : ι) : Counted ℚ := do
  tick (2 * (Fintype.card D + Fintype.card ι + 1)^2)
  let r ← cdot (E i) (bitQ x)
  csub (θ i) r

omit [DecidableEq ι] in
lemma coffset_val (x : D → Bool) (i : ι) : (coffset E θ x i).val = offQ E θ x i := by
  rw [coffset]; simp only [bind_val, cdot_val, csub_val, offQ]

abbrev offsetB (m v g : ℕ) := 2 * (v+m+1)^2 + (sumB v (opB g) (2*g) + opB (g+(2*g+1)*v))

omit [DecidableEq ι] in
lemma coffset_cost {g : ℕ} (he : ∀ i j, Fits (E i j) g) (ht : ∀ i, Fits (θ i) g)
    (x : D → Bool) (i : ι) : (coffset E θ x i).cost ≤ offsetB (Fintype.card ι) (Fintype.card D) g := by
  have hx (j : D) : Fits (bitQ x j) g := by
    unfold bitQ; split; exact Fits.one.mono (Nat.zero_le _); exact Fits.zero
  refine bind_add_le _ _ le_rfl (bind_add_le _ _ (cdot_cost (he i) hx) ?_)
  exact opCost_le' (ht i) (cdot_fits (he i) hx) (Nat.le_add_right _ _) (Nat.le_add_left _ _)

variable [DecidableEq D]

/-- The row masks are measured once; the pin union is formed once per roster entry. -/
structure RowPlan (E : ι → D → ℚ) (I : Finset ι) where
  masks : ι → Finset D
  pin : Finset D
  rows_eq : masks = rowSupport (realRows E)
  pin_eq : pin = keySupport (realRows E) I

def RowPlan.spec (E : ι → D → ℚ) (I : Finset ι) : RowPlan E I :=
  ⟨rowSupport (realRows E), keySupport (realRows E) I, rfl, rfl⟩

def RowPlan.build (I : Finset ι) (rows : ι → Finset D) (eq : rows = rowSupport (realRows E)) :
    RowPlan E I := ⟨rows, I.biUnion rows, eq, by rw [eq]; rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma RowPlan.eq_spec {I : Finset ι} (r : RowPlan E I) : r = RowPlan.spec E I := by
  obtain ⟨rows, pin, hr, hp⟩ := r
  subst rows pin
  rfl

omit [Fintype ι] [DecidableEq ι] in
lemma RowPlan.build_spec (E : ι → D → ℚ) (I : Finset ι) :
    RowPlan.build I (rowSupport (realRows E)) (E := E) rfl = RowPlan.spec E I := rfl

def RowPlan.read {I : Finset ι} (r : RowPlan E I) (a : SparseKey (realRows E) I) : ↥r.pin → Bool :=
  fun j => a ⟨j.val, by rw [← r.pin_eq]; exact j.property⟩

def cselected (L E : ι → D → ℚ) (θ : ι → ℚ) (I : IndependentSet (realRows L))
    (a : SparseKey (realRows E) I.val) (r : RowPlan E I.val) :=
  ctotal 0 (fun i : ↥I.val => coffset E θ (extendBits r.pin (r.read a)) i.val)

lemma cselected_val (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) :
    (cselected L E θ I a (RowPlan.spec E I.val)).val = keyOff L E θ I a := by
  funext i; simp only [cselected, ctotal_val, coffset_val]; rfl

lemma cselected_cost {g : ℕ} (he : ∀ i j, Fits (E i j) g) (ht : ∀ i, Fits (θ i) g)
    (I : IndependentSet (realRows L)) (a : SparseKey (realRows E) I.val) :
    (cselected L E θ I a (RowPlan.spec E I.val)).cost ≤ Fintype.card ι * (offsetB (Fintype.card ι) (Fintype.card D) g + 1) :=
  (ctotal_cost _ _ fun _ => coffset_cost he ht _ _).trans (Nat.mul_le_mul_right _ (card_coe_le I.val))

end
end ThresholdCounting.Gcost

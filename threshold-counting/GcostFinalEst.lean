module

public import GcostFinalGuard
public import GcostMainEst
public import GcostEntries
public import FamiliesClock

@[expose] public section

/-!
# The clocked guard estimator of Theorem 7

The estimator `Guard7.gestimate` is a repaired signed mixture: one signed term for each
independent row set with a Boolean pattern on it, one conditioning assignment for each key, and
for each of those a guarded histogram of the words the panel returns.  This file instruments the
whole of it over the explicit data, with a value proof at every stage:

* `coriA` — the guard orientations of one term, by clocked sign scans;
* `cgvec` — one clocked panel call followed by the guarded histogram of its output;
* `cwtA`, `cnegA` — the assignment probability and the alternating sign;
* `cestA` — the ordered signed mixture, clipped and normalized.

Every charge is an operation the program performs on its actual operands.
-/

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel
open ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Gcost
open scoped Classical

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

noncomputable section

/-! ### Counted products and equality tests -/

section Products
variable {P : Type}

/-- Multiply the counted factors, charging every multiplication. -/
def cprodList (f : P → Counted ℚ) : List P → Counted ℚ
  | [] => pure 1
  | p :: ps => do
      let a ← f p
      let r ← cprodList f ps
      cmul a r

theorem cprodList_val (f : P → Counted ℚ) (l : List P) :
    (cprodList f l).val = (l.map fun p => (f p).val).prod := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [cprodList, ih]

theorem cprodList_fits (f : P → Counted ℚ) (l : List P) {g : ℕ}
    (hs : ∀ p ∈ l, Fits (f p).val g) : Fits (cprodList f l).val (g * l.length) := by
  induction l with
  | nil => exact Fits.one.mono (Nat.zero_le _)
  | cons p ps ih =>
    have h := (hs p (by simp)).mul (ih fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [cprodList, bind_val, cmul_val, List.length_cons]
    exact h.mono (by rw [Nat.mul_succ]; omega)

theorem cprodList_cost (f : P → Counted ℚ) (l : List P) {c g G : ℕ}
    (hc : ∀ p ∈ l, (f p).cost ≤ c) (hs : ∀ p ∈ l, Fits (f p).val g) (hgG : g ≤ G)
    (hG : g * l.length ≤ G) : (cprodList f l).cost ≤ l.length * (c + opB G) := by
  induction l with
  | nil => simp [cprodList]
  | cons p ps ih =>
    rw [List.length_cons, Nat.mul_succ] at hG
    have htail : g * ps.length ≤ G := le_trans (Nat.le_add_right _ _) hG
    have h1 := hc p (by simp)
    have h2 := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      (fun q hq => hs q (List.mem_cons_of_mem _ hq)) htail
    have h3 : opCost (f p).val (cprodList f ps).val ≤ opB G :=
      Families.opCost_fit (hs p (by simp)) (cprodList_fits f ps
        (fun q hq => hs q (List.mem_cons_of_mem _ hq))) hgG htail
    simp only [cprodList, bind_cost, cmul_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

variable [Fintype P] [DecidableEq P]

/-- A counted product over a finite set. -/
def cprodFin (f : P → Counted ℚ) (s : Finset P) : Counted ℚ := cprodList f s.toList

omit [Fintype P] [DecidableEq P] in
theorem cprodFin_val (f : P → Counted ℚ) (s : Finset P) :
    (cprodFin f s).val = ∏ p ∈ s, (f p).val := by
  rw [cprodFin, cprodList_val]
  exact Finset.prod_map_toList s _

omit [Fintype P] [DecidableEq P] in
theorem cprodFin_fits (f : P → Counted ℚ) (s : Finset P) {g len : ℕ}
    (hs : ∀ p ∈ s, Fits (f p).val g) (hl : s.card ≤ len) :
    Fits (cprodFin f s).val (g * len) := by
  rw [cprodFin]
  refine (cprodList_fits f s.toList fun p hp => hs p (Finset.mem_toList.mp hp)).mono ?_
  rw [Finset.length_toList]
  exact Nat.mul_le_mul_left _ hl

omit [Fintype P] [DecidableEq P] in
theorem cprodFin_cost (f : P → Counted ℚ) (s : Finset P) {c g G len : ℕ}
    (hc : ∀ p ∈ s, (f p).cost ≤ c) (hs : ∀ p ∈ s, Fits (f p).val g) (hgG : g ≤ G)
    (hG : g * len ≤ G) (hl : s.card ≤ len) :
    (cprodFin f s).cost ≤ len * (c + opB G) := by
  rw [cprodFin]
  refine (cprodList_cost f s.toList (fun p hp => hc p (Finset.mem_toList.mp hp))
    (fun p hp => hs p (Finset.mem_toList.mp hp)) hgG ?_).trans ?_
  · rw [Finset.length_toList]
    exact le_trans (Nat.mul_le_mul_left _ hl) hG
  · rw [Finset.length_toList]
    exact Nat.mul_le_mul_right _ hl

end Products

/-- A rational equality test, by two comparisons. -/
def ceqQ (x y : ℚ) : Counted Bool := do
  let b1 ← cle x y
  let b2 ← cle y x
  pure (b1 && b2)

@[simp] theorem ceqQ_val (x y : ℚ) : (ceqQ x y).val = decide (x = y) := by
  simp only [ceqQ, bind_val, cle_val, pure_val]
  rw [← Bool.decide_and]
  exact Bool.decide_congr ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem ceqQ_cost {x y : ℚ} {G : ℕ} (hx : Fits x G) (hy : Fits y G) :
    (ceqQ x y).cost ≤ 2 * opB G := by
  simp only [ceqQ, bind_cost, cle_cost, pure_cost]
  have h1 := opCost_fits hx hy
  have h2 := opCost_fits hy hx
  omega

/-! ### The clocked guarded histogram -/

section Hist
variable {K Ω' : Type} [Fintype K] [DecidableEq K] [Fintype Ω'] [DecidableEq Ω']

/-- The clocked guarded histogram: one division, and for each drawn outcome the clocked guard
test, one pass over the `K` answer bits to compare the pattern, and one addition. -/
def cgHist {n : ℕ} (o : Fin n → Ω') (cok : Ω' → Counted Bool) (out : Ω' → K → Bool)
    (y : K → Bool) : Counted ℚ := do
  let r ← cdiv 1 (n : ℚ)
  csumFin (fun j : Fin n => do
    let row := o j
    let b ← cok row
    tick (n + 1 + Fintype.card K * (Fintype.card K + 3))
    if b ∧ out row = y then pure r else pure 0) univ

omit [DecidableEq K] [Fintype Ω'] [DecidableEq Ω'] in
theorem cgHist_val {n : ℕ} (o : Fin n → Ω') {ok : Ω' → Bool} (cok : Ω' → Counted Bool)
    (hok : ∀ w, (cok w).val = ok w) (out : Ω' → K → Bool) (y : K → Bool) :
    (cgHist o cok out y).val = ∑ j, if ok (o j) ∧ out (o j) = y then (n : ℚ)⁻¹ else 0 := by
  simp only [cgHist, bind_val, cdiv_val, csumFin_val, one_div, hok]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ok (o j) ∧ out (o j) = y <;> simp [h]

omit [DecidableEq K] [Fintype Ω'] [DecidableEq Ω'] in
theorem cgHist_fits {n : ℕ} (o : Fin n → Ω') (cok : Ω' → Counted Bool) (out : Ω' → K → Bool)
    (y : K → Bool) {g : ℕ} (hn : n ≤ 2 ^ g) : Fits (cgHist o cok out y).val ((g + 2) * n) := by
  have hr : Fits ((1 : ℚ) / (n : ℚ)) (g + 1) :=
    (Fits.one.div (Fits.nat (k := n) (n := g) (by exact_mod_cast hn))).mono (by omega)
  rw [cgHist]
  simp only [bind_val, cdiv_val]
  refine (csumFin_fits _ _ (g := g + 1) fun j _ => ?_).mono ?_
  · simp only [bind_val]
    split
    · simpa using hr
    · simpa using (Fits.zero : Fits (0 : ℚ) (g + 1))
  · rw [Finset.card_univ, Fintype.card_fin]

omit [DecidableEq K] [Fintype Ω'] [DecidableEq Ω'] in
theorem cgHist_cost {n : ℕ} (o : Fin n → Ω') (cok : Ω' → Counted Bool) (out : Ω' → K → Bool)
    (y : K → Bool) {g c : ℕ} (hn : n ≤ 2 ^ g) (hc : ∀ w, (cok w).cost ≤ c) :
    (cgHist o cok out y).cost ≤ (4 * (g + 1) + 5) ^ 2 + sumB n (c + (n + 1 + Fintype.card K * (Fintype.card K + 3))) (g + 1)
    := by
  have hr : Fits ((1 : ℚ) / (n : ℚ)) (g + 1) :=
    (Fits.one.div (Fits.nat (k := n) (n := g) (by exact_mod_cast hn))).mono (by omega)
  have hcard : (univ : Finset (Fin n)).card ≤ n := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [cgHist]
  refine bind_add_le _ _ ?_ ?_
  · exact opCost_le' (Fits.one : Fits (1 : ℚ) 0)
      (Fits.nat (k := n) (n := g) (by exact_mod_cast hn)) (by omega) (by omega)
  · simp only [cdiv_val]
    refine csumFin_cost _ _ (c := c + (n + 1 + Fintype.card K * (Fintype.card K + 3))) (g := g + 1) (fun j _ => ?_)
      (fun j _ => ?_) hcard
    · simp only [bind_cost, tick_cost]
      have := hc (o j)
      split <;> simp only [pure_cost] <;> omega
    · simp only [bind_val]
      split
      · simpa using hr
      · simpa using (Fits.zero : Fits (0 : ℚ) (g + 1))

end Hist

/-! ### The clocked estimator -/

variable {ι D K : Type} {d : ℕ} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    [Fintype K] [DecidableEq K]
variable (L E : ι → D → ℚ) (θ : ι → ℚ) (β : K → ι → ℚ) (τ : K → ℚ)
    (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)

/-- The guard orientations of one term, read from first nonzero coefficients. -/
def coriA (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) (r : RowPlan E z.1.val) :
    Counted (↥z.1.val → Bool) :=
  do
    let st ← gsolve L z.1.val.toList
    let offsets ← cselected L E θ z.1 a r
    ctotal false (fun i : ↥z.1.val => corient L z.1 offsets st i)

theorem coriA_val (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
    (coriA L E θ z a (RowPlan.spec E z.1.val)).val = orientX L E θ z.1 a := by
  simp only [coriA, bind_val, ctotal_val, cselected_val]
  funext i
  exact corient_val z.1 a i

variable {L}

/-- Read both projections of the same answer row, then the orientation for
    each selected row. A sparse orientation table contains all `ι` entries. -/
def cokA (z : Term (realRows L)) (ori : ↥z.1.val → Bool)
    (v : (↥z.1.val → Bool) × (K → Bool)) : Counted Bool := do
  tick ((Fintype.card ι + Fintype.card K)^2 + Fintype.card ι * (Fintype.card ι + 3))
  pure (decide (∀ i, v.1 i = ori i))

omit [DecidableEq K] in
theorem cokA_val (L : ι → D → ℚ) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (v : (↥z.1.val → Bool) × (K → Bool)) :
    (cokA (K := K) z (orientX L E θ z.1 a) v).val = gpatchOK (orientX L E θ) z a v := rfl

omit [DecidableEq D] [Fintype D] [DecidableEq K] in
@[simp] theorem cokA_cost (z : Term (realRows L)) (ori : ↥z.1.val → Bool)
    (v : (↥z.1.val → Bool) × (K → Bool)) :
    (cokA (K := K) z ori v).cost =
      (Fintype.card ι + Fintype.card K)^2 + Fintype.card ι * (Fintype.card ι + 3) := by
  simp [cokA]

variable (L) (μ : D → Bool → ℚ) {δ : ℚ}

/-- **One clocked conditional call**: the panel run on the explicit substituted scores, followed
by the guarded histogram of the words it returns. -/
def cgvec (hδ : 0 < δ) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val)
    (r : RowPlan E z.1.val) (inputs : PanelInput ι D K) :
    Counted ((K → Bool) → ℚ) := do
  let ori ← coriA L E θ z a r
  (cguardA L E θ β τ sparse (pinQ μ r.pin (r.read a)) hδ z a r inputs).readout fun _ r => do
    ctotal 0 (fun y : K → Bool => cgHist (fun j => decode (r.2 j)) (cokA z ori) Prod.snd y)

theorem cgvec_val (hδ : 0 < δ) (z : Term (realRows L))
    (a : SparseKey (realRows E) z.1.val) :
    (cgvec L E θ β τ sparse μ hδ z a (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).val =
      fun y => SignedLaw.guarded
        (gjointLaw (L + E) θ β τ sparse (ansX L E θ) μ hδ z a) id
        (gpatchOK (orientX L E θ) z a) Prod.snd y := by
  have hval := cguardA_val L E θ β τ sparse
    (pinQ μ (keySupport (realRows E) z.1.val) a) hδ z a
  set f := gtables (L + E) θ β τ sparse (ansX L E θ) z a with hf
  set r := (cguardA L E θ β τ sparse
    (pinQ μ (RowPlan.spec E z.1.val).pin ((RowPlan.spec E z.1.val).read a)) hδ z a
    (RowPlan.spec E z.1.val) (PanelInput.spec L E θ β τ)).val with hr
  have hdec : ∀ j, decode (r.2 j) =
      decode (answers (scores f ((run (pinQ μ (keySupport (realRows E) z.1.val) a)
        (panelBits (L + E) β τ θ z.1.val) hδ f).1 j))) := by
    intro j
    exact congrArg decode (funext (hval.2 j))
  funext y
  simp only [cgvec, SizedRun.readout_eq, bind_val, coriA_val, ctotal_val, ← hr]
  rw [cgHist_val _ _ (fun w => cokA_val E θ L z a w) _ y]
  simp only [hdec]
  exact (guarded_hist (fun j => decode (answers (scores f
    ((run (pinQ μ (keySupport (realRows E) z.1.val) a)
      (panelBits (L + E) β τ θ z.1.val) hδ f).1 j)))) (gpatchOK (orientX L E θ) z a) Prod.snd y).symm

variable {L E}

/-- The probability of one conditioning assignment. -/
def cwtA (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) (r : RowPlan E z.1.val) : Counted ℚ :=
  cprodFin (fun j : ↥r.pin => do tick (3 * Fintype.card D + 4); pure (μ j (r.read a j))) univ

omit [DecidableEq ι] [Fintype ι] in
theorem cwtA_val (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
    (cwtA μ z a (RowPlan.spec E z.1.val)).val = ∏ j : ↥(keySupport (realRows E) z.1.val), μ j (a j) := by
  rw [cwtA, cprodFin_val]
  rfl

variable (L E)

/-- The alternating sign of one term: the product of units, then one equality test. -/
def cnegA (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) (r : RowPlan E z.1.val) : Counted Bool := do
  let ori ← coriA L E θ z a r
  let w ← cprodFin (fun i : ↥z.1.val => do tick (2 * Fintype.card ι + 4); pure (if z.2 i = ori i then (1 : ℚ) else -1))
    univ
  ceqQ w (-1)

theorem cnegA_val (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :
    (cnegA L E θ z a (RowPlan.spec E z.1.val)).val = decide (gweight (orientX L E θ) z a = -1) := by
  simp only [cnegA, bind_val, coriA_val, ceqQ_val, cprodFin_val]
  rfl

/-! ### The signed mixture -/

variable (hδ : 0 < δ)

abbrev OrdinaryKeys (L E : ι → D → ℚ) :=
  Σ z : Term (realRows L), SparseKey (realRows E) z.1.val

variable (o : ProductPanel.Order (OrdinaryKeys L E))

/-- Form the union of the stored masks by scanning selected rows. Charge row
lookups and membership even for an empty union. -/
abbrev pinReads (m v : ℕ) := (m + v + 1)^4

/-- One entry per key of the supplied roster, in generation order. -/
def ordinaryEntry (rows : ι → Finset D) (eq : rows = rowSupport (realRows E))
    (inputs : PanelInput ι D K) (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) :=
  let r := RowPlan.build z.1.val rows eq
  makeEntry (pinReads (Fintype.card ι) (Fintype.card D)) (cwtA μ z a r)
    (cnegA L E θ z a r) (cgvec L E θ β τ sparse μ hδ z a r inputs)

def cestA (rows : ι → Finset D) (eq : rows = rowSupport (realRows E))
    (inputs : PanelInput ι D K) : Counted ((K → Bool) → ℚ) := do
  let m ← rosterMix o (ordinaryEntry L E θ β τ sparse μ hδ rows eq inputs)
  crepair m

theorem cestA_val :
    (cestA L E θ β τ sparse μ hδ o (rowSupport (realRows E)) rfl (PanelInput.spec L E θ β τ)).val =
      gestimate (L + E) θ β τ sparse (orientX L E θ) (ansX L E θ) μ hδ := by
  have hmix : (rosterMix o (ordinaryEntry L E θ β τ sparse μ hδ (rowSupport (realRows E)) rfl (PanelInput.spec L E θ β τ))).val =
      SignedLaw.mixture
        (fun (z : Term (realRows L)) (a : SparseKey (realRows E) z.1.val) =>
          ∏ j : ↥(keySupport (realRows E) z.1.val), μ j (a j))
        (fun z a => decide (gweight (orientX L E θ) z a = -1))
        (fun z a => SignedLaw.guarded
          (gjointLaw (L + E) θ β τ sparse (ansX L E θ) μ hδ z a) id
          (gpatchOK (orientX L E θ) z a) Prod.snd) := by
    rw [rosterMix_val]
    simp only [ordinaryEntry, makeEntry, bind_val, pure_val, RowPlan.build_spec, cwtA_val, cnegA_val, cgvec_val]
  rw [cestA]
  simp only [bind_val]
  rw [crepair_val, hmix]
  rfl

end

end ThresholdCounting.Gcost

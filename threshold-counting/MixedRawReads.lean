module
public import MixedFamilies

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted MixedInput ProductPanel ParityScope

/-- Per comparison retain its denominator for the whole cconstFrom scan,
    then read it once for each ccoefFrom. For cwidthFrom read the table
    pair list, denominator and constant, plus both levels of cf at every
    mask. For cexemptFrom read the width and both levels of cf. Allow
    two additional width projections for the roster and precision, and
    the two length scans. The mask keys themselves are charged by
    ccoefFrom. The raw bound needs no table, width or coefficient advice. -/
def bankVisits (k m : ℕ) := k + m + k*((6+m)*k + m*((k+m)+(2*k+m)))

lemma bank_bound {k m X : ℕ} (big : 2 ≤ X) (rows : k ≤ X) (keys : m ≤ X) :
    bankVisits k m ≤ X^8 := by
  have step : bankVisits k m ≤ bankVisits X X := by unfold bankVisits; gcongr
  refine step.trans ?_
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le big
  unfold bankVisits
  ring_nf
  omega

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d R : ℕ} (P : MixedInput I K J d)
  (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (q : ℕ)

/-- This is an accounting function, not another deduplication pass.
    `prepare` obtains the length from the order actually returned. -/
def visits := bankVisits ko.items.length (P.maskList ko).length

private lemma by_parts {A : Type} {x y : Counted A} (v : x.val = y.val) (c : x.cost = y.cost) :
    x = y := by cases x; cases y; simp_all

omit [DecidableEq K] in
lemma visits_le {L : ℕ} (h : P.normSize q ≤ L) : visits P ko ≤ L^8 :=
  bank_bound (P.nL_two h) (ko.unique.length_le_card.trans (P.nL_card_K h)) (P.nL_masks ko h)

def prepare : Counted (Prepared I K (P.Mk ko)) := do
  let z ← P.cprep io ko js q
  tick (bankVisits ko.items.length z.order.items.length)
  pure z

omit [Fintype I] in
lemma prepare_eq : prepare P io ko js q =
    ⟨P.reference ko q,(P.cprep io ko js q).cost + visits P ko⟩ := by
  apply by_parts
  · simp only [prepare,bind_val,pure_val,cprep_val]
  · simp only [prepare,bind_cost,cprep_val,tick_cost,pure_cost,Nat.add_zero,visits,reference,
      Order.length,Mk,Fintype.card_fin]

/-- Return an actual list, indexed by the computed length, with a full
    scan of the length-m source and the n-bit word at each output step. -/
def emit {n : ℕ} (a : Fin n → Bits I) (v : ℕ) : Counted (List (Bits I)) :=
  ⟨List.ofFn a,n*(n+(v+1)^2+1)⟩

variable (O : MeanOracle R) {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
  {ε : ℚ} (he : 0 < ε)

def run : Counted (List (Bits I)) := do
  let z ← prepare P io ko js q
  let ys ← P.runWords ko O io js hp q he z
  emit ys.2 io.items.length

theorem run_eq : run P io ko js q O hp he =
    let n := P.len io ko he
    ⟨List.ofFn (P.mixedList O io ko hp q he),
      (P.cmixed ko O io js hp q he).cost + visits P ko + n*(n+(io.items.length+1)^2+1)⟩ := by
  apply by_parts
  · simp only [run,bind_val,prepare_eq,emit]
    have hv := P.runWords_val ko O io js hp q he
    rw [cmixed_val] at hv
    exact congrArg (fun ys : Σ n : ℕ, Fin n → Bits I => List.ofFn ys.2) hv
  · simp only [run,bind_cost,prepare_eq,runWords_val,emit]
    rw [← P.runWords_cost ko O io js hp q he]
    omega

end ThresholdCounting.Mixed.Raw

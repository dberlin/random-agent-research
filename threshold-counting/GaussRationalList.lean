module

public import GaussClockGrow

@[expose] public section

namespace ThresholdCounting.Normal.RationalRun
open Counted ProductPanel Finset

variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}

/-- Keep the computed grid, indices, and answer bits together. No event has been read yet. -/
structure Sample (I K : Type) where
  cells : ℕ
  grid : Grid cells
  length : ℕ
  words : Fin length → I → Fin cells
  answers : Fin length → K → Bool

def evaluate (D : Counted (Sample I K)) (event : (K → Bool) → Bool) [Fintype K] : Counted ℚ := do
  let t ← D
  cfrequency (Fintype.card K) t.answers event

variable [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
  [∀ k, DecidableEq (J k)]
variable (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
  (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)

def collect : Counted (Sample I K) := do
  let g ← cgrid (Fintype.card I) (Fintype.card K) d he
  let T := ctabs g io ko js f hd
  gridReadout T.cost (opCost ε 2)
    (ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js
      (ε := ε/2) (by positivity) T.val a) fun _ D => do
    pure ⟨_, g, _, D.1, D.2⟩

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
  [∀ k, DecidableEq (J k)] in
private lemma countedExt {α : Type} {x y : Counted α} (v : x.val = y.val)
    (c : x.cost = y.cost) : x = y := by
  cases x; cases y
  exact congrArg₂ Counted.mk v c

lemma collect_eq (event : (K → Bool) → Bool) :
    evaluate (collect io ko js he f hd a) event = cestimate io ko js he f hd a event := by
  apply countedExt
  · rfl
  · simp only [evaluate, collect, cestimate, gridReadout_cost, bind_cost, bind_val, pure_cost,
      Nat.add_zero, Nat.add_assoc]
    rw [gridReadout_val, pure_val]

/-- Feed both projections of the stored pair to the next stage. Only the degree proof
uses the specification; in particular the automatic multiplier need not be passed as data. -/
def afterClear (next : (g : ∀ k, J k → Monomial I) → (∀ k j, (g k j).degree ≤ d) →
    (K → ℚ) → Counted (Sample I K))
    (out : Counted ((∀ k, J k → Monomial I) × (K → ℚ)))
    (bound : ∀ k j, (out.val.1 k j).degree ≤ d) : Counted (Sample I K) := do
  tick out.cost
  next out.val.1 bound out.val.2

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]
  [∀ k, DecidableEq (J k)] in
lemma afterClear_eq (next : (g : ∀ k, J k → Monomial I) → (∀ k j, (g k j).degree ≤ d) →
    (K → ℚ) → Counted (Sample I K))
    (out : Counted ((∀ k, J k → Monomial I) × (K → ℚ)))
    (bound : ∀ k j, (out.val.1 k j).degree ≤ d) (eq : out.val = (f,a)) :
    afterClear next out bound = (do tick out.cost; next f hd a) := by
  rcases out with ⟨v,c⟩
  change v = (f,a) at eq
  subst v
  rfl

def integer : Counted (Sample I K) := do
  let σ ← cgrowScale (Fintype.card I) (Fintype.card K) d ε
  afterClear (d := d) (collect io ko js he) (Clear.supplied ko js f a (fun _ => σ))
    (by rw [Clear.supplied_val]; exact hd)

def supplied (m : K → ℚ) : Counted (Sample I K) :=
  afterClear (d := d) (integer io ko js he) (Clear.supplied ko js f a m)
    (by rw [Clear.supplied_val]; exact hd)

def automatic : Counted (Sample I K) :=
  afterClear (d := d) (integer io ko js he) (Clear.automatic ko js f a)
    (by rw [Clear.automatic_val]; exact hd)

abbrev factor (I K : Type) [Fintype I] [Fintype K] (d : ℕ) (ε : ℚ) : ℚ :=
  growScale (Fintype.card I) (Fintype.card K) d ε

lemma integer_eq :
    integer io ko js he f hd a = (do
      tick (cgrowScale (Fintype.card I) (Fintype.card K) d ε).cost
      tick (Clear.supplied ko js f a (fun _ => factor I K d ε)).cost
      collect io ko js he (scaledF (factor I K d ε) f) (scaledF_degree _ hd)
        (scaledA (factor I K d ε) a)) := by
  let s := cgrowScale (Fintype.card I) (Fintype.card K) d ε
  have e : s.val = factor I K d ε := cgrowScale_val _ _ _ _
  have h := afterClear_eq (scaledF s.val f) (scaledF_degree _ hd) (scaledA s.val a)
    (collect io ko js he) (Clear.supplied ko js f a (fun _ => s.val))
    (by rw [Clear.supplied_val]; exact hd) (Clear.supplied_val ko js f a (fun _ => s.val))
  change (do
    tick s.cost
    afterClear (d := d) (collect io ko js he)
      (Clear.supplied ko js f a (fun _ => s.val)) (by rw [Clear.supplied_val]; exact hd)) = _
  rw [h, e]

lemma supplied_eq (m : K → ℚ) :
    supplied io ko js he f hd a m = (do
      tick (Clear.supplied ko js f a m).cost
      integer io ko js he (Clear.terms m f) (Clear.degree m hd) (Clear.thresholds m a)) :=
  afterClear_eq _ _ _ _ _ _ (Clear.supplied_val ko js f a m)

lemma automatic_eq :
    automatic io ko js he f hd a = (do
      tick (Clear.automatic ko js f a).cost
      integer io ko js he (Clear.terms (Clear.product js f a) f)
        (Clear.degree _ hd) (Clear.thresholds (Clear.product js f a) a)) :=
  afterClear_eq _ _ _ _ _ _ (Clear.automatic_val ko js f a)

omit [DecidableEq I] [DecidableEq K] [∀ k, DecidableEq (J k)] in
/-- The stored words are supported; the bits are correct even at ties. Every event
is answered by a rational frequency on this one nonempty list. -/
def Correct (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ) (D : Counted (Sample I K)) : Prop :=
  0 < D.val.length ∧
  (∀ j, 0 < wordMass D.val.grid.weights (D.val.words j)) ∧
  (∀ event j, Independent.query f a event (D.val.grid.lift (D.val.words j)) =
    if event (D.val.answers j) then 1 else 0) ∧
  ∀ event, (evaluate D event).val ∈ Set.Icc (0 : ℚ) 1 ∧
    |(∫ x : I → ℝ, Independent.query f a event x ∂MeasureTheory.Measure.pi (fun _ => standard)) -
      ((evaluate D event).val : ℝ)| ≤ 13 * (ε : ℝ) / 32

omit [∀ k, DecidableEq (J k)] in
private lemma samples {n : ℕ} (g : Grid n) (hp : 0 < ε/2) (hr : ε ≤ 1) :
    let T := g.localTables f hd
    let D := ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js hp T a
    0 < outCount io ko hp T a ∧ (∀ j, 0 < wordMass g.weights (D.val.1 j)) ∧
    ∀ event j, Independent.query f a event (g.lift (D.val.1 j)) =
      if event (D.val.2 j) then 1 else 0 := by
  intro T D
  have s := tables_spec g.weights (fun _ => Roster.indices g.size_pos) io ko js hp
    (by linarith) T a (fun _ => g.nonneg) (fun _ => g.mass)
  have t := ctables_val g.weights (fun _ => Roster.indices g.size_pos) io ko js hp T a
  unfold D
  rw [t.1]
  refine ⟨count_pos (roster_pos (panelRoster ko (widths T a) hp)) (precision_pos _ hp),
    s.2.1,fun event j => ?_⟩
  rw [show (ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js hp T a).val.2 j = _
    from funext (t.2 j)]
  exact g.query_value f hd a event _

lemma collect_correct (hr : ε ≤ 1) : Correct f a ε (collect io ko js he f hd a) := by
  let g := theGrid (Fintype.card I) (Fintype.card K) d he
  let T := g.localTables f hd
  have hp : 0 < ε / 2 := by positivity
  let D := ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js hp T a
  have eq : (collect io ko js he f hd a).val = ⟨_, g, _, D.val.1, D.val.2⟩ := by
    simp only [collect, gridReadout_val, bind_val, pure_val]
    rw [cgrid_val, ctabs_val]
  obtain ⟨len,pos,correct⟩ := samples io ko js f hd a g hp hr
  refine ⟨?_, ?_, ?_, fun event => ?_⟩
  · rw [eq]; exact len
  · rw [eq]; exact pos
  · rw [eq]; exact correct
  · have s := tables_spec g.weights (fun _ => Roster.indices g.size_pos) io ko js hp
      (by linarith) T a (fun _ => g.nonneg) (fun _ => g.mass)
    rw [collect_eq, cestimate_val]
    exact ⟨(s.2.2.1 event).1, estimate_spec io ko js he hr f hd a event⟩

omit [DecidableEq I] [DecidableEq K] [∀ k, DecidableEq (J k)] in
lemma transfer {D : Counted (Sample I K)} {g : ∀ k, J k → Monomial I} {b : K → ℚ}
    (cost : ℕ) (h : Correct g b ε D)
    (eq : ∀ event x, Independent.query g b event x = Independent.query f a event x) :
    Correct f a ε (do tick cost; D) := by
  unfold Correct at *
  simp only [eq] at h
  exact h

lemma cleared_correct (hr : ε ≤ 1) {m : K → ℚ} (hv : Clear.Valid m f a) (cost : ℕ) :
    Correct f a ε (do
      tick cost
      integer io ko js he (Clear.terms m f) (Clear.degree m hd) (Clear.thresholds m a)) := by
  refine transfer f a cost ?_ (Clear.query hv)
  rw [integer_eq]
  have hp : 0 < factor I K d ε := by
    unfold factor
    exact_mod_cast growScale_pos (Fintype.card I) (Fintype.card K) d he
  refine transfer _ _ _ ?_ (query_scaled hp _ _)
  exact transfer _ _ _ (collect_correct io ko js he _ (scaledF_degree _ (Clear.degree m hd)) _ hr)
    (fun _ _ => rfl)

#print axioms collect_correct
#print axioms cleared_correct

end ThresholdCounting.Normal.RationalRun

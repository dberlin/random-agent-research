module

public import SharedCircuit
public import TwistedLadder

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.ParityEdges Multi.TwistedLadder
open Multi.AdjacentReversal (maskTable)
open Finset Classical

variable {D A B : Type} {P : Params} {W : Finset (Wire D A)} {f : Wire D A}
    {a p : ℕ}

/-- Restrict the oracle to the labelled ladder graphs. -/
def ladder (P : Params) (labels : Vertex P → Finset D) (x : Cube P.b) : Table D :=
  fun g X => edgeORLabel P x labels g X = true

variable (labels : Vertex P → Finset D) (b : Bool) (X : Finset A)

def row (f : Wire D A) (x : Cube P.b) : Bool := decide (f (ladder P labels x) b X)

private def Stable (S : Cube P.b → Prop) (f : Wire D A) :=
  ∀ x y, S x → S y → (f (ladder P labels x) b X ↔ f (ladder P labels y) b X)

private def Known (S : Cube P.b → Prop) (W : Finset (Wire D A)) :=
  ∀ g ∈ W, Stable labels b X S g

variable {labels b X} {S : Cube P.b → Prop}

private theorem Known.get (old : Known labels b X S W) (ok : Available W f) :
    Stable labels b X S f := by
  rcases ok with ⟨_,_,rfl⟩|mem
  · exact fun _ _ _ _ => Iff.rfl
  · exact old f mem

private theorem Ports.query [Fintype B] (args : Ports W B) (oracle : Table D → Table B)
    (old : Known labels b X S W)
    (test : ∀ g Y, ∃ U, ∀ x, decide (oracle (ladder P labels x) g Y) = edgeOR P x g U) :
    ∃ g U, ∀ x, S x → row labels b X (args.read oracle) x = edgeOR P x g U := by
  by_cases nonempty : ∃ x, S x
  · obtain ⟨y,hy⟩ := nonempty
    let g := decide (args.flag (ladder P labels y) b X)
    let Y := univ.filter fun i => args.data i (ladder P labels y) b X
    obtain ⟨U,hit⟩ := test g Y
    refine ⟨g,U,fun x hx => ?_⟩
    have flag : decide (args.flag (ladder P labels x) b X) = g :=
      decide_eq_decide.mpr (old.get args.flag_ok x y hx hy)
    have data : (univ.filter fun i => args.data i (ladder P labels x) b X) = Y := by
      ext i
      simp only [Y,mem_filter,mem_univ,true_and]
      exact old.get (args.data_ok i) x y hx hy
    unfold row Ports.read
    rw [flag,data,hit]
  · exact ⟨false,fun _ => false,fun x hx => (nonempty ⟨x,hx⟩).elim⟩

/-- Continuation invariant: once the recorded gates are constant on a
    branch, any further q-query procedure can be prefixed by this circuit. -/
private def Prefix (labels : Vertex P → Finset D) (b : Bool) (X : Finset A)
    (p : ℕ) (W : Finset (Wire D A)) := ∀ (q : ℕ) (target : Cube P.b → Bool),
  (∀ S, Known labels b X S W → ∃ t : EdgeORTree P q, ∀ x, S x → evalEdgeORTree P t x = target x) →
  ∃ t : EdgeORTree P (p+q), ∀ x, evalEdgeORTree P t x = target x

-- Use the circuit's finite-domain equality for every wire-set insertion.
variable [Fintype D]

private theorem Known.inserted (old : Known labels b X S W) (stable : Stable labels b X S f) :
    Known labels b X S (insert f W) := by
  intro g hg
  rcases mem_insert.mp hg with rfl|mem
  · exact stable
  · exact old g mem

private theorem Prefix.ordinary (h : Prefix labels b X p W)
    (fixed : ∀ S, Known labels b X S W → Stable labels b X S f) :
    Prefix labels b X p (insert f W) := by
  intro q target finish
  exact h q target fun S known => finish S (known.inserted (fixed S known))

private theorem Prefix.probe (h : Prefix labels b X p W)
    (available : ∀ S, Known labels b X S W →
      ∃ g U, ∀ x, S x → row labels b X f x = edgeOR P x g U) :
    Prefix labels b X (p+1) (insert f W) := by
  intro q target finish
  rw [show p+1+q = p+(q+1) by omega]
  apply h
  intro S known
  obtain ⟨g,U,answer⟩ := available S known
  let branch := fun v x => S x ∧ edgeOR P x g U = v
  have next (v : Bool) : Known labels b X (branch v) (insert f W) := by
    have base : Known labels b X (branch v) W :=
      fun w hw x y hx hy => known w hw x y hx.1 hy.1
    refine base.inserted ?_
    intro x y hx hy
    exact decide_eq_decide.mp (((answer x hx.1).trans hx.2).trans ((answer y hy.1).trans hy.2).symm)
  choose sub eq using fun v => finish (branch v) (next v)
  exact ⟨.branch g U sub,fun x hx => eq _ x ⟨hx,rfl⟩⟩

private theorem Prefix.conjunction (h : Prefix labels b X p W) {g : Wire D A}
    (left : Available W f) (right : Available W g) :
    Prefix labels b X p (insert (fun F => both (f F) (g F)) W) :=
  h.ordinary (f := fun F => both (f F) (g F)) fun _ prev x y hx hy =>
    and_congr (prev.get left x y hx hy) (prev.get right x y hx hy)

private theorem Prefix.disjunction (h : Prefix labels b X p W) {g : Wire D A}
    (left : Available W f) (right : Available W g) :
    Prefix labels b X p (insert (fun F => either (f F) (g F)) W) :=
  h.ordinary (f := fun F => either (f F) (g F)) fun _ prev x y hx hy =>
    or_congr (prev.get left x y hx hy) (prev.get right x y hx hy)

private theorem Prefix.invert (h : Prefix labels b X p W) (input : Available W f) :
    Prefix labels b X p (insert (fun F => neg (f F)) W) :=
  h.ordinary (f := fun F => neg (f F)) fun _ prev x y hx hy =>
    not_congr (prev.get input x y hx hy)

omit [Fintype D] in
private theorem query_value {q : Prop} [Decidable q] {z : Bool} (eq : q ↔ z = true) :
    decide q = z := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact eq

private theorem Prefix.plain (h : Prefix labels b X p W) (args : Ports W D) :
    Prefix labels b X (p+1) (insert (args.read id) W) := by
  refine h.probe (f := args.read id) fun _ prev => args.query id prev fun _ Y =>
    ⟨fun v => decide (labels v ⊆ Y),fun x => ?_⟩
  exact query_value Iff.rfl

private theorem Prefix.masked (h : Prefix labels b X p W) (args : Ports W (D ⊕ D)) :
    Prefix labels b X (p+1) (insert (args.read maskTable) W) := by
  refine h.probe (f := args.read maskTable) fun _ prev => args.query maskTable prev fun _ Y =>
    ⟨fun v => decide (labels v ⊆ univ.filter fun i => Sum.inl i ∈ Y ∧ Sum.inr i ∈ Y),fun x => ?_⟩
  exact query_value Iff.rfl

private theorem Circuit.paths (net : Circuit D A a p W) : Prefix labels b X p W := by
  induction net with
  | start =>
    intro q target finish
    rw [zero_add]
    obtain ⟨t,eq⟩ := finish (fun _ => True) (fun _ h => (notMem_empty _ h).elim)
    exact ⟨t,fun x => eq x trivial⟩
  | conj _ left right ih => exact ih.conjunction left right
  | disj _ left right ih => exact ih.disjunction left right
  | inv _ input ih => exact ih.invert input
  | plain _ args ih => exact ih.plain args
  | masked _ args ih => exact ih.masked args

/-- Every scalar row of the very same generator has a p-query tree. -/
theorem Generator.tree (gen : Generator D A a p) (labels : Vertex P → Finset D)
    (b : Bool) (X : Finset A) : ∃ t : EdgeORTree P p, ∀ x,
      evalEdgeORTree P t x = row labels b X gen.out x := by
  refine gen.circuit.paths (labels := labels) (b := b) (X := X) 0 (row labels b X gen.out) ?_
  intro S old
  by_cases nonempty : ∃ x, S x
  · obtain ⟨y,hy⟩ := nonempty
    exact ⟨.leaf (row labels b X gen.out y),fun x hx => decide_eq_decide.mpr (old.get gen.ready y x hy hx)⟩
  · exact ⟨.leaf false,fun x hx => (nonempty ⟨x,hx⟩).elim⟩

end Multi.OracleReplay

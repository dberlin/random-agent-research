module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Core Definitions for WL Bounded-Degree Graph Transfer

This file defines:
1. `ColoredMatrixSchema` and `ColoredMatrixGraph`: the shared template and bipartite
   colored matrix graphs (`G₀`, `G₁`) on `OrigVertex S`.
2. The bijective `m`-pebble game (`IsPartialIso`, `DuplicatorWinsN`, `DuplicatorWins`)
   for colored and uncolored simple graphs, together with basic monotonicity and
   invariant lemmas.
-/

@[expose] public section

namespace WlTransfer

/-! ### Colored Matrix Graphs -/

/-- Shared structural template across a pair of colored matrix graphs `G₀` and `G₁`. -/
structure ColoredMatrixSchema where
  BitClass : Type
  [bitFintype : Fintype BitClass]
  [bitDecEq : DecidableEq BitClass]
  [bitNonempty : Nonempty BitClass]
  TripleClass : Type
  [tripleFintype : Fintype TripleClass]
  [tripleDecEq : DecidableEq TripleClass]
  bitSize : BitClass → ℕ
  hBitSize : ∀ i, bitSize i = 1 ∨ bitSize i = 2
  incTriples : BitClass → List TripleClass
  hIncTriplesNodup : ∀ i, (incTriples i).Nodup
  incBits : TripleClass → Fin 3 → BitClass
  hIncBitsInj : ∀ j, Function.Injective (incBits j)
  hIncConsistent : ∀ i j, j ∈ incTriples i ↔ ∃ r : Fin 3, incBits j r = i
  hFull0 : ∀ j, bitSize (incBits j 0) = 2

attribute [instance]
  ColoredMatrixSchema.bitFintype
  ColoredMatrixSchema.bitDecEq
  ColoredMatrixSchema.bitNonempty
  ColoredMatrixSchema.tripleFintype
  ColoredMatrixSchema.tripleDecEq

namespace ColoredMatrixSchema

lemma bitSize_pos (S : ColoredMatrixSchema) (i : S.BitClass) : 0 < S.bitSize i := by
  rcases S.hBitSize i with h | h <;> omega

lemma bitSize_le_two (S : ColoredMatrixSchema) (i : S.BitClass) : S.bitSize i ≤ 2 := by
  rcases S.hBitSize i with h | h <;> omega

lemma incTriples_mem_of_incBits (S : ColoredMatrixSchema) (j : S.TripleClass) (r : Fin 3) :
    j ∈ S.incTriples (S.incBits j r) :=
  (S.hIncConsistent (S.incBits j r) j).2 ⟨r, rfl⟩

end ColoredMatrixSchema

/-- Vertex type of a colored matrix graph with schema `S`. -/
inductive OrigVertex (S : ColoredMatrixSchema) where
  | bit (i : S.BitClass) (idx : Fin (S.bitSize i))
  | triple (j : S.TripleClass) (idx : Fin 4)

namespace OrigVertex

/-- Color of an original vertex: its bit class or triple class. -/
def color {S : ColoredMatrixSchema} : OrigVertex S → S.BitClass ⊕ S.TripleClass
  | .bit i _ => Sum.inl i
  | .triple j _ => Sum.inr j

/-- Equivalence between `OrigVertex S` and an explicit sum of sigma/product types. -/
def equivSum (S : ColoredMatrixSchema) :
    OrigVertex S ≃ (Σ i : S.BitClass, Fin (S.bitSize i)) ⊕ (S.TripleClass × Fin 4) where
  toFun
    | .bit i u => Sum.inl ⟨i, u⟩
    | .triple j v => Sum.inr (j, v)
  invFun
    | Sum.inl ⟨i, u⟩ => .bit i u
    | Sum.inr (j, v) => .triple j v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, u⟩ | ⟨j, v⟩ <;> rfl

instance instDecidableEq (S : ColoredMatrixSchema) : DecidableEq (OrigVertex S) :=
  (equivSum S).decidableEq

instance instFintype (S : ColoredMatrixSchema) : Fintype (OrigVertex S) :=
  Fintype.ofEquiv _ (equivSum S).symm

end OrigVertex

/-- A colored matrix graph realizing a `ColoredMatrixSchema`. -/
structure ColoredMatrixGraph (S : ColoredMatrixSchema) where
  adj : ∀ (i : S.BitClass), Fin (S.bitSize i) → S.TripleClass → Fin 4 → Prop
  [decAdj : ∀ i u j v, Decidable (adj i u j v)]
  adj_only_inc : ∀ i u j v, adj i u j v → j ∈ S.incTriples i
  bit_deg_two : ∀ i (u : Fin (S.bitSize i)) j, j ∈ S.incTriples i →
    (Finset.univ.filter fun v : Fin 4 => adj i u j v).card = 2
  triple_deg_le_one : ∀ j (v : Fin 4) (r : Fin 3),
    (Finset.univ.filter fun u : Fin (S.bitSize (S.incBits j r)) =>
      adj (S.incBits j r) u j v).card ≤ 1
  triple_full_deg_one : ∀ j (v : Fin 4) (r : Fin 3), S.bitSize (S.incBits j r) = 2 →
    (Finset.univ.filter fun u : Fin (S.bitSize (S.incBits j r)) =>
      adj (S.incBits j r) u j v).card = 1

attribute [instance] ColoredMatrixGraph.decAdj

namespace ColoredMatrixGraph

/-- Bipartite simple graph on `OrigVertex S` induced by a `ColoredMatrixGraph`. -/
def toSimpleGraph {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S) :
    SimpleGraph (OrigVertex S) where
  Adj x y :=
    match x, y with
    | .bit i u, .triple j v => G.adj i u j v
    | .triple j v, .bit i u => G.adj i u j v
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance instDecidableRelAdj {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S) :
    DecidableRel G.toSimpleGraph.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [toSimpleGraph] <;> infer_instance

@[simp]
lemma toSimpleGraph_adj_bit_bit {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (i i' : S.BitClass) (u : Fin (S.bitSize i)) (u' : Fin (S.bitSize i')) :
    ¬ G.toSimpleGraph.Adj (.bit i u) (.bit i' u') :=
  id

@[simp]
lemma toSimpleGraph_adj_triple_triple {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (j j' : S.TripleClass) (v v' : Fin 4) :
    ¬ G.toSimpleGraph.Adj (.triple j v) (.triple j' v') :=
  id

@[simp]
lemma toSimpleGraph_adj_bit_triple {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (i : S.BitClass) (u : Fin (S.bitSize i)) (j : S.TripleClass) (v : Fin 4) :
    G.toSimpleGraph.Adj (.bit i u) (.triple j v) ↔ G.adj i u j v :=
  Iff.rfl

@[simp]
lemma toSimpleGraph_adj_triple_bit {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (j : S.TripleClass) (v : Fin 4) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    G.toSimpleGraph.Adj (.triple j v) (.bit i u) ↔ G.adj i u j v :=
  Iff.rfl

lemma triple_deg_zero_one {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (j : S.TripleClass) (v : Fin 4) :
    (Finset.univ.filter fun u : Fin (S.bitSize (S.incBits j 0)) =>
      G.adj (S.incBits j 0) u j v).card = 1 :=
  G.triple_full_deg_one j v 0 (S.hFull0 j)

lemma existsUnique_bit0_adj {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (j : S.TripleClass) (v : Fin 4) :
    ∃! u : Fin (S.bitSize (S.incBits j 0)), G.adj (S.incBits j 0) u j v := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (G.triple_deg_zero_one j v)
  refine ⟨u, ?_, ?_⟩
  · have hmem : u ∈ Finset.univ.filter fun u' => G.adj (S.incBits j 0) u' j v := by
      rw [hu]; exact Finset.mem_singleton_self u
    exact (Finset.mem_filter.mp hmem).2
  · intro u' hu'
    have hmem : u' ∈ Finset.univ.filter fun u'' => G.adj (S.incBits j 0) u'' j v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩
    rw [hu] at hmem
    exact Finset.mem_singleton.mp hmem

end ColoredMatrixGraph

/-! ### Bijective `m`-Pebble Game -/

section PebbleGame

variable {V₀ V₁ C : Type*}

/-- A pebble configuration `pos` is a partial isomorphism between colored graphs
`(G₀, col₀)` and `(G₁, col₁)`. -/
def IsPartialIso (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (col₀ : V₀ → C) (col₁ : V₁ → C) {m : ℕ} (pos : Fin m → Option (V₀ × V₁)) : Prop :=
  ∀ (a b : Fin m) (x y : V₀) (x' y' : V₁),
    pos a = some (x, x') → pos b = some (y, y') →
      (x = y ↔ x' = y') ∧ (G₀.Adj x y ↔ G₁.Adj x' y') ∧ col₀ x = col₁ x'

/-- Duplicator wins the `n`-round bijective `m`-pebble game starting from position `pos`. -/
def DuplicatorWinsN (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (col₀ : V₀ → C) (col₁ : V₁ → C) (m : ℕ) :
    ℕ → (Fin m → Option (V₀ × V₁)) → Prop
  | 0, pos => IsPartialIso G₀ G₁ col₀ col₁ pos
  | n + 1, pos =>
      IsPartialIso G₀ G₁ col₀ col₁ pos ∧
        ∀ (s : Fin m), ∃ (f : V₀ ≃ V₁), ∀ (x : V₀),
          DuplicatorWinsN G₀ G₁ col₀ col₁ m n (Function.update pos s (some (x, f x)))

/-- Duplicator wins the bijective `m`-pebble game for all finite round counts `n`. -/
def DuplicatorWins (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (col₀ : V₀ → C) (col₁ : V₁ → C) (m : ℕ) (pos : Fin m → Option (V₀ × V₁)) : Prop :=
  ∀ n : ℕ, DuplicatorWinsN G₀ G₁ col₀ col₁ m n pos

/-- Empty pebble configuration (no pebbles placed). -/
def emptyPos (m : ℕ) : Fin m → Option (V₀ × V₁) := fun _ => none

/-- Uncolored specialization of `IsPartialIso`. -/
def IsPartialIsoUncolored (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    {m : ℕ} (pos : Fin m → Option (V₀ × V₁)) : Prop :=
  IsPartialIso G₀ G₁ (fun _ => ()) (fun _ => ()) pos

/-- Uncolored specialization of `DuplicatorWinsN`. -/
def DuplicatorWinsNUncolored (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (m n : ℕ) (pos : Fin m → Option (V₀ × V₁)) : Prop :=
  DuplicatorWinsN G₀ G₁ (fun _ => ()) (fun _ => ()) m n pos

/-- Uncolored specialization of `DuplicatorWins`. -/
def DuplicatorWinsUncolored (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (m : ℕ) (pos : Fin m → Option (V₀ × V₁)) : Prop :=
  DuplicatorWins G₀ G₁ (fun _ => ()) (fun _ => ()) m pos

lemma IsPartialIso.empty (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (col₀ : V₀ → C) (col₁ : V₁ → C) (m : ℕ) :
    IsPartialIso G₀ G₁ col₀ col₁ (emptyPos m) := by
  intro a _ _ _ _ _ ha
  simp [emptyPos] at ha

lemma IsPartialIso.uncolored {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ} {pos : Fin m → Option (V₀ × V₁)}
    (h : IsPartialIso G₀ G₁ col₀ col₁ pos) :
    IsPartialIsoUncolored G₀ G₁ pos := by
  intro a b x y x' y' ha hb
  obtain ⟨heq, hadj, _⟩ := h a b x y x' y' ha hb
  exact ⟨heq, hadj, rfl⟩

lemma DuplicatorWinsN.isPartialIso {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m n : ℕ} {pos : Fin m → Option (V₀ × V₁)}
    (h : DuplicatorWinsN G₀ G₁ col₀ col₁ m n pos) :
    IsPartialIso G₀ G₁ col₀ col₁ pos := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

lemma DuplicatorWinsN_mono {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ} :
    ∀ {n₁ n₂ : ℕ} {pos : Fin m → Option (V₀ × V₁)},
      n₁ ≤ n₂ →
      DuplicatorWinsN G₀ G₁ col₀ col₁ m n₂ pos →
      DuplicatorWinsN G₀ G₁ col₀ col₁ m n₁ pos
  | 0, _, _, _, h => h.isPartialIso
  | n₁ + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero n₁)
  | n₁ + 1, n₂ + 1, _, hle, ⟨hiso, hstep⟩ => by
      refine ⟨hiso, fun s => ?_⟩
      obtain ⟨f, hf⟩ := hstep s
      exact ⟨f, fun x => DuplicatorWinsN_mono (Nat.le_of_succ_le_succ hle) (hf x)⟩

lemma DuplicatorWinsN_zero_empty (G₀ : SimpleGraph V₀) (G₁ : SimpleGraph V₁)
    (col₀ : V₀ → C) (col₁ : V₁ → C) (m : ℕ) :
    DuplicatorWinsN G₀ G₁ col₀ col₁ m 0 (emptyPos m) :=
  IsPartialIso.empty G₀ G₁ col₀ col₁ m

lemma DuplicatorWins_empty {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ} :
    DuplicatorWins G₀ G₁ col₀ col₁ m (emptyPos m) ↔
      ∀ n : ℕ, DuplicatorWinsN G₀ G₁ col₀ col₁ m n (emptyPos m) :=
  Iff.rfl

lemma DuplicatorWinsN_uncolored_of_colored {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ} :
    ∀ {n : ℕ} {pos : Fin m → Option (V₀ × V₁)},
      DuplicatorWinsN G₀ G₁ col₀ col₁ m n pos →
      DuplicatorWinsNUncolored G₀ G₁ m n pos
  | 0, _, h => h.uncolored
  | _ + 1, _, ⟨hiso, hstep⟩ => by
      refine ⟨hiso.uncolored, fun s => ?_⟩
      obtain ⟨f, hf⟩ := hstep s
      exact ⟨f, fun x => DuplicatorWinsN_uncolored_of_colored (hf x)⟩

lemma DuplicatorWins_uncolored_of_colored {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ} {pos : Fin m → Option (V₀ × V₁)}
    (h : DuplicatorWins G₀ G₁ col₀ col₁ m pos) :
    DuplicatorWinsUncolored G₀ G₁ m pos :=
  fun n => DuplicatorWinsN_uncolored_of_colored (h n)

lemma DuplicatorWins_of_invariant {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁}
    {col₀ : V₀ → C} {col₁ : V₁ → C} {m : ℕ}
    (I : (Fin m → Option (V₀ × V₁)) → Prop)
    (hiso : ∀ pos, I pos → IsPartialIso G₀ G₁ col₀ col₁ pos)
    (hstep : ∀ pos, I pos → ∀ s : Fin m, ∃ f : V₀ ≃ V₁,
      ∀ x : V₀, I (Function.update pos s (some (x, f x)))) :
    ∀ {pos}, I pos → DuplicatorWins G₀ G₁ col₀ col₁ m pos := by
  intro pos hI n
  induction n generalizing pos with
  | zero => exact hiso pos hI
  | succ n ih =>
      refine ⟨hiso pos hI, fun s => ?_⟩
      obtain ⟨f, hf⟩ := hstep pos hI s
      exact ⟨f, fun x => ih (hf x)⟩

end PebbleGame

end WlTransfer

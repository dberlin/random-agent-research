module
public import Defs
public import FO4
public import TransferGraph
public import NOTransfer
public import YESTransfer
public import OrderDiameter
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Perm

/-!
# Seed-Payload Extended Subcubic Bipartite Transfer Graph

This file extends `transferGraph` with a seed-encoding payload tree attached to a
public degree-3 `fork` vertex hanging off `header`:
- `header` — direct edge — `fork` (degree 3),
- `fork` — `22`-link — root of a balanced ordered full binary tree `payloadTree r = mkBalTree 0 r`
  with alternating `(4, 6)/(8, 10)` child link lengths,
- at each leaf `i : Fin r` of `payloadTree r`: one direct leaf (degree 1) and one terminal
  path of length `2` (if `y i = false`) or `3` (if `y i = true`) to a leaf (degree 1),
- `fork` — `24`-link — `heap 0` (binary heap on `Fin P`, `P ≥ 3`).

Main exported theorems:
1. Structural properties: `payloadTransferGraph_degree_le_three`,
   `payloadTransferGraph_bipartite`, `payloadTransferGraph_connected`,
   `payloadTransferGraph_girth_ge`, `payloadTransferVertex_card_eq`, `payloadOrder_le`.
2. Seed recovery & nonisomorphism: `seed_eq_of_iso`, `payload_nonIso_of_ne_seed`.
3. Exact two-sided `(k + 1)`-pair bijective pebble game transfer:
   `payload_no_transfer`, `payload_yes_transfer`, `payload_wl_transfer_iff`.
-/

@[expose] public section

namespace WlTransfer

/-! ### Section 1: Payload Tree, Vertex Type, and Exact Order -/

/-- Balanced ordered full binary tree with `r` leaves for the seed payload. -/
def payloadTree (r : ℕ) : BinTree :=
  mkBalTree 0 r

/-- Terminal path length at a payload leaf: `2` for `false`, `3` for `true`. -/
def tailLen (b : Bool) : ℕ :=
  if b then 3 else 2

lemma tailLen_ge_two (b : Bool) : 2 ≤ tailLen b := by
  cases b <;> simp [tailLen]

lemma tailLen_le_three (b : Bool) : tailLen b ≤ 3 := by
  cases b <;> simp [tailLen]

lemma tailLen_injective : Function.Injective tailLen := by
  intro a b h
  cases a <;> cases b <;> simp [tailLen] at h ⊢

/-- The unique leaf of `payloadTree r` assigned to seed bit index `i : Fin r`. -/
def payloadLeafNode (r : ℕ) (hr : 1 ≤ r) (i : Fin r) : BinNode (payloadTree r) :=
  mkBalTree.leafNode 0 r (by omega) i.val (Nat.zero_le _) (by omega)

lemma isLeaf_payloadLeafNode (r : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    (payloadLeafNode r hr i).isLeaf = true :=
  mkBalTree.isLeaf_leafNode _ _ _ _ _ _

lemma payloadLeafNode_injective (r : ℕ) (hr : 1 ≤ r) :
    Function.Injective (payloadLeafNode r hr) := by
  intro i₁ i₂ h
  exact Fin.ext (mkBalTree.leafNode_injective _ _ _ _ _ _ _ h)

lemma existsUnique_payloadLeafNode_of_isLeaf (r : ℕ) (hr : 1 ≤ r)
    (u : BinNode (payloadTree r)) (hu : u.isLeaf = true) :
    ∃! i : Fin r, payloadLeafNode r hr i = u := by
  obtain ⟨k, hk1, hk2, rfl⟩ :=
    mkBalTree.eq_leafNode_of_isLeaf 0 r (by omega) u hu
  refine ⟨⟨k, by omega⟩, rfl, fun i hi => payloadLeafNode_injective r hr hi⟩

/-- Vertex type of the seed-payload extended transfer graph. -/
inductive PayloadTransferVertex (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) where
  | base (v : TransferVertex S L 0)
  | fork
  | forkTreeLink (t : Fin 21)
  | forkHeapLink (t : Fin 23)
  | payloadNode (u : BinNode (payloadTree r))
  | payloadEdge (u : BinNode (payloadTree r)) (hu : u ≠ .root)
      (t : Fin (parentLinkLen u - 1))
  | leafDirect (i : Fin r)
  | leafTail (i : Fin r) (t : Fin (tailLen (y i)))
  | heap (p : Fin P)

namespace PayloadTransferVertex

/-- Explicit sum representation of `PayloadTransferVertex S L P r y`. -/
abbrev SumRep (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) : Type :=
  TransferVertex S L 0 ⊕
  Unit ⊕
  Fin 21 ⊕
  Fin 23 ⊕
  BinNode (payloadTree r) ⊕
  (Σ u : { u : BinNode (payloadTree r) // u ≠ .root }, Fin (parentLinkLen u.1 - 1)) ⊕
  Fin r ⊕
  (Σ i : Fin r, Fin (tailLen (y i))) ⊕
  Fin P

/-- Equivalence between `PayloadTransferVertex S L P r y` and `SumRep S L P r y`. -/
def equivSum (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) :
    PayloadTransferVertex S L P r y ≃ SumRep S L P r y where
  toFun
    | .base v => Sum.inl v
    | .fork => Sum.inr (Sum.inl ())
    | .forkTreeLink t => Sum.inr (Sum.inr (Sum.inl t))
    | .forkHeapLink t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .payloadNode u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))
    | .payloadEdge u hu t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨u, hu⟩, t⟩)))))
    | .leafDirect i =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
    | .leafTail i t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, t⟩)))))))
    | .heap p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))))
  invFun
    | Sum.inl v => .base v
    | Sum.inr (Sum.inl ()) => .fork
    | Sum.inr (Sum.inr (Sum.inl t)) => .forkTreeLink t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .forkHeapLink t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) => .payloadNode u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨u, hu⟩, t⟩))))) =>
        .payloadEdge u hu t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) =>
        .leafDirect i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, t⟩))))))) =>
        .leafTail i t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))) =>
        .heap p
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with v | ⟨⟩ | t | t | u | ⟨⟨u, hu⟩, t⟩ | i | ⟨i, t⟩ | p <;> rfl

instance instDecidableEq (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) :
    DecidableEq (PayloadTransferVertex S L P r y)
  | .base v₁, .base v₂ =>
      if h : v₁ = v₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .fork, .fork => isTrue rfl
  | .forkTreeLink t₁, .forkTreeLink t₂ =>
      if h : t₁ = t₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .forkHeapLink t₁, .forkHeapLink t₂ =>
      if h : t₁ = t₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .payloadNode u₁, .payloadNode u₂ =>
      if h : u₁ = u₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .payloadEdge u₁ _ t₁, .payloadEdge u₂ _ t₂ =>
      if h1 : u₁ = u₂ then by
        subst h1
        exact if h2 : t₁ = t₂ then isTrue (h2 ▸ rfl)
          else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .leafDirect i₁, .leafDirect i₂ =>
      if h : i₁ = i₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .leafTail i₁ t₁, .leafTail i₂ t₂ =>
      if h1 : i₁ = i₂ then by
        subst h1
        exact if h2 : t₁ = t₂ then isTrue (h2 ▸ rfl)
          else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .heap p₁, .heap p₂ =>
      if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .base _, .fork | .base _, .forkTreeLink _ | .base _, .forkHeapLink _
  | .base _, .payloadNode _ | .base _, .payloadEdge _ _ _ | .base _, .leafDirect _
  | .base _, .leafTail _ _ | .base _, .heap _
  | .fork, .base _ | .fork, .forkTreeLink _ | .fork, .forkHeapLink _
  | .fork, .payloadNode _ | .fork, .payloadEdge _ _ _ | .fork, .leafDirect _
  | .fork, .leafTail _ _ | .fork, .heap _
  | .forkTreeLink _, .base _ | .forkTreeLink _, .fork | .forkTreeLink _, .forkHeapLink _
  | .forkTreeLink _, .payloadNode _ | .forkTreeLink _, .payloadEdge _ _ _
  | .forkTreeLink _, .leafDirect _ | .forkTreeLink _, .leafTail _ _ | .forkTreeLink _, .heap _
  | .forkHeapLink _, .base _ | .forkHeapLink _, .fork | .forkHeapLink _, .forkTreeLink _
  | .forkHeapLink _, .payloadNode _ | .forkHeapLink _, .payloadEdge _ _ _
  | .forkHeapLink _, .leafDirect _ | .forkHeapLink _, .leafTail _ _ | .forkHeapLink _, .heap _
  | .payloadNode _, .base _ | .payloadNode _, .fork | .payloadNode _, .forkTreeLink _
  | .payloadNode _, .forkHeapLink _ | .payloadNode _, .payloadEdge _ _ _
  | .payloadNode _, .leafDirect _ | .payloadNode _, .leafTail _ _ | .payloadNode _, .heap _
  | .payloadEdge _ _ _, .base _ | .payloadEdge _ _ _, .fork | .payloadEdge _ _ _, .forkTreeLink _
  | .payloadEdge _ _ _, .forkHeapLink _ | .payloadEdge _ _ _, .payloadNode _
  | .payloadEdge _ _ _, .leafDirect _ | .payloadEdge _ _ _, .leafTail _ _ | .payloadEdge _ _ _, .heap _
  | .leafDirect _, .base _ | .leafDirect _, .fork | .leafDirect _, .forkTreeLink _
  | .leafDirect _, .forkHeapLink _ | .leafDirect _, .payloadNode _ | .leafDirect _, .payloadEdge _ _ _
  | .leafDirect _, .leafTail _ _ | .leafDirect _, .heap _
  | .leafTail _ _, .base _ | .leafTail _ _, .fork | .leafTail _ _, .forkTreeLink _
  | .leafTail _ _, .forkHeapLink _ | .leafTail _ _, .payloadNode _ | .leafTail _ _, .payloadEdge _ _ _
  | .leafTail _ _, .leafDirect _ | .leafTail _ _, .heap _
  | .heap _, .base _ | .heap _, .fork | .heap _, .forkTreeLink _
  | .heap _, .forkHeapLink _ | .heap _, .payloadNode _ | .heap _, .payloadEdge _ _ _
  | .heap _, .leafDirect _ | .heap _, .leafTail _ _ =>
      isFalse (fun h => by cases h)

instance instNonempty (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) :
    Nonempty (PayloadTransferVertex S L P r y) := ⟨.fork⟩

instance instFintype (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) :
    Fintype (PayloadTransferVertex S L P r y) :=
  Fintype.ofEquiv _ (equivSum S L P r y).symm

end PayloadTransferVertex

/-- Exact vertex count of the fork + payload tree + leaf attachments (excluding `base` and `heap`). -/
noncomputable def payloadOrder (r : ℕ) (y : Fin r → Bool) : ℕ :=
  45 +
  Fintype.card (BinNode (payloadTree r)) +
  Fintype.card (Σ u : { u : BinNode (payloadTree r) // u ≠ .root },
    Fin (parentLinkLen u.1 - 1)) +
  r +
  Fintype.card (Σ i : Fin r, Fin (tailLen (y i)))

/-- Exact vertex count decomposition: `baseOrder S L + payloadOrder r y + P`. -/
theorem payloadTransferVertex_card_eq (S : ColoredMatrixSchema) (L P r : ℕ) (y : Fin r → Bool) :
    Fintype.card (PayloadTransferVertex S L P r y) = baseOrder S L + payloadOrder r y + P := by
  rw [Fintype.card_congr (PayloadTransferVertex.equivSum S L P r y)]
  unfold PayloadTransferVertex.SumRep payloadOrder
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  rw [transferVertex_card_eq S L 0]
  omega

/-- Explicit linear bound `payloadOrder r y ≤ 25 * r + 50` for all `r ≥ 1`. -/
theorem payloadOrder_le (r : ℕ) (hr : 1 ≤ r) (y : Fin r → Bool) :
    payloadOrder r y ≤ 25 * r + 50 := by
  unfold payloadOrder
  have hnodes : Fintype.card (BinNode (payloadTree r)) = 2 * r - 1 :=
    card_binNode_mkBalTree_of_pos 0 r hr
  have hedges :
      Fintype.card (Σ u : { u : BinNode (payloadTree r) // u ≠ .root },
        Fin (parentLinkLen u.1 - 1)) ≤ 9 * (2 * r - 1) := by
    rw [Fintype.card_sigma]
    calc
      ∑ u : { u : BinNode (payloadTree r) // u ≠ .root },
          Fintype.card (Fin (parentLinkLen u.1 - 1))
          ≤ ∑ _u : { u : BinNode (payloadTree r) // u ≠ .root }, 9 := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Fintype.card_fin]
            have := parentLinkLen_le_ten u.1
            omega
      _ = Fintype.card { u : BinNode (payloadTree r) // u ≠ .root } * 9 := by simp
      _ ≤ Fintype.card (BinNode (payloadTree r)) * 9 :=
            Nat.mul_le_mul_right 9 (Fintype.card_subtype_le _)
      _ = 9 * (2 * r - 1) := by rw [hnodes, Nat.mul_comm]
  have htails : Fintype.card (Σ i : Fin r, Fin (tailLen (y i))) ≤ 3 * r := by
    rw [Fintype.card_sigma]
    calc
      ∑ i : Fin r, Fintype.card (Fin (tailLen (y i)))
          ≤ ∑ _i : Fin r, 3 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Fintype.card_fin]
            exact tailLen_le_three (y i)
      _ = 3 * r := by simp [Nat.mul_comm]
  omega

/-! ### Section 2: Skeleton Forest, Cross-Edges, and Graph Construction -/

/-- Parent map for the skeleton forest of `payloadTransferGraph`. -/
noncomputable def payloadSkelParent {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (hr : 1 ≤ r) :
    PayloadTransferVertex S L P r y → Option (PayloadTransferVertex S L P r y)
  | .base v => (skelParent v).map .base
  | .fork => some (.base .header)
  | .forkTreeLink t =>
      if _h : t.val = 0 then some .fork
      else some (.forkTreeLink ⟨t.val - 1, by omega⟩)
  | .forkHeapLink t =>
      if _h : t.val = 0 then some .fork
      else some (.forkHeapLink ⟨t.val - 1, by omega⟩)
  | .payloadNode u =>
      if hu : u = .root then some (.forkTreeLink ⟨20, by omega⟩)
      else some (.payloadEdge u hu ⟨parentLinkLen u - 2, by have := parentLinkLen_ge_four u; omega⟩)
  | .payloadEdge u hu t =>
      if _h : t.val = 0 then some (.payloadNode (u.parent hu))
      else some (.payloadEdge u hu ⟨t.val - 1, by omega⟩)
  | .leafDirect i => some (.payloadNode (payloadLeafNode r hr i))
  | .leafTail i t =>
      if _h : t.val = 0 then some (.payloadNode (payloadLeafNode r hr i))
      else some (.leafTail i ⟨t.val - 1, by omega⟩)
  | .heap p =>
      if _h : p.val = 0 then some (.forkHeapLink ⟨22, by omega⟩)
      else some (.heap ⟨(p.val - 1) / 2, by omega⟩)

/-- Depth in the skeleton forest (strictly decreases along `payloadSkelParent`). -/
noncomputable def payloadSkelDepth {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (hr : 1 ≤ r) : PayloadTransferVertex S L P r y → ℕ
  | .base v => skelDepth v
  | .fork => 1
  | .forkTreeLink t => t.val + 2
  | .forkHeapLink t => t.val + 2
  | .payloadNode u => 23 + binNodeDist u
  | .payloadEdge u hu t => 23 + binNodeDist (u.parent hu) + t.val + 1
  | .leafDirect i => 23 + binNodeDist (payloadLeafNode r hr i) + 1
  | .leafTail i t => 23 + binNodeDist (payloadLeafNode r hr i) + t.val + 1
  | .heap p => 25 + heapDepth p.val

lemma payloadSkelDepth_parent_lt {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (hr : 1 ≤ r) {x z : PayloadTransferVertex S L P r y}
    (h : payloadSkelParent hr x = some z) :
    payloadSkelDepth hr z < payloadSkelDepth hr x := by
  cases x with
  | base v =>
      simp only [payloadSkelParent, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact skelDepth_parent_lt hw
  | fork =>
      simp only [payloadSkelParent, Option.some.injEq] at h
      subst h; simp [payloadSkelDepth, skelDepth]
  | forkTreeLink t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadSkelDepth]
      · injection h with h; subst h; simp [payloadSkelDepth]; omega
  | forkHeapLink t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadSkelDepth]
      · injection h with h; subst h; simp [payloadSkelDepth]; omega
  | payloadNode u =>
      simp only [payloadSkelParent] at h
      split_ifs at h with hu
      · injection h with h; subst h; subst hu; simp [payloadSkelDepth, binNodeDist]
      · injection h with h; subst h
        simp only [payloadSkelDepth]
        rw [binNodeDist_of_ne_root u hu]
        have := parentLinkLen_ge_four u
        omega
  | payloadEdge u hu t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadSkelDepth]
      · injection h with h; subst h; simp [payloadSkelDepth]; omega
  | leafDirect i =>
      simp only [payloadSkelParent, Option.some.injEq] at h
      subst h; simp [payloadSkelDepth]
  | leafTail i t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadSkelDepth]
      · injection h with h; subst h; simp [payloadSkelDepth]; omega
  | heap p =>
      simp only [payloadSkelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; simp [payloadSkelDepth, hp, heapDepth_zero]
      · injection h with h; subst h
        simp only [payloadSkelDepth]
        have := heapDepth_parent (p := p.val) (by omega)
        omega

/-- Tip–port cross-edges (present only between `.base` vertices). -/
def payloadCrossEdge {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool) :
    PayloadTransferVertex S L P r y → PayloadTransferVertex S L P r y → Prop
  | .base x, .base z => crossEdge G L 0 x z
  | _, _ => False

instance instDecidableRelPayloadCrossEdge {S : ColoredMatrixSchema}
    (G : ColoredMatrixGraph S) (L P r : ℕ) (y : Fin r → Bool) :
    DecidableRel (payloadCrossEdge G L P r y) := fun x z => by
  cases x <;> cases z <;> dsimp [payloadCrossEdge] <;> infer_instance

/-- The seed-payload extended subcubic bipartite transfer graph. -/
noncomputable def payloadTransferGraph {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (_hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (_hP : 3 ≤ P) (hr : 1 ≤ r) :
    SimpleGraph (PayloadTransferVertex S L P r y) where
  Adj x z :=
    payloadSkelParent hr x = some z ∨
    payloadSkelParent hr z = some x ∨
    payloadCrossEdge G L P r y x z ∨
    payloadCrossEdge G L P r y z x
  symm := ⟨fun x z h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h | h
    · exact Nat.lt_irrefl _ (payloadSkelDepth_parent_lt hr h)
    · exact Nat.lt_irrefl _ (payloadSkelDepth_parent_lt hr h)
    · cases x with
      | base v => exact (by cases v <;> simp [payloadCrossEdge, crossEdge] at h)
      | _ => simp [payloadCrossEdge] at h
    · cases x with
      | base v => exact (by cases v <;> simp [payloadCrossEdge, crossEdge] at h)
      | _ => simp [payloadCrossEdge] at h⟩

noncomputable instance instDecidableRelPayloadTransferGraph {S : ColoredMatrixSchema}
    (G : ColoredMatrixGraph S) (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r) :
    DecidableRel (payloadTransferGraph G L P r y hL hP hr).Adj := fun x z => by
  dsimp [payloadTransferGraph]
  infer_instance

/-! ### Section 3: Embedding `TransferVertex S L 0` into `TransferVertex S L 3` -/

section BaseEmbedding

/-- Canonical embedding of non-heap vertices `TransferVertex S L 0` into `TransferVertex S L 3`. -/
def embedBase {S : ColoredMatrixSchema} {L : ℕ} :
    TransferVertex S L 0 → TransferVertex S L 3
  | .header => .header
  | .headerLeaf => .headerLeaf
  | .headerLeafLink t => .headerLeafLink t
  | .headerMasterLink t => .headerMasterLink t
  | .heap p => p.elim0
  | .masterNode u => .masterNode u
  | .masterEdge u hu t => .masterEdge u hu t
  | .anchorFiller i h1 => .anchorFiller i h1
  | .bitLink i u t => .bitLink i u t
  | .portNode i u p => .portNode i u p
  | .portEdge i u p hp t => .portEdge i u p hp t
  | .bitLeaf i u h0 b => .bitLeaf i u h0 b
  | .tripleCenter j v => .tripleCenter j v
  | .arm j v r t => .arm j v r t

lemma embedBase_injective {S : ColoredMatrixSchema} {L : ℕ} :
    Function.Injective (embedBase (S := S) (L := L)) := by
  intro a b h
  cases a with
  | heap p => exact p.elim0
  | _ =>
      cases b with
      | heap q => exact q.elim0
      | _ =>
          simp only [embedBase] at h
          first | (cases h; done) | (cases h; rfl)

lemma embedBase_ne_heap {S : ColoredMatrixSchema} {L : ℕ}
    (v : TransferVertex S L 0) (p : Fin 3) :
    embedBase v ≠ .heap p := by
  cases v with
  | heap q => exact q.elim0
  | _ => simp [embedBase]

lemma exists_embedBase_of_ne_heap {S : ColoredMatrixSchema} {L : ℕ}
    (w : TransferVertex S L 3) (hw : ∀ p : Fin 3, w ≠ .heap p) :
    ∃ v : TransferVertex S L 0, embedBase v = w := by
  cases w with
  | header => exact ⟨.header, rfl⟩
  | headerLeaf => exact ⟨.headerLeaf, rfl⟩
  | headerLeafLink t => exact ⟨.headerLeafLink t, rfl⟩
  | headerMasterLink t => exact ⟨.headerMasterLink t, rfl⟩
  | heap p => exact (hw p rfl).elim
  | masterNode u => exact ⟨.masterNode u, rfl⟩
  | masterEdge u hu t => exact ⟨.masterEdge u hu t, rfl⟩
  | anchorFiller i h1 => exact ⟨.anchorFiller i h1, rfl⟩
  | bitLink i u t => exact ⟨.bitLink i u t, rfl⟩
  | portNode i u p => exact ⟨.portNode i u p, rfl⟩
  | portEdge i u p hp t => exact ⟨.portEdge i u p hp t, rfl⟩
  | bitLeaf i u h0 b => exact ⟨.bitLeaf i u h0 b, rfl⟩
  | tripleCenter j v => exact ⟨.tripleCenter j v, rfl⟩
  | arm j v r t => exact ⟨.arm j v r t, rfl⟩

lemma skelParent_embedBase {S : ColoredMatrixSchema} {L : ℕ}
    (v : TransferVertex S L 0) :
    skelParent (embedBase v) = (skelParent v).map embedBase := by
  cases v with
  | heap p => exact p.elim0
  | header | headerLeaf | anchorFiller _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ =>
      rfl
  | headerLeafLink t | headerMasterLink t | masterNode u | masterEdge u hu t
  | bitLink i u t | portNode i u p | portEdge i u p hp t | arm j v r t =>
      simp only [embedBase, skelParent]
      split_ifs <;> rfl

lemma crossEdge_embedBase {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S) {L : ℕ}
    (u v : TransferVertex S L 0) :
    crossEdge G L 3 (embedBase u) (embedBase v) ↔ crossEdge G L 0 u v := by
  cases u with
  | heap p => exact p.elim0
  | _ =>
      cases v with
      | heap q => exact q.elim0
      | _ => rfl

lemma payloadAdj_base_base_iff {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    (u v : TransferVertex S L 0) :
    (payloadTransferGraph G L P r y hL hP hr).Adj (.base u) (.base v) ↔
      (transferGraph G L 3 hL (by omega)).Adj (embedBase u) (embedBase v) := by
  have hpar : ∀ a b : TransferVertex S L 0,
      payloadSkelParent (P := P) (y := y) hr (.base a) = some (.base b) ↔
      skelParent (embedBase a) = some (embedBase b) := by
    intro a b
    simp only [payloadSkelParent, skelParent_embedBase, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, hw, hwb⟩
      injection hwb with hwb; subst hwb
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, hwb⟩
      have := embedBase_injective hwb
      subst this
      exact ⟨w, hw, rfl⟩
  dsimp [payloadTransferGraph, transferGraph, payloadCrossEdge]
  rw [hpar u v, hpar v u, crossEdge_embedBase G u v, crossEdge_embedBase G v u]

lemma payloadAdj_base_nonbase_iff {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    (u : TransferVertex S L 0) {z : PayloadTransferVertex S L P r y}
    (hz : ∀ v, z ≠ .base v) :
    (payloadTransferGraph G L P r y hL hP hr).Adj (.base u) z ↔
      u = .header ∧ z = .fork := by
  constructor
  · rintro (h | h | h | h)
    · simp only [payloadSkelParent, Option.map_eq_some_iff] at h
      obtain ⟨w, _, hw⟩ := h
      exact (hz w hw.symm).elim
    · cases z with
      | base w => exact (hz w rfl).elim
      | fork =>
          simp only [payloadSkelParent, Option.some.injEq] at h
          injection h with h1
          exact ⟨h1.symm, rfl⟩
      | forkTreeLink _ | forkHeapLink _ | payloadNode _ | payloadEdge _ _ _
      | leafDirect _ | leafTail _ _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · cases z with
      | base w => exact (hz w rfl).elim
      | _ => simp [payloadCrossEdge] at h
    · cases z with
      | base w => exact (hz w rfl).elim
      | _ => simp [payloadCrossEdge] at h
  · rintro ⟨rfl, rfl⟩
    exact Or.inr (Or.inl rfl)

/-- Every non-header `.base v` vertex has the exact same degree in `payloadTransferGraph`
as `embedBase v` has in `transferGraph G L 3`. -/
lemma payloadDegree_base_of_ne_header {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    {v : TransferVertex S L 0} (hv : v ≠ .header) :
    (payloadTransferGraph G L P r y hL hP hr).degree (.base v) =
      (transferGraph G L 3 hL (by omega)).degree (embedBase v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun z _ => match z with | .base w => embedBase w | _ => .header)
    ?_ ?_ ?_
  · intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz ⊢
    cases z with
    | base w => exact (payloadAdj_base_base_iff G L P r y hL hP hr v w).mp hz
    | _ =>
        have h := (payloadAdj_base_nonbase_iff G L P r y hL hP hr v (by simp)).mp hz
        exact (hv h.1).elim
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hz₁ hz₂
    cases z₁ with
    | base w₁ =>
        cases z₂ with
        | base w₂ =>
            exact congrArg PayloadTransferVertex.base (embedBase_injective heq)
        | _ =>
            have h := (payloadAdj_base_nonbase_iff G L P r y hL hP hr v (by simp)).mp hz₂
            exact (hv h.1).elim
    | _ =>
        have h := (payloadAdj_base_nonbase_iff G L P r y hL hP hr v (by simp)).mp hz₁
        exact (hv h.1).elim
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_ne_heap : ∀ p : Fin 3, w ≠ .heap p := by
      intro p hp
      subst hp
      have hadj := (adj_heap_iff G L 3 hL (by omega) p (embedBase v)).mp hw.symm
      rcases hadj with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
      · split_ifs at h1
        · exact hv (embedBase_injective h1)
        · exact embedBase_ne_heap v _ h1
      · exact embedBase_ne_heap v _ h2
      · exact embedBase_ne_heap v _ h3
    obtain ⟨u, rfl⟩ := exists_embedBase_of_ne_heap w hw_ne_heap
    refine ⟨.base u, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, payloadAdj_base_base_iff]
    exact hw

end BaseEmbedding

/-! ### Section 4: Bipartiteness, Adjacency, Exact Degrees, Connectivity, and Girth -/

/-- Explicit 2-coloring witnessing bipartiteness of `payloadTransferGraph`. -/
def payloadBipartColor {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool} :
    PayloadTransferVertex S L P r y → Bool
  | .base v => bipartColor v
  | .fork => true
  | .forkTreeLink t => t.val % 2 == 1
  | .forkHeapLink t => t.val % 2 == 1
  | .payloadNode _ => true
  | .payloadEdge _ _ t => t.val % 2 == 1
  | .leafDirect _ => false
  | .leafTail _ t => t.val % 2 == 1
  | .heap p => heapDepth p.val % 2 == 0

lemma payloadBipartColor_skelParent {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (hr : 1 ≤ r) {x z : PayloadTransferVertex S L P r y}
    (h : payloadSkelParent hr x = some z) :
    payloadBipartColor x ≠ payloadBipartColor z := by
  cases x with
  | base v =>
      simp only [payloadSkelParent, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact bipartColor_skelParent hw
  | fork =>
      simp only [payloadSkelParent, Option.some.injEq] at h
      subst h; simp [payloadBipartColor, bipartColor]
  | forkTreeLink t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadBipartColor, ht]
      · injection h with h; subst h; simp [payloadBipartColor]; omega
  | forkHeapLink t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadBipartColor, ht]
      · injection h with h; subst h; simp [payloadBipartColor]; omega
  | payloadNode u =>
      simp only [payloadSkelParent] at h
      split_ifs at h with hu
      · injection h with h; subst h; simp [payloadBipartColor]
      · injection h with h; subst h
        simp only [payloadBipartColor, ne_eq]
        have hev := parentLinkLen_even u
        have hge := parentLinkLen_ge_four u
        have : (parentLinkLen u - 2) % 2 = 0 := by omega
        simp [this]
  | payloadEdge u hu t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadBipartColor, ht]
      · injection h with h; subst h; simp [payloadBipartColor]; omega
  | leafDirect i =>
      simp only [payloadSkelParent, Option.some.injEq] at h
      subst h; simp [payloadBipartColor]
  | leafTail i t =>
      simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [payloadBipartColor, ht]
      · injection h with h; subst h; simp [payloadBipartColor]; omega
  | heap p =>
      simp only [payloadSkelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; simp [payloadBipartColor, hp, heapDepth_zero]
      · injection h with h; subst h
        simp only [payloadBipartColor, ne_eq]
        have hdp := heapDepth_parent (p := p.val) (by omega)
        intro heq
        have h1 : heapDepth p.val % 2 = 0 ↔ heapDepth ((p.val - 1) / 2) % 2 = 0 := by
          simpa using congrArg (· = true) heq
        omega

/-- `payloadTransferGraph` is bipartite, witnessed by `payloadBipartColor`. -/
theorem payloadTransferGraph_bipartite {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r) :
    ∀ x z : PayloadTransferVertex S L P r y,
      (payloadTransferGraph G L P r y hL hP hr).Adj x z →
      payloadBipartColor x ≠ payloadBipartColor z := by
  intro x z h
  rcases h with h | h | h | h
  · exact payloadBipartColor_skelParent hr h
  · exact (payloadBipartColor_skelParent hr h).symm
  · cases x <;> cases z <;> simp only [payloadCrossEdge] at h
    exact bipartColor_crossEdge G hL h
  · cases x <;> cases z <;> simp only [payloadCrossEdge] at h
    exact (bipartColor_crossEdge G hL h).symm

section PayloadAdjAndDegrees

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P r : ℕ) (y : Fin r → Bool)
  (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)

local notation "PG" => payloadTransferGraph G L P r y hL hP hr

lemma payload_adj_header_iff (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.base .header) z ↔
      z = .base (.headerLeafLink ⟨0, by omega⟩) ∨
      z = .base (.headerMasterLink ⟨0, by omega⟩) ∨
      z = .fork := by
  cases z with
  | base w =>
      rw [payloadAdj_base_base_iff]
      simp only [embedBase]
      rw [adj_header_iff]
      constructor
      · rintro (h | h | h)
        · left; exact congrArg PayloadTransferVertex.base
            (embedBase_injective (by simpa [embedBase] using h))
        · right; left; exact congrArg PayloadTransferVertex.base
            (embedBase_injective (by simpa [embedBase] using h))
        · exact (embedBase_ne_heap w _ h).elim
      · rintro (h | h | h)
        · injection h with hw; subst hw; exact Or.inl rfl
        · injection h with hw; subst hw; exact Or.inr (Or.inl rfl)
        · cases h
  | _ =>
      rw [payloadAdj_base_nonbase_iff G L P r y hL hP hr .header (by simp)]
      simp

lemma payload_degree_header :
    (PG).degree (.base .header) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y := .base (.headerLeafLink ⟨0, by omega⟩)
  let b : PayloadTransferVertex S L P r y := .base (.headerMasterLink ⟨0, by omega⟩)
  let c : PayloadTransferVertex S L P r y := .fork
  have hset : (PG).neighborFinset (.base .header) = {a, b, c} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, payload_adj_header_iff]
    simp [a, b, c]
  rw [hset, Finset.card_insert_of_notMem (by simp [a, b, c]),
      Finset.card_pair (by simp [b, c])]

lemma payload_adj_fork_iff (z : PayloadTransferVertex S L P r y) :
    (PG).Adj .fork z ↔
      z = .base .header ∨
      z = .forkTreeLink ⟨0, by omega⟩ ∨
      z = .forkHeapLink ⟨0, by omega⟩ := by
  constructor
  · rintro (h | h | h | h)
    · left; exact (Option.some.inj h).symm
    · cases z with
      | base _ => simp [payloadSkelParent] at h
      | fork => simp [payloadSkelParent] at h
      | forkTreeLink t =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht
          · right; left; congr 1; exact Fin.ext ht
          · simp at h
      | forkHeapLink t =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht
          · right; right; congr 1; exact Fin.ext ht
          · simp at h
      | payloadNode _ | payloadEdge _ _ _ | leafDirect _ | leafTail _ _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by simp [payloadSkelParent]))
    · exact Or.inr (Or.inl (by simp [payloadSkelParent]))

lemma payload_degree_fork : (PG).degree .fork = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y := .base .header
  let b : PayloadTransferVertex S L P r y := .forkTreeLink ⟨0, by omega⟩
  let c : PayloadTransferVertex S L P r y := .forkHeapLink ⟨0, by omega⟩
  have hset : (PG).neighborFinset .fork = {a, b, c} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_fork_iff]; simp [a, b, c]
  rw [hset, Finset.card_insert_of_notMem (by simp [a, b, c]),
      Finset.card_pair (by simp [b, c])]

lemma payload_adj_forkTreeLink_iff (t : Fin 21) (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.forkTreeLink t) z ↔
      z = (if _h : t.val = 0 then .fork else .forkTreeLink ⟨t.val - 1, by omega⟩) ∨
      z = (if h : t.val + 1 < 21 then .forkTreeLink ⟨t.val + 1, h⟩ else .payloadNode .root) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · right
      cases z with
      | base _ => simp [payloadSkelParent] at h
      | forkTreeLink t' =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h2
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val h2
            have hlt : t.val + 1 < 21 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | payloadNode u =>
          simp only [payloadSkelParent] at h
          split_ifs at h with hu
          · subst hu
            have h1 := Option.some.inj h
            injection h1 with h2
            have hval : 20 = t.val := by simpa using congrArg Fin.val h2
            have hnot : ¬ (t.val + 1 < 21) := by omega
            simp [hnot]
          · simp at h
      | fork | forkHeapLink _ | payloadEdge _ _ _ | leafDirect _ | leafTail _ _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with h
      · simp only [payloadSkelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]; simp
      · simp only [payloadSkelParent, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp; omega

lemma payload_degree_forkTreeLink (t : Fin 21) :
    (PG).degree (.forkTreeLink t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y :=
    if _h : t.val = 0 then .fork else .forkTreeLink ⟨t.val - 1, by omega⟩
  let b : PayloadTransferVertex S L P r y :=
    if h : t.val + 1 < 21 then .forkTreeLink ⟨t.val + 1, h⟩ else .payloadNode .root
  have hset : (PG).neighborFinset (.forkTreeLink t) = {a, b} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_forkTreeLink_iff]; simp [a, b]
  have hab : a ≠ b := by
    dsimp [a, b]; split_ifs with h1 h2 h3
    · simp
    · simp
    · intro heq; injection heq with hfin
      have := congrArg Fin.val hfin; dsimp at this; omega
    · simp
  rw [hset, Finset.card_pair hab]

lemma payload_adj_forkHeapLink_iff (t : Fin 23) (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.forkHeapLink t) z ↔
      z = (if _h : t.val = 0 then .fork else .forkHeapLink ⟨t.val - 1, by omega⟩) ∨
      z = (if h : t.val + 1 < 23 then .forkHeapLink ⟨t.val + 1, h⟩ else .heap ⟨0, by omega⟩) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · right
      cases z with
      | base _ => simp [payloadSkelParent] at h
      | forkHeapLink t' =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h2
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val h2
            have hlt : t.val + 1 < 23 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | heap p =>
          simp only [payloadSkelParent] at h
          split_ifs at h with hp
          · have h1 := Option.some.inj h
            injection h1 with h2
            have hval : 22 = t.val := by simpa using congrArg Fin.val h2
            have hnot : ¬ (t.val + 1 < 23) := by omega
            simp only [hnot, dite_false]
            congr 1; exact Fin.ext hp
          · simp at h
      | fork | forkTreeLink _ | payloadNode _ | payloadEdge _ _ _ | leafDirect _ | leafTail _ _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with h
      · simp only [payloadSkelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]; simp
      · simp only [payloadSkelParent, ↓reduceDIte]
        congr 2; apply Fin.ext; dsimp; omega

lemma payload_degree_forkHeapLink (t : Fin 23) :
    (PG).degree (.forkHeapLink t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y :=
    if _h : t.val = 0 then .fork else .forkHeapLink ⟨t.val - 1, by omega⟩
  let b : PayloadTransferVertex S L P r y :=
    if h : t.val + 1 < 23 then .forkHeapLink ⟨t.val + 1, h⟩ else .heap ⟨0, by omega⟩
  have hset : (PG).neighborFinset (.forkHeapLink t) = {a, b} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_forkHeapLink_iff]; simp [a, b]
  have hab : a ≠ b := by
    dsimp [a, b]; split_ifs with h1 h2 h3
    · simp
    · simp
    · intro heq; injection heq with hfin
      have := congrArg Fin.val hfin; dsimp at this; omega
    · simp
  rw [hset, Finset.card_pair hab]

lemma payload_adj_payloadEdge_iff (u : BinNode (payloadTree r)) (hu : u ≠ .root)
    (t : Fin (parentLinkLen u - 1)) (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.payloadEdge u hu t) z ↔
      z = (if _h : t.val = 0 then .payloadNode (u.parent hu)
           else .payloadEdge u hu ⟨t.val - 1, by omega⟩) ∨
      z = (if h : t.val + 1 < parentLinkLen u - 1 then .payloadEdge u hu ⟨t.val + 1, h⟩
           else .payloadNode u) := by
  have hge := parentLinkLen_ge_four u
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · right
      cases z with
      | base _ => simp [payloadSkelParent] at h
      | payloadEdge u' hu' t' =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hu_eq ht_eq
            subst hu_eq
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val (eq_of_heq ht_eq)
            have hlt : t.val + 1 < parentLinkLen u' - 1 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | payloadNode u' =>
          simp only [payloadSkelParent] at h
          split_ifs at h with hu'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hu_eq ht_eq
            subst hu_eq
            have hval : parentLinkLen u' - 2 = t.val := by
              simpa using congrArg Fin.val (eq_of_heq ht_eq)
            have hnot : ¬ (t.val + 1 < parentLinkLen u' - 1) := by omega
            simp [hnot]
      | fork | forkTreeLink _ | forkHeapLink _ | leafDirect _ | leafTail _ _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with h
      · simp only [payloadSkelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]; simp
      · simp only [payloadSkelParent, hu, dite_false]
        congr 2; apply Fin.ext; dsimp; omega

lemma payload_degree_payloadEdge (u : BinNode (payloadTree r)) (hu : u ≠ .root)
    (t : Fin (parentLinkLen u - 1)) :
    (PG).degree (.payloadEdge u hu t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y :=
    if _h : t.val = 0 then .payloadNode (u.parent hu) else .payloadEdge u hu ⟨t.val - 1, by omega⟩
  let b : PayloadTransferVertex S L P r y :=
    if h : t.val + 1 < parentLinkLen u - 1 then .payloadEdge u hu ⟨t.val + 1, h⟩
    else .payloadNode u
  have hset : (PG).neighborFinset (.payloadEdge u hu t) = {a, b} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_payloadEdge_iff]; simp [a, b]
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs with h1 h2 h3
    · simp
    · intro heq; injection heq with hpar
      have hdep := BinNode.depth_parent u hu
      rw [hpar] at hdep; omega
    · intro heq; injection heq with _ hfin
      have := congrArg Fin.val hfin; dsimp at this; omega
    · simp
  rw [hset, Finset.card_pair hab]

lemma payload_adj_payloadNode_iff (u : BinNode (payloadTree r))
    (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.payloadNode u) z ↔
      z = (if hu : u = .root then .forkTreeLink ⟨20, by omega⟩
           else .payloadEdge u hu ⟨parentLinkLen u - 2, by have := parentLinkLen_ge_four u; omega⟩) ∨
      (∃ hu : u.isLeaf = false,
        z = .payloadEdge (u.leftChild hu) (BinNode.leftChild_ne_root u hu)
              ⟨0, by have := parentLinkLen_ge_four (u.leftChild hu); omega⟩ ∨
        z = .payloadEdge (u.rightChild hu) (BinNode.rightChild_ne_root u hu)
              ⟨0, by have := parentLinkLen_ge_four (u.rightChild hu); omega⟩) ∨
      (∃ i : Fin r, payloadLeafNode r hr i = u ∧
        (z = .leafDirect i ∨ z = .leafTail i ⟨0, by have := tailLen_ge_two (y i); omega⟩)) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · cases z with
      | base _ => simp [payloadSkelParent] at h
      | payloadEdge w hw t =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht
          · have h1 := Option.some.inj h
            injection h1 with hpar
            obtain ⟨hu, hchild⟩ := (BinNode.parent_eq_iff w u hw).mp hpar
            right; left
            refine ⟨hu, ?_⟩
            rcases hchild with rfl | rfl
            · left; congr 1; exact Fin.ext ht
            · right; congr 1; exact Fin.ext ht
          · simp at h
      | leafDirect i =>
          simp only [payloadSkelParent, Option.some.injEq] at h
          injection h with hi
          right; right; exact ⟨i, hi, Or.inl rfl⟩
      | leafTail i t =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht
          · have h1 := Option.some.inj h
            injection h1 with hi
            right; right; exact ⟨i, hi, Or.inr (by congr 1; exact Fin.ext ht)⟩
          · simp at h
      | fork | forkTreeLink _ | forkHeapLink _ | payloadNode _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | ⟨hu, rfl | rfl⟩ | ⟨i, hi, rfl | rfl⟩)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left; simp [payloadSkelParent, BinNode.parent_leftChild]
    · right; left; simp [payloadSkelParent, BinNode.parent_rightChild]
    · right; left; simp [payloadSkelParent, hi]
    · right; left; simp [payloadSkelParent, hi]

lemma payload_degree_payloadNode (u : BinNode (payloadTree r)) :
    (PG).degree (.payloadNode u) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : PayloadTransferVertex S L P r y :=
    if hu : u = .root then .forkTreeLink ⟨20, by omega⟩
    else .payloadEdge u hu ⟨parentLinkLen u - 2, by have := parentLinkLen_ge_four u; omega⟩
  cases hleaf : u.isLeaf with
  | false =>
      let lc : PayloadTransferVertex S L P r y :=
        .payloadEdge (u.leftChild hleaf) (BinNode.leftChild_ne_root u hleaf)
          ⟨0, by have := parentLinkLen_ge_four (u.leftChild hleaf); omega⟩
      let rc : PayloadTransferVertex S L P r y :=
        .payloadEdge (u.rightChild hleaf) (BinNode.rightChild_ne_root u hleaf)
          ⟨0, by have := parentLinkLen_ge_four (u.rightChild hleaf); omega⟩
      have hset : (PG).neighborFinset (.payloadNode u) = {par, lc, rc} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, payload_adj_payloadNode_iff]
        constructor
        · rintro (rfl | ⟨_, rfl | rfl⟩ | ⟨i, hi, _⟩)
          · simp [par]
          · simp [lc]
          · simp [rc]
          · have := isLeaf_payloadLeafNode r hr i
            rw [hi, hleaf] at this; contradiction
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hleaf, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨hleaf, Or.inr rfl⟩)
      have hne_pl : par ≠ lc := by
        dsimp [par, lc]
        split_ifs with hu
        · simp
        · intro heq; injection heq with h1
          have hdep := BinNode.depth_parent (u.leftChild hleaf) (BinNode.leftChild_ne_root u hleaf)
          rw [BinNode.parent_leftChild] at hdep
          rw [← h1] at hdep; omega
      have hne_pr : par ≠ rc := by
        dsimp [par, rc]
        split_ifs with hu
        · simp
        · intro heq; injection heq with h1
          have hdep := BinNode.depth_parent (u.rightChild hleaf) (BinNode.rightChild_ne_root u hleaf)
          rw [BinNode.parent_rightChild] at hdep
          rw [← h1] at hdep; omega
      have hne_lr : lc ≠ rc := by
        intro heq; injection heq with h1
        exact BinNode.leftChild_ne_rightChild u hleaf h1
      rw [hset, Finset.card_insert_of_notMem (by simp [hne_pl, hne_pr]),
          Finset.card_pair hne_lr]
  | true =>
      obtain ⟨i, hi, huniq⟩ := existsUnique_payloadLeafNode_of_isLeaf r hr u hleaf
      let a : PayloadTransferVertex S L P r y := .leafDirect i
      let b : PayloadTransferVertex S L P r y :=
        .leafTail i ⟨0, by have := tailLen_ge_two (y i); omega⟩
      have hset : (PG).neighborFinset (.payloadNode u) = {par, a, b} := by
        ext z
        rw [SimpleGraph.mem_neighborFinset, payload_adj_payloadNode_iff]
        constructor
        · rintro (rfl | ⟨hu, _⟩ | ⟨i', hi', rfl | rfl⟩)
          · simp [par]
          · rw [hleaf] at hu; contradiction
          · rw [huniq i' hi']; simp [a]
          · rw [huniq i' hi']; simp [b]
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩)
          · exact Or.inr (Or.inr ⟨i, hi, Or.inr rfl⟩)
      have hne_pa : par ≠ a := by dsimp [par, a]; split_ifs <;> simp
      have hne_pb : par ≠ b := by dsimp [par, b]; split_ifs <;> simp
      have hne_ab : a ≠ b := by simp [a, b]
      rw [hset, Finset.card_insert_of_notMem (by simp [hne_pa, hne_pb]),
          Finset.card_pair hne_ab]

lemma payload_adj_leafDirect_iff (i : Fin r) (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.leafDirect i) z ↔ z = .payloadNode (payloadLeafNode r hr i) := by
  constructor
  · rintro (h | h | h | h)
    · exact (Option.some.inj h).symm
    · cases z with
      | base _ => simp [payloadSkelParent] at h
      | _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro rfl; exact Or.inl rfl

lemma payload_degree_leafDirect (i : Fin r) :
    (PG).degree (.leafDirect i) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (PG).neighborFinset (.leafDirect i) = {.payloadNode (payloadLeafNode r hr i)} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_leafDirect_iff]; simp
  rw [hset, Finset.card_singleton]

lemma payload_adj_leafTail_iff (i : Fin r) (t : Fin (tailLen (y i)))
    (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.leafTail i t) z ↔
      z = (if _h : t.val = 0 then .payloadNode (payloadLeafNode r hr i)
           else .leafTail i ⟨t.val - 1, by omega⟩) ∨
      (∃ hlt : t.val + 1 < tailLen (y i), z = .leafTail i ⟨t.val + 1, hlt⟩) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · right
      cases z with
      | base _ => simp [payloadSkelParent] at h
      | leafTail i' t' =>
          simp only [payloadSkelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hi_eq ht_eq
            subst hi_eq
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val (eq_of_heq ht_eq)
            exact ⟨by omega, by congr 1; apply Fin.ext; dsimp; omega⟩
      | fork | forkTreeLink _ | forkHeapLink _ | payloadNode _ | payloadEdge _ _ _
      | leafDirect _ | heap _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | ⟨hlt, rfl⟩)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left
      simp only [payloadSkelParent]
      have h0 : ¬ (t.val + 1 = 0) := by omega
      simp only [h0, dite_false]; simp

lemma payload_degree_leafTail_interior (i : Fin r) (t : Fin (tailLen (y i)))
    (ht : t.val + 1 < tailLen (y i)) :
    (PG).degree (.leafTail i t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : PayloadTransferVertex S L P r y :=
    if _h : t.val = 0 then .payloadNode (payloadLeafNode r hr i)
    else .leafTail i ⟨t.val - 1, by omega⟩
  let b : PayloadTransferVertex S L P r y := .leafTail i ⟨t.val + 1, ht⟩
  have hset : (PG).neighborFinset (.leafTail i t) = {a, b} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_leafTail_iff]
    constructor
    · rintro (rfl | ⟨_, rfl⟩)
      · simp [a]
      · simp [b]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨ht, rfl⟩
  have hab : a ≠ b := by
    dsimp [a, b]; split_ifs with h0
    · simp
    · intro heq; injection heq with _ hfin
      have := congrArg Fin.val hfin; dsimp at this; omega
  rw [hset, Finset.card_pair hab]

lemma payload_degree_leafTail_tip (i : Fin r) (t : Fin (tailLen (y i)))
    (ht : t.val + 1 = tailLen (y i)) :
    (PG).degree (.leafTail i t) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hge := tailLen_ge_two (y i)
  have ht0 : t.val ≠ 0 := by omega
  let a : PayloadTransferVertex S L P r y := .leafTail i ⟨t.val - 1, by omega⟩
  have hset : (PG).neighborFinset (.leafTail i t) = {a} := by
    ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_leafTail_iff]
    constructor
    · rintro (rfl | ⟨hlt, _⟩)
      · simp [a, ht0]
      · omega
    · intro hz
      simp only [Finset.mem_singleton] at hz
      subst hz; left; simp [a, ht0]
  rw [hset, Finset.card_singleton]

lemma payload_adj_heap_iff (p : Fin P) (z : PayloadTransferVertex S L P r y) :
    (PG).Adj (.heap p) z ↔
      z = (if _h : p.val = 0 then .forkHeapLink ⟨22, by omega⟩
           else .heap ⟨(p.val - 1) / 2, by omega⟩) ∨
      (∃ h1 : 2 * p.val + 1 < P, z = .heap ⟨2 * p.val + 1, h1⟩) ∨
      (∃ h2 : 2 * p.val + 2 < P, z = .heap ⟨2 * p.val + 2, h2⟩) := by
  constructor
  · rintro (h | h | h | h)
    · left; simp only [payloadSkelParent] at h
      split_ifs at h with ht
      · simp only [ht, dite_true]; exact (Option.some.inj h).symm
      · simp only [ht, dite_false]; exact (Option.some.inj h).symm
    · cases z with
      | base _ => simp [payloadSkelParent] at h
      | heap q =>
          simp only [payloadSkelParent] at h
          split_ifs at h with hq
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h2
            have hval : (q.val - 1) / 2 = p.val := by simpa using congrArg Fin.val h2
            have hcases : q.val = 2 * p.val + 1 ∨ q.val = 2 * p.val + 2 := by omega
            rcases hcases with hq1 | hq2
            · right; left; exact ⟨by omega, by congr 1; exact Fin.ext hq1⟩
            · right; right; exact ⟨by omega, by congr 1; exact Fin.ext hq2⟩
      | fork | forkTreeLink _ | forkHeapLink _ | payloadNode _ | payloadEdge _ _ _
      | leafDirect _ | leafTail _ _ =>
          simp only [payloadSkelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [payloadCrossEdge] at h
    · cases z <;> simp [payloadCrossEdge] at h
  · rintro (rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · left; simp only [payloadSkelParent]; split_ifs <;> rfl
    · right; left
      simp only [payloadSkelParent]
      have h0 : ¬ (2 * p.val + 1 = 0) := by omega
      simp only [h0, dite_false]
      congr 2; apply Fin.ext; dsimp; omega
    · right; left
      simp only [payloadSkelParent]
      have h0 : ¬ (2 * p.val + 2 = 0) := by omega
      simp only [h0, dite_false]
      congr 2; apply Fin.ext; dsimp; omega

lemma payload_degree_heap_eq (p : Fin P) :
    (PG).degree (.heap p) =
      1 + (if 2 * p.val + 1 < P then 1 else 0) + (if 2 * p.val + 2 < P then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : PayloadTransferVertex S L P r y :=
    if _h : p.val = 0 then .forkHeapLink ⟨22, by omega⟩
    else .heap ⟨(p.val - 1) / 2, by omega⟩
  by_cases h1 : 2 * p.val + 1 < P
  · by_cases h2 : 2 * p.val + 2 < P
    · let c1 : PayloadTransferVertex S L P r y := .heap ⟨2 * p.val + 1, h1⟩
      let c2 : PayloadTransferVertex S L P r y := .heap ⟨2 * p.val + 2, h2⟩
      have hset : (PG).neighborFinset (.heap p) = {par, c1, c2} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_heap_iff]
        constructor
        · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> simp [par, c1, c2]
        · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1, rfl⟩)
          · exact Or.inr (Or.inr ⟨h2, rfl⟩)
      have hne1 : par ≠ c1 := by
        dsimp [par, c1]; split_ifs
        · simp
        · intro h; injection h with hfin; have := congrArg Fin.val hfin; dsimp at this; omega
      have hne2 : par ≠ c2 := by
        dsimp [par, c2]; split_ifs
        · simp
        · intro h; injection h with hfin; have := congrArg Fin.val hfin; dsimp at this; omega
      have hne12 : c1 ≠ c2 := by
        intro h; injection h with hfin; have := congrArg Fin.val hfin; dsimp at this; omega
      rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_pair hne12]
      simp [h1, h2]
    · let c1 : PayloadTransferVertex S L P r y := .heap ⟨2 * p.val + 1, h1⟩
      have hset : (PG).neighborFinset (.heap p) = {par, c1} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_heap_iff]
        constructor
        · rintro (rfl | ⟨_, rfl⟩ | ⟨h2', _⟩)
          · simp [par]
          · simp [c1]
          · exact (h2 h2').elim
        · intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      have hne1 : par ≠ c1 := by
        dsimp [par, c1]; split_ifs
        · simp
        · intro h; injection h with hfin; have := congrArg Fin.val hfin; dsimp at this; omega
      rw [hset, Finset.card_pair hne1]
      simp [h1, h2]
  · have h2 : ¬ (2 * p.val + 2 < P) := by omega
    have hset : (PG).neighborFinset (.heap p) = {par} := by
      ext z; rw [SimpleGraph.mem_neighborFinset, payload_adj_heap_iff]
      constructor
      · rintro (rfl | ⟨h1', _⟩ | ⟨h2', _⟩)
        · simp [par]
        · exact (h1 h1').elim
        · exact (h2 h2').elim
      · intro hz; simp only [Finset.mem_singleton] at hz; subst hz; exact Or.inl rfl
    rw [hset, Finset.card_singleton]
    simp [h1, h2]

lemma payload_degree_heap_le_three (p : Fin P) :
    (PG).degree (.heap p) ≤ 3 := by
  rw [payload_degree_heap_eq]
  split_ifs <;> omega

lemma payload_degree_heap_zero :
    (PG).degree (.heap ⟨0, by omega⟩) = 3 := by
  rw [payload_degree_heap_eq]
  have h1 : 2 * 0 + 1 < P := by omega
  have h2 : 2 * 0 + 2 < P := by omega
  simp [h1, h2]

lemma payload_degree_heap_eq_two_iff (p : Fin P) :
    (PG).degree (.heap p) = 2 ↔ 2 * p.val + 2 = P := by
  rw [payload_degree_heap_eq]
  split_ifs <;> omega

/-- Every vertex of `payloadTransferGraph` has degree at most `3`. -/
theorem payloadTransferGraph_degree_le_three :
    ∀ x : PayloadTransferVertex S L P r y, (PG).degree x ≤ 3 := by
  intro x
  cases x with
  | base v =>
      by_cases hv : v = .header
      · subst hv; rw [payload_degree_header]
      · rw [payloadDegree_base_of_ne_header G L P r y hL hP hr hv]
        exact transferGraph_degree_le_three G L 3 hL (by omega) (embedBase v)
  | fork => rw [payload_degree_fork]
  | forkTreeLink t => rw [payload_degree_forkTreeLink]; omega
  | forkHeapLink t => rw [payload_degree_forkHeapLink]; omega
  | payloadNode u => rw [payload_degree_payloadNode]
  | payloadEdge u hu t => rw [payload_degree_payloadEdge]; omega
  | leafDirect i => rw [payload_degree_leafDirect]; omega
  | leafTail i t =>
      by_cases hlt : t.val + 1 < tailLen (y i)
      · rw [payload_degree_leafTail_interior G L P r y hL hP hr i t hlt]; omega
      · rw [payload_degree_leafTail_tip G L P r y hL hP hr i t (by omega)]; omega
  | heap p => exact payload_degree_heap_le_three G L P r y hL hP hr p

/-! ### Connectivity -/

lemma payload_reachable_skel_root :
    ∀ x : PayloadTransferVertex S L P r y,
      (PG).Reachable x (.base .header) ∨
      ∃ j v, (PG).Reachable x (.base (.tripleCenter j v)) := by
  intro x
  induction hd : payloadSkelDepth hr x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
      cases hpar : payloadSkelParent hr x with
      | none =>
          cases x with
          | base v =>
              simp only [payloadSkelParent, Option.map_eq_none_iff] at hpar
              cases v with
              | header => exact Or.inl (SimpleGraph.Reachable.refl _)
              | tripleCenter j v => exact Or.inr ⟨j, v, SimpleGraph.Reachable.refl _⟩
              | heap p => exact p.elim0
              | headerLeaf => simp [skelParent] at hpar
              | headerLeafLink _ => simp [skelParent] at hpar; split_ifs at hpar
              | headerMasterLink _ => simp [skelParent] at hpar; split_ifs at hpar
              | masterNode _ => simp [skelParent] at hpar; split_ifs at hpar
              | masterEdge _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
              | anchorFiller _ _ => simp [skelParent] at hpar
              | bitLink _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
              | portNode _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
              | portEdge _ _ _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
              | bitLeaf _ _ _ _ => simp [skelParent] at hpar
              | arm _ _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | fork | leafDirect _ => simp [payloadSkelParent] at hpar
          | forkTreeLink _ | forkHeapLink _ | payloadNode _ | payloadEdge _ _ _
          | leafTail _ _ | heap _ =>
              simp [payloadSkelParent] at hpar; split_ifs at hpar
      | some z =>
          have hlt : payloadSkelDepth hr z < d := hd ▸ payloadSkelDepth_parent_lt hr hpar
          have hadj : (PG).Adj x z := Or.inl hpar
          rcases ih (payloadSkelDepth hr z) hlt z rfl with hz | ⟨j, v, hz⟩
          · exact Or.inl (hadj.reachable.trans hz)
          · exact Or.inr ⟨j, v, hadj.reachable.trans hz⟩

lemma payload_portNode_reachable_header (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) :
    (PG).Reachable (.base (.portNode i u p)) (.base .header) := by
  suffices h : ∀ (v : TransferVertex S L 0),
      (∀ j w, v ≠ .tripleCenter j w) →
      (∀ j w r₀ t, v ≠ .arm j w r₀ t) →
      (PG).Reachable (.base v) (.base .header) by
    exact h (.portNode i u p) (by simp) (by simp)
  intro v
  induction hd : skelDepth v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
      intro hnt hna
      cases hpar : skelParent v with
      | none =>
          cases v with
          | header => exact SimpleGraph.Reachable.refl _
          | tripleCenter j w => exact (hnt j w rfl).elim
          | heap p => exact p.elim0
          | headerLeaf => simp [skelParent] at hpar
          | headerLeafLink _ => simp [skelParent] at hpar; split_ifs at hpar
          | headerMasterLink _ => simp [skelParent] at hpar; split_ifs at hpar
          | masterNode _ => simp [skelParent] at hpar; split_ifs at hpar
          | masterEdge _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | anchorFiller _ _ => simp [skelParent] at hpar
          | bitLink _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | portNode _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | portEdge _ _ _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | bitLeaf _ _ _ _ => simp [skelParent] at hpar
          | arm j w r₀ t => exact (hna j w r₀ t rfl).elim
      | some w =>
          have hlt : skelDepth w < d := hd ▸ skelDepth_parent_lt hpar
          have hadj : (PG).Adj (.base v) (.base w) := Or.inl (by simp [payloadSkelParent, hpar])
          have hwnt : ∀ j w', w ≠ .tripleCenter j w' := by
            intro j w' hw; subst hw
            cases v with
            | heap p => exact p.elim0
            | arm j w r₀ t => exact hna j w r₀ t rfl
            | _ =>
                simp only [skelParent] at hpar
                try split_ifs at hpar
                all_goals simp at hpar
          have hwna : ∀ j w' r₀ t, w ≠ .arm j w' r₀ t := by
            intro j w' r₀ t hw; subst hw
            cases v with
            | heap p => exact p.elim0
            | arm j w r₀ t => exact hna j w r₀ t rfl
            | _ =>
                simp only [skelParent] at hpar
                try split_ifs at hpar
                all_goals simp at hpar
          exact hadj.reachable.trans (ih (skelDepth w) hlt w rfl hwnt hwna)

lemma payload_tripleCenter_reachable_header (j : S.TripleClass) (v : Fin 4) :
    (PG).Reachable (.base (.tripleCenter j v)) (.base .header) := by
  have hL2 := L_sub_one_ge_two hL
  obtain ⟨u, hu, _⟩ := G.existsUnique_bit0_adj j v
  have harm : ∀ k (hk : k < L - 1),
      (PG).Reachable (.base (.tripleCenter j v)) (.base (.arm j v 0 ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hadj : (PG).Adj (.base (.tripleCenter j v)) (.base (.arm j v 0 ⟨0, hk⟩)) :=
          Or.inr (Or.inl (by simp [payloadSkelParent, skelParent]))
        exact hadj.reachable
    | succ k ih =>
        intro hk
        have hadj : (PG).Adj (.base (.arm j v 0 ⟨k, by omega⟩))
            (.base (.arm j v 0 ⟨k + 1, hk⟩)) :=
          Or.inr (Or.inl (by simp [payloadSkelParent, skelParent]))
        exact (ih (by omega)).trans hadj.reachable
  have htip := harm (L - 2) (by omega)
  have hcross : (PG).Adj (.base (.arm j v 0 ⟨L - 2, by omega⟩))
      (.base (TransferVertex.port S L 0 (S.incBits j 0) u j (S.incTriples_mem_of_incBits j 0))) :=
    Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, rfl, rfl, hu⟩))
  exact (htip.trans hcross.reachable).trans
    (payload_portNode_reachable_header G L P r y hL hP hr (S.incBits j 0) u _)

/-- `payloadTransferGraph` is connected. -/
theorem payloadTransferGraph_connected : (PG).Connected := by
  refine SimpleGraph.Connected.mk fun x z => ?_
  have hreach : ∀ a : PayloadTransferVertex S L P r y, (PG).Reachable a (.base .header) := by
    intro a
    rcases payload_reachable_skel_root G L P r y hL hP hr a with ha | ⟨j, v, ha⟩
    · exact ha
    · exact ha.trans (payload_tripleCenter_reachable_header G L P r y hL hP hr j v)
  exact (hreach x).trans (hreach z).symm

/-! ### Girth Lower Bound (`girth ≥ 2 * L`) -/

/-- No cycle in `payloadTransferGraph` can contain a non-base vertex (since the
non-base subgraph is a tree attached to `.base .header` via a single bridge). -/
lemma cycle_all_base {v₀ : PayloadTransferVertex S L P r y}
    (p : (PG).Walk v₀ v₀) (hp : p.IsCycle) :
    ∀ w ∈ p.support, ∃ u : TransferVertex S L 0, w = .base u := by
  by_contra hnot
  push Not at hnot
  let S_nb : Finset (PayloadTransferVertex S L P r y) :=
    p.support.toFinset.filter (fun w => ∀ u : TransferVertex S L 0, w ≠ .base u)
  have hne : S_nb.Nonempty := by
    obtain ⟨w, hw_mem, hw_nb⟩ := hnot
    exact ⟨w, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw_mem, hw_nb⟩⟩
  obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image S_nb (payloadSkelDepth hr) hne
  have hm_mem : m ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp hm_fin).1
  have hm_nb : ∀ u : TransferVertex S L 0, m ≠ .base u := (Finset.mem_filter.mp hm_fin).2
  let q := p.rotate m hm_mem
  have hq : q.IsCycle := hp.rotate hm_mem
  have hq_len : 3 ≤ q.length := hq.three_le_length
  have hq_sub : ∀ z, z ∈ q.support → z ∈ p.support := fun z hz =>
    (SimpleGraph.Walk.mem_support_rotate_iff p m hm_mem).mp hz
  let w₁ := q.getVert 1
  let w₂ := q.reverse.getVert 1
  have hmw₁ : (PG).Adj m w₁ := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (by omega : 0 < q.length)
  have hmw₂ : (PG).Adj m w₂ := by
    have hqrev_len : 0 < q.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
    have h0 := SimpleGraph.Walk.adj_getVert_succ q.reverse hqrev_len
    rwa [SimpleGraph.Walk.getVert_zero] at h0
  have hw₁_mem : w₁ ∈ p.support := hq_sub w₁ (SimpleGraph.Walk.getVert_mem_support q 1)
  have hw₂_mem : w₂ ∈ p.support := by
    have : w₂ ∈ q.reverse.support := SimpleGraph.Walk.getVert_mem_support q.reverse 1
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    exact hq_sub w₂ this
  have hw₁_ne_w₂ : w₁ ≠ w₂ := by
    have hrev1 : w₂ = q.getVert (q.length - 1) := SimpleGraph.Walk.getVert_reverse q 1
    rw [hrev1]
    intro heq
    have hnodup : q.support.tail.Nodup := hq.support_nodup
    have hlen_tail : q.support.tail.length = q.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have htail_get : ∀ i (hi : 0 < i) (hle : i ≤ q.length),
        q.getVert i = q.support.tail[i - 1]'(by omega) := by
      intro i hi hle
      rw [SimpleGraph.Walk.getVert_eq_support_getElem q hle, List.getElem_tail]
      congr 1; omega
    have h1 : w₁ = q.support.tail[0]'(by omega) := htail_get 1 (by omega) (by omega)
    have h2 : q.getVert (q.length - 1) = q.support.tail[q.length - 2]'(by omega) :=
      htail_get (q.length - 1) (by omega) (by omega)
    have hEqIdx : q.support.tail[0]'(by omega) = q.support.tail[q.length - 2]'(by omega) := by
      rw [← h1, ← h2, heq]
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨q.length - 2, by omega⟩) hEqIdx
    have : (0 : ℕ) = q.length - 2 := congrArg Fin.val hidx
    omega
  have hpar_of_adj : ∀ w, w ∈ p.support → (PG).Adj m w → payloadSkelParent hr m = some w := by
    intro w hw_mem hadj
    rcases hadj with h | h | h | h
    · exact h
    · exfalso
      have hw_nb : ∀ u : TransferVertex S L 0, w ≠ .base u := by
        intro u hw; subst hw
        simp only [payloadSkelParent, Option.map_eq_some_iff] at h
        obtain ⟨v, _, hv⟩ := h
        exact hm_nb v hv.symm
      have hlt := payloadSkelDepth_parent_lt hr h
      have hle := hmax w (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw_mem, hw_nb⟩)
      omega
    · cases m with
      | base u => exact (hm_nb u rfl).elim
      | _ => simp [payloadCrossEdge] at h
    · cases m with
      | base u => exact (hm_nb u rfl).elim
      | _ => cases w <;> simp [payloadCrossEdge] at h
  have hpar₁ := hpar_of_adj w₁ hw₁_mem hmw₁
  have hpar₂ := hpar_of_adj w₂ hw₂_mem hmw₂
  rw [hpar₁] at hpar₂
  exact hw₁_ne_w₂ (Option.some.inj hpar₂)

/-- Projection from `PayloadTransferVertex` to `TransferVertex S L 3` (faithful on `.base`). -/
def projBase {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool} :
    PayloadTransferVertex S L P r y → TransferVertex S L 3
  | .base u => embedBase u
  | _ => .header

lemma projBase_base {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (u : TransferVertex S L 0) :
    projBase (P := P) (r := r) (y := y) (.base u) = embedBase u := rfl

private lemma map_dropLast {α β : Type*} (f : α → β) :
    ∀ l : List α, l.dropLast.map f = (l.map f).dropLast
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by simp [List.dropLast, map_dropLast f (b :: t)]

/-- Lift a walk in `PG` whose support lies in `.base` to a walk in `transferGraph G L 3`. -/
def liftBaseWalk {a b : PayloadTransferVertex S L P r y} (q : (PG).Walk a b)
    (hq : ∀ w ∈ q.support, ∃ u : TransferVertex S L 0, w = .base u) :
    (transferGraph G L 3 hL (by omega)).Walk (projBase a) (projBase b) :=
  match q with
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ a c _ hadj rest =>
      have ha : ∃ u, a = PayloadTransferVertex.base u := hq a (by simp)
      have hc : ∃ u, c = PayloadTransferVertex.base u := hq c (by simp)
      have hadj' : (transferGraph G L 3 hL (by omega)).Adj (projBase a) (projBase c) := by
        obtain ⟨u₁, hu₁⟩ := ha
        obtain ⟨u₂, hu₂⟩ := hc
        subst hu₁; subst hu₂
        exact (payloadAdj_base_base_iff G L P r y hL hP hr u₁ u₂).mp hadj
      SimpleGraph.Walk.cons hadj'
        (liftBaseWalk rest (fun w hw => hq w (by simp [hw])))

lemma liftBaseWalk_length {a b : PayloadTransferVertex S L P r y} (q : (PG).Walk a b)
    (hq : ∀ w ∈ q.support, ∃ u : TransferVertex S L 0, w = .base u) :
    (liftBaseWalk G L P r y hL hP hr q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [liftBaseWalk, ih]

lemma liftBaseWalk_support {a b : PayloadTransferVertex S L P r y} (q : (PG).Walk a b)
    (hq : ∀ w ∈ q.support, ∃ u : TransferVertex S L 0, w = .base u) :
    (liftBaseWalk G L P r y hL hP hr q hq).support = q.support.map projBase := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [liftBaseWalk, ih]

lemma liftBaseWalk_edges {a b : PayloadTransferVertex S L P r y} (q : (PG).Walk a b)
    (hq : ∀ w ∈ q.support, ∃ u : TransferVertex S L 0, w = .base u) :
    (liftBaseWalk G L P r y hL hP hr q hq).edges = q.edges.map (Sym2.map projBase) := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [liftBaseWalk, ih]

/-- Every cycle in `payloadTransferGraph` has length at least `2 * L`. -/
theorem payloadTransferGraph_girth_ge {v₀ : PayloadTransferVertex S L P r y}
    (p : (PG).Walk v₀ v₀) (hp : p.IsCycle) :
    2 * L ≤ p.length := by
  have hall := cycle_all_base G L P r y hL hP hr p hp
  have hproj_inj : ∀ {a b}, a ∈ p.support → b ∈ p.support → projBase a = projBase b → a = b := by
    intro a b ha hb heq
    obtain ⟨u₁, rfl⟩ := hall a ha
    obtain ⟨u₂, rfl⟩ := hall b hb
    exact congrArg PayloadTransferVertex.base (embedBase_injective heq)
  let p' := liftBaseWalk G L P r y hL hP hr p hall
  have hp'_cycle : p'.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [liftBaseWalk_edges G L P r y hL hP hr p hall]
      refine List.Nodup.map_on ?_ hp.isTrail.edges_nodup
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      have hx₁ : x₁ ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he₁
      have hy₁ : y₁ ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p he₁
      have hx₂ : x₂ ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he₂
      have hy₂ : y₂ ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p he₂
      change s(projBase x₁, projBase y₁) = s(projBase x₂, projBase y₂) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hproj_inj hx₁ hx₂ h1, hproj_inj hy₁ hy₂ h2]
      · rw [hproj_inj hx₁ hy₂ h1, hproj_inj hy₁ hx₂ h2, Sym2.eq_swap]
    · intro hnil
      have hlen : p'.length = p.length := liftBaseWalk_length G L P r y hL hP hr p hall
      have h3 := hp.three_le_length
      have h0 : p'.length = 0 := hnil ▸ rfl
      omega
    · rw [liftBaseWalk_support G L P r y hL hP hr p hall, ← List.map_tail]
      refine List.Nodup.map_on ?_ hp.support_nodup
      intro a ha b hb heq
      exact hproj_inj (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) heq
  have hge := transferGraph_girth_ge G L 3 hL (by omega) p' hp'_cycle
  rwa [liftBaseWalk_length G L P r y hL hP hr p hall] at hge

end PayloadAdjAndDegrees

/-! ### Section 5: Deg2Path Transfer, Payload Chains, and Header Recognition -/

section PayloadDeg2Paths

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P r : ℕ) (y : Fin r → Bool)
  (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)

local notation "PG" => payloadTransferGraph G L P r y hL hP hr
local notation "T3" => transferGraph G L 3 hL (by omega)

/-- Partial inverse of `embedBase`, sending non-heap `TransferVertex S L 3` to `.base`. -/
def unembedBase {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool} :
    TransferVertex S L 3 → PayloadTransferVertex S L P r y
  | .header => .base .header
  | .headerLeaf => .base .headerLeaf
  | .headerLeafLink t => .base (.headerLeafLink t)
  | .headerMasterLink t => .base (.headerMasterLink t)
  | .heap _ => .fork
  | .masterNode u => .base (.masterNode u)
  | .masterEdge u hu t => .base (.masterEdge u hu t)
  | .anchorFiller i h1 => .base (.anchorFiller i h1)
  | .bitLink i u t => .base (.bitLink i u t)
  | .portNode i u p => .base (.portNode i u p)
  | .portEdge i u p hp t => .base (.portEdge i u p hp t)
  | .bitLeaf i u h0 b => .base (.bitLeaf i u h0 b)
  | .tripleCenter j v => .base (.tripleCenter j v)
  | .arm j v r₀ t => .base (.arm j v r₀ t)

lemma unembedBase_embedBase {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}
    (u : TransferVertex S L 0) :
    unembedBase (P := P) (r := r) (y := y) (embedBase u) = .base u := by
  cases u with | heap p => exact p.elim0 | _ => rfl

/-- Pull back a walk in `transferGraph G L 3` avoiding `.heap` to `PG`. -/
def pullBaseWalk {a b : TransferVertex S L 3} (q' : (T3).Walk a b)
    (hq' : ∀ v ∈ q'.support, ∃ u : TransferVertex S L 0, v = embedBase u) :
    (PG).Walk (unembedBase a) (unembedBase b) :=
  match q' with
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ a c _ hadj rest =>
      have ha : ∃ u, a = embedBase u := hq' a (by simp)
      have hc : ∃ u, c = embedBase u := hq' c (by simp)
      have hadj' : (PG).Adj (unembedBase a) (unembedBase c) := by
        obtain ⟨u₁, hu₁⟩ := ha
        obtain ⟨u₂, hu₂⟩ := hc
        subst hu₁; subst hu₂
        rw [unembedBase_embedBase, unembedBase_embedBase, payloadAdj_base_base_iff]
        exact hadj
      SimpleGraph.Walk.cons hadj'
        (pullBaseWalk rest (fun v hv => hq' v (by simp [hv])))

lemma pullBaseWalk_length {a b : TransferVertex S L 3} (q' : (T3).Walk a b)
    (hq' : ∀ v ∈ q'.support, ∃ u : TransferVertex S L 0, v = embedBase u) :
    (pullBaseWalk G L P r y hL hP hr q' hq').length = q'.length := by
  induction q' with
  | nil => rfl
  | cons _ _ ih => simp [pullBaseWalk, ih]

lemma pullBaseWalk_support {a b : TransferVertex S L 3} (q' : (T3).Walk a b)
    (hq' : ∀ v ∈ q'.support, ∃ u : TransferVertex S L 0, v = embedBase u) :
    (pullBaseWalk G L P r y hL hP hr q' hq').support = q'.support.map unembedBase := by
  induction q' with
  | nil => rfl
  | cons _ _ ih => simp [pullBaseWalk, ih]

/-- Every `Deg2Path` in `PG` starting at a non-header `.base x` stays entirely inside `.base`
and corresponds bijectively to a `Deg2Path` in `transferGraph G L 3`. -/
lemma deg2Path_base_iff (x : TransferVertex S L 0) (hx : x ≠ .header)
    {z : PayloadTransferVertex S L P r y} {t : ℕ} :
    Deg2Path (PG) t (.base x) z ↔
      ∃ w : TransferVertex S L 0, z = .base w ∧
        Deg2Path (T3) t (embedBase x) (embedBase w) := by
  constructor
  · rintro ⟨p, hp, hplen, hpdeg⟩
    have hall_base : ∀ k (hk : k ≤ p.length), ∃ u : TransferVertex S L 0, p.getVert k = .base u := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hk
          cases k with
          | zero => exact ⟨x, SimpleGraph.Walk.getVert_zero p⟩
          | succ k' =>
              obtain ⟨u, hu⟩ := ih k' (by omega) (by omega)
              have hadj : (PG).Adj (p.getVert k') (p.getVert (k' + 1)) :=
                SimpleGraph.Walk.adj_getVert_succ p (by omega)
              rw [hu] at hadj
              cases hnext : p.getVert (k' + 1) with
              | base w => exact ⟨w, rfl⟩
              | _ =>
                  rw [hnext] at hadj
                  have hhf := (payloadAdj_base_nonbase_iff G L P r y hL hP hr u (by simp)).mp hadj
                  have hu_hdr : u = .header := hhf.1
                  subst hu_hdr
                  have hk'_pos : 0 < k' := by
                    by_contra h0
                    have hk0 : k' = 0 := by omega
                    subst hk0
                    rw [SimpleGraph.Walk.getVert_zero] at hu
                    exact hx (by injection hu)
                  have hmem := getVert_mem_support_tail_dropLast p hk'_pos (by omega)
                  have hdeg2 := hpdeg _ hmem
                  rw [hu, payload_degree_header] at hdeg2
                  omega
    obtain ⟨w, hw⟩ := hall_base p.length le_rfl
    rw [SimpleGraph.Walk.getVert_length] at hw
    subst hw
    refine ⟨w, rfl, ?_⟩
    have hall_supp : ∀ v ∈ p.support, ∃ u : TransferVertex S L 0, v = .base u := by
      intro v hv
      obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
      exact hall_base k hk
    let q : (T3).Walk (embedBase x) (embedBase w) :=
      (liftBaseWalk G L P r y hL hP hr p hall_supp).copy
        (projBase_base x) (projBase_base w)
    refine ⟨q, ?_, by
        dsimp only [q]
        rw [SimpleGraph.Walk.length_copy, liftBaseWalk_length, hplen], ?_⟩
    · refine SimpleGraph.Walk.IsPath.mk' ?_
      dsimp only [q]
      rw [SimpleGraph.Walk.support_copy, liftBaseWalk_support G L P r y hL hP hr p hall_supp]
      refine List.Nodup.map_on ?_ hp.support_nodup
      intro a ha b hb heq
      obtain ⟨u₁, rfl⟩ := hall_supp a ha
      obtain ⟨u₂, rfl⟩ := hall_supp b hb
      exact congrArg PayloadTransferVertex.base (embedBase_injective heq)
    · intro v hv
      dsimp only [q] at hv
      rw [SimpleGraph.Walk.support_copy, liftBaseWalk_support G L P r y hL hP hr p hall_supp,
          ← List.map_tail, ← map_dropLast, List.mem_map] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      have hdeg2 := hpdeg v₀ hv₀
      have hv₀_supp : v₀ ∈ p.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv₀)
      obtain ⟨u, rfl⟩ := hall_supp v₀ hv₀_supp
      have hu_ne : u ≠ .header := by
        intro hu; subst hu; rw [payload_degree_header] at hdeg2; omega
      change (T3).degree (embedBase u) = 2
      rw [← payloadDegree_base_of_ne_header G L P r y hL hP hr hu_ne]
      exact hdeg2
  · rintro ⟨w, rfl, q, hq, hqlen, hqdeg⟩
    have hall_nh : ∀ k (hk : k ≤ q.length), ∃ u : TransferVertex S L 0, q.getVert k = embedBase u := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hk
          cases k with
          | zero => exact ⟨x, SimpleGraph.Walk.getVert_zero q⟩
          | succ k' =>
              obtain ⟨u, hu⟩ := ih k' (by omega) (by omega)
              have hadj : (T3).Adj (q.getVert k') (q.getVert (k' + 1)) :=
                SimpleGraph.Walk.adj_getVert_succ q (by omega)
              rw [hu] at hadj
              by_cases hheap : ∀ p : Fin 3, q.getVert (k' + 1) ≠ .heap p
              · obtain ⟨u', hu'⟩ := exists_embedBase_of_ne_heap (q.getVert (k' + 1)) hheap
                exact ⟨u', hu'.symm⟩
              · push Not at hheap
                obtain ⟨p, hp⟩ := hheap
                rw [hp] at hadj
                have hadj' := (adj_heap_iff G L 3 hL (by omega) p (embedBase u)).mp hadj.symm
                have hu_hdr : u = .header := by
                  rcases hadj' with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
                  · split_ifs at h1
                    · exact embedBase_injective h1
                    · exact (embedBase_ne_heap u _ h1).elim
                  · exact (embedBase_ne_heap u _ h2).elim
                  · exact (embedBase_ne_heap u _ h3).elim
                subst hu_hdr
                have hk'_pos : 0 < k' := by
                  by_contra h0
                  have hk0 : k' = 0 := by omega
                  subst hk0
                  rw [SimpleGraph.Walk.getVert_zero] at hu
                  exact hx (embedBase_injective hu)
                have hmem := getVert_mem_support_tail_dropLast q hk'_pos (by omega)
                have hdeg2 := hqdeg _ hmem
                rw [hu] at hdeg2
                change (T3).degree .header = 2 at hdeg2
                rw [degree_header] at hdeg2
                omega
    have hall_supp : ∀ v ∈ q.support, ∃ u : TransferVertex S L 0, v = embedBase u := by
      intro v hv
      obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
      exact hall_nh k hk
    let p := (pullBaseWalk G L P r y hL hP hr q hall_supp).copy
      (unembedBase_embedBase x) (unembedBase_embedBase w)
    refine ⟨p, ?_, by simp [p, pullBaseWalk_length, hqlen], ?_⟩
    · refine SimpleGraph.Walk.IsPath.mk' ?_
      rw [SimpleGraph.Walk.support_copy, pullBaseWalk_support G L P r y hL hP hr q hall_supp]
      refine List.Nodup.map_on ?_ hq.support_nodup
      intro a ha b hb heq
      obtain ⟨u₁, rfl⟩ := hall_supp a ha
      obtain ⟨u₂, rfl⟩ := hall_supp b hb
      rw [unembedBase_embedBase, unembedBase_embedBase] at heq
      injection heq with hu
      rw [hu]
    · intro v hv
      rw [SimpleGraph.Walk.support_copy, pullBaseWalk_support G L P r y hL hP hr q hall_supp,
          ← List.map_tail, ← map_dropLast, List.mem_map] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      have hdeg2 := hqdeg v₀ hv₀
      have hv₀_supp : v₀ ∈ q.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv₀)
      obtain ⟨u, rfl⟩ := hall_supp v₀ hv₀_supp
      rw [unembedBase_embedBase]
      have hu_ne : u ≠ .header := by
        intro hu; subst hu
        change (T3).degree .header = 2 at hdeg2
        rw [degree_header] at hdeg2; omega
      rw [payloadDegree_base_of_ne_header G L P r y hL hP hr hu_ne]
      exact hdeg2

/-! #### Payload Concrete Chains -/

/-- Chain from `.fork` to `.payloadNode .root` of length `22`. -/
def forkTreeChain : Fin 23 → PayloadTransferVertex S L P r y := fun i =>
  if _h0 : i.val = 0 then .fork
  else if h22 : i.val < 22 then .forkTreeLink ⟨i.val - 1, by omega⟩
  else .payloadNode .root

lemma forkTreeChain_inj : Function.Injective (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y)) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [forkTreeChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with ht; have := congrArg Fin.val ht; dsimp at this; omega)

lemma forkTreeChain_adj : ∀ i : Fin 22,
    (PG).Adj (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y) i.castSucc)
      (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y) i.succ) := by
  intro ⟨i, hi⟩
  dsimp [forkTreeChain]
  split_ifs <;> try omega
  · rw [payload_adj_fork_iff]; right; left; congr 1; apply Fin.ext; dsimp; omega
  · rw [payload_adj_forkTreeLink_iff]; right
    have hlt : i - 1 + 1 < 21 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [payload_adj_forkTreeLink_iff]; right
    have hnot : ¬ (i - 1 + 1 < 21) := by omega
    simp [hnot]

lemma forkTreeChain_deg2 : ∀ i : Fin 23, 0 < i.val → i.val < 22 →
    (PG).degree (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi22
  dsimp at hi0 hi22
  rw [show forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y) ⟨i, hi⟩ =
      .forkTreeLink ⟨i - 1, by omega⟩ by
    dsimp [forkTreeChain]; simp [show ¬ (i = 0) by omega, hi22]]
  exact payload_degree_forkTreeLink G L P r y hL hP hr _

/-- Chain from `.fork` to `.heap 0` of length `24`. -/
def forkHeapChain : Fin 25 → PayloadTransferVertex S L P r y := fun i =>
  if _h0 : i.val = 0 then .fork
  else if h24 : i.val < 24 then .forkHeapLink ⟨i.val - 1, by omega⟩
  else .heap ⟨0, by omega⟩

lemma forkHeapChain_inj : Function.Injective (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP)) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [forkHeapChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with ht; have := congrArg Fin.val ht; dsimp at this; omega)

lemma forkHeapChain_adj : ∀ i : Fin 24,
    (PG).Adj (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP) i.castSucc)
      (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP) i.succ) := by
  intro ⟨i, hi⟩
  dsimp [forkHeapChain]
  split_ifs <;> try omega
  · rw [payload_adj_fork_iff]; right; right; congr 1; apply Fin.ext; dsimp; omega
  · rw [payload_adj_forkHeapLink_iff]; right
    have hlt : i - 1 + 1 < 23 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [payload_adj_forkHeapLink_iff]; right
    have hnot : ¬ (i - 1 + 1 < 23) := by omega
    simp [hnot]

lemma forkHeapChain_deg2 : ∀ i : Fin 25, 0 < i.val → i.val < 24 →
    (PG).degree (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi24
  dsimp at hi0 hi24
  rw [show forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP) ⟨i, hi⟩ =
      .forkHeapLink ⟨i - 1, by omega⟩ by
    dsimp [forkHeapChain]; simp [show ¬ (i = 0) by omega, hi24]]
  exact payload_degree_forkHeapLink G L P r y hL hP hr _

/-- Chain from `.payloadNode (u.parent hu)` to `.payloadNode u` of length `parentLinkLen u`. -/
def payloadEdgeChain (u : BinNode (payloadTree r)) (hu : u ≠ .root) :
    Fin (parentLinkLen u + 1) → PayloadTransferVertex S L P r y := fun i =>
  if _h0 : i.val = 0 then .payloadNode (u.parent hu)
  else if hlt : i.val < parentLinkLen u then .payloadEdge u hu ⟨i.val - 1, by omega⟩
  else .payloadNode u

lemma payloadEdgeChain_inj (u : BinNode (payloadTree r)) (hu : u ≠ .root) :
    Function.Injective (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hu) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [payloadEdgeChain] at h
  apply Fin.ext; dsimp
  split_ifs at h
  all_goals first
    | omega
    | cases h
    | (injection h with hpar; exfalso; have hdep := BinNode.depth_parent u hu; rw [hpar] at hdep; omega)
    | (injection h with hpar; exfalso; have hdep := BinNode.depth_parent u hu; rw [← hpar] at hdep; omega)
    | (injection h with _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

lemma payloadEdgeChain_adj (u : BinNode (payloadTree r)) (hu : u ≠ .root) :
    ∀ i : Fin (parentLinkLen u),
      (PG).Adj (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hu i.castSucc)
        (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hu i.succ) := by
  intro ⟨i, hi⟩
  have hge := parentLinkLen_ge_four u
  dsimp [payloadEdgeChain]
  split_ifs <;> try omega
  · apply SimpleGraph.adj_symm
    rw [payload_adj_payloadEdge_iff]; left; simp [show i = 0 by omega]
  · rw [payload_adj_payloadEdge_iff]; right
    have hlt : i - 1 + 1 < parentLinkLen u - 1 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [payload_adj_payloadEdge_iff]; right
    have hnot : ¬ (i - 1 + 1 < parentLinkLen u - 1) := by omega
    simp [hnot]

lemma payloadEdgeChain_deg2 (u : BinNode (payloadTree r)) (hu : u ≠ .root) :
    ∀ i : Fin (parentLinkLen u + 1), 0 < i.val → i.val < parentLinkLen u →
      (PG).degree (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hu i) = 2 := by
  intro ⟨i, hi⟩ hi0 hilt
  dsimp at hi0 hilt
  rw [show payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hu ⟨i, hi⟩ =
      .payloadEdge u hu ⟨i - 1, by omega⟩ by
    dsimp [payloadEdgeChain]; simp [show ¬ (i = 0) by omega, hilt]]
  exact payload_degree_payloadEdge G L P r y hL hP hr u hu _

/-- Terminal path chain from `.payloadNode (payloadLeafNode r hr i)` to `.leafTail i (last)`
of length `tailLen (y i)`. -/
def leafTailChain (i : Fin r) :
    Fin (tailLen (y i) + 1) → PayloadTransferVertex S L P r y := fun k =>
  if _h0 : k.val = 0 then .payloadNode (payloadLeafNode r hr i)
  else .leafTail i ⟨k.val - 1, by omega⟩

lemma leafTailChain_inj (i : Fin r) :
    Function.Injective (leafTailChain (S := S) (L := L) (P := P) r y hr i) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [leafTailChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

lemma leafTailChain_adj (i : Fin r) :
    ∀ k : Fin (tailLen (y i)),
      (PG).Adj (leafTailChain (S := S) (L := L) (P := P) r y hr i k.castSucc)
        (leafTailChain (S := S) (L := L) (P := P) r y hr i k.succ) := by
  intro ⟨k, hk⟩
  dsimp [leafTailChain]
  split_ifs <;> try omega
  · apply SimpleGraph.adj_symm
    rw [payload_adj_leafTail_iff]; left; simp [show k = 0 by omega]
  · rw [payload_adj_leafTail_iff]; right
    exact ⟨by dsimp; omega, by congr 1; apply Fin.ext; dsimp; omega⟩

lemma leafTailChain_deg2 (i : Fin r) :
    ∀ k : Fin (tailLen (y i) + 1), 0 < k.val → k.val < tailLen (y i) →
      (PG).degree (leafTailChain (S := S) (L := L) (P := P) r y hr i k) = 2 := by
  intro ⟨k, hk⟩ hk0 hklt
  dsimp at hk0 hklt
  rw [show leafTailChain (S := S) (L := L) (P := P) r y hr i ⟨k, hk⟩ =
      .leafTail i ⟨k - 1, by omega⟩ by
    dsimp [leafTailChain]; simp [show ¬ (k = 0) by omega]]
  exact payload_degree_leafTail_interior G L P r y hL hP hr i _ (by dsimp; omega)

/-- Header-to-headerLeaf chain of length `18` inside `payloadTransferGraph`. -/
def payloadHeaderLeafChain : Fin 19 → PayloadTransferVertex S L P r y :=
  fun i => .base (headerLeafChain (S := S) (L := L) (P := 0) i)

lemma payloadHeaderLeafChain_inj :
    Function.Injective (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y)) := by
  intro a b h
  injection h with h'
  exact headerLeafChain_inj h'

lemma payloadHeaderLeafChain_adj : ∀ i : Fin 18,
    (PG).Adj (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y) i.castSucc)
      (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y) i.succ) := by
  intro i
  rw [payloadHeaderLeafChain, payloadHeaderLeafChain, payloadAdj_base_base_iff]
  have hemb : ∀ k : Fin 19, embedBase (headerLeafChain (S := S) (L := L) (P := 0) k) =
      headerLeafChain (S := S) (L := L) (P := 3) k := by
    intro k; dsimp [headerLeafChain]; split_ifs <;> rfl
  rw [hemb, hemb]
  exact headerLeafChain_adj G L 3 hL (by omega) i

lemma payloadHeaderLeafChain_deg2 : ∀ i : Fin 19, 0 < i.val → i.val < 18 →
    (PG).degree (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi18
  dsimp at hi0 hi18
  have heq : headerLeafChain (S := S) (L := L) (P := 0) ⟨i, hi⟩ = .headerLeafLink ⟨i - 1, by omega⟩ := by
    dsimp [headerLeafChain]; simp [show ¬ (i = 0) by omega, hi18]
  rw [payloadHeaderLeafChain, heq, payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
  exact degree_headerLeafLink G L 3 hL (by omega) _

/-- Header-to-masterRoot chain of length `20` inside `payloadTransferGraph`. -/
def payloadHeaderMasterChain : Fin 21 → PayloadTransferVertex S L P r y :=
  fun i => .base (headerMasterChain (S := S) (L := L) (P := 0) i)

lemma payloadHeaderMasterChain_inj :
    Function.Injective (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y)) := by
  intro a b h
  injection h with h'
  exact headerMasterChain_inj h'

lemma payloadHeaderMasterChain_adj : ∀ i : Fin 20,
    (PG).Adj (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y) i.castSucc)
      (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y) i.succ) := by
  intro i
  rw [payloadHeaderMasterChain, payloadHeaderMasterChain, payloadAdj_base_base_iff]
  have hemb : ∀ k : Fin 21, embedBase (headerMasterChain (S := S) (L := L) (P := 0) k) =
      headerMasterChain (S := S) (L := L) (P := 3) k := by
    intro k; dsimp [headerMasterChain]; split_ifs <;> rfl
  rw [hemb, hemb]
  exact headerMasterChain_adj G L 3 hL (by omega) i

lemma payloadHeaderMasterChain_deg2 : ∀ i : Fin 21, 0 < i.val → i.val < 20 →
    (PG).degree (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi20
  dsimp at hi0 hi20
  have heq : headerMasterChain (S := S) (L := L) (P := 0) ⟨i, hi⟩ = .headerMasterLink ⟨i - 1, by omega⟩ := by
    dsimp [headerMasterChain]; simp [show ¬ (i = 0) by omega, hi20]
  rw [payloadHeaderMasterChain, heq, payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
  exact degree_headerMasterLink G L 3 hL (by omega) _

/-! #### Classification of `Deg2Path`s from Header, Fork, Payload Nodes, and Heap -/

lemma payload_deg2Path_from_header {t : ℕ} (ht : 1 ≤ t)
    {z : PayloadTransferVertex S L P r y} (hz : (PG).degree z ≠ 2)
    (h : Deg2Path (PG) t (.base .header) z) :
    (t = 18 ∧ z = .base .headerLeaf) ∨
    (t = 20 ∧ z = .base (.masterNode .root)) ∨
    (t = 1 ∧ z = .fork) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (PG).Adj (.base .header) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [payload_adj_header_iff] at hadj
  rcases hadj with h1 | h2 | h3
  · left
    exact chain_unique (by omega)
      (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y))
      (payloadHeaderLeafChain_adj G L P r y hL hP hr) (payloadHeaderLeafChain_inj L P r y)
      (payloadHeaderLeafChain_deg2 G L P r y hL hP hr)
      (by
        rw [show payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y) ⟨18, by omega⟩ =
              .base .headerLeaf from rfl,
            payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
        change (T3).degree .headerLeaf ≠ 2; rw [degree_headerLeaf]; omega)
      rfl hz q hq hqlen ht h1 hqdeg
  · right; left
    exact chain_unique (by omega)
      (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y))
      (payloadHeaderMasterChain_adj G L P r y hL hP hr) (payloadHeaderMasterChain_inj L P r y)
      (payloadHeaderMasterChain_deg2 G L P r y hL hP hr)
      (by
        rw [show payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y) ⟨20, by omega⟩ =
              .base (.masterNode .root) from rfl,
            payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
        change (T3).degree (.masterNode .root) ≠ 2; rw [degree_masterNode]; omega)
      rfl hz q hq hqlen ht h2 hqdeg
  · right; right
    have hdeg_fork : (PG).degree .fork ≠ 2 := by rw [payload_degree_fork]; omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (h3 ▸ hdeg_fork) hqdeg
    exact ⟨hres.1, hres.2.trans h3⟩

lemma payload_deg2Path_from_fork {t : ℕ} (ht : 1 ≤ t)
    {z : PayloadTransferVertex S L P r y} (hz : (PG).degree z ≠ 2)
    (h : Deg2Path (PG) t .fork z) :
    (t = 1 ∧ z = .base .header) ∨
    (t = 22 ∧ z = .payloadNode .root) ∨
    (t = 24 ∧ z = .heap ⟨0, by omega⟩) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (PG).Adj .fork (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [payload_adj_fork_iff] at hadj
  rcases hadj with h1 | h2 | h3
  · left
    have hdeg_hdr : (PG).degree (.base .header) ≠ 2 := by rw [payload_degree_header]; omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (h1 ▸ hdeg_hdr) hqdeg
    exact ⟨hres.1, hres.2.trans h1⟩
  · right; left
    exact chain_unique (by omega)
      (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y))
      (forkTreeChain_adj G L P r y hL hP hr) (forkTreeChain_inj L P r y)
      (forkTreeChain_deg2 G L P r y hL hP hr)
      (by
        rw [show forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y) ⟨22, by omega⟩ =
              .payloadNode .root from rfl, payload_degree_payloadNode]; omega)
      rfl hz q hq hqlen ht h2 hqdeg
  · right; right
    exact chain_unique (by omega)
      (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP))
      (forkHeapChain_adj G L P r y hL hP hr) (forkHeapChain_inj L P r y hP)
      (forkHeapChain_deg2 G L P r y hL hP hr)
      (by
        rw [show forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP) ⟨24, by omega⟩ =
              .heap ⟨0, by omega⟩ from rfl, payload_degree_heap_zero]; omega)
      rfl hz q hq hqlen ht h3 hqdeg

lemma payload_deg2Path_from_payloadNode (u : BinNode (payloadTree r)) {t : ℕ} (ht : 1 ≤ t)
    {z : PayloadTransferVertex S L P r y} (hz : (PG).degree z ≠ 2)
    (h : Deg2Path (PG) t (.payloadNode u) z) :
    (u = .root ∧ t = 22 ∧ z = .fork) ∨
    (∃ hu : u ≠ .root, t = parentLinkLen u ∧ z = .payloadNode (u.parent hu)) ∨
    (∃ hu : u.isLeaf = false,
      (t = parentLinkLen (u.leftChild hu) ∧ z = .payloadNode (u.leftChild hu)) ∨
      (t = parentLinkLen (u.rightChild hu) ∧ z = .payloadNode (u.rightChild hu))) ∨
    (∃ i : Fin r, payloadLeafNode r hr i = u ∧
      ((t = 1 ∧ z = .leafDirect i) ∨
       (t = tailLen (y i) ∧ z = .leafTail i ⟨tailLen (y i) - 1, by have := tailLen_ge_two (y i); omega⟩))) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (PG).Adj (.payloadNode u) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [payload_adj_payloadNode_iff] at hadj
  rcases hadj with hpar | ⟨hu, hlc | hrc⟩ | ⟨i, hi, hdir | htail⟩
  · by_cases hur : u = .root
    · subst hur
      simp only [dite_true] at hpar
      left
      have hres := chain_unique (by omega)
        (revChain (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y)))
        (revChain_adj _ (forkTreeChain_adj G L P r y hL hP hr))
        (revChain_inj _ (forkTreeChain_inj L P r y))
        (revChain_deg2 _ (forkTreeChain_deg2 G L P r y hL hP hr))
        (by rw [show revChain (forkTreeChain (S := S) (L := L) (P := P) (r := r) (y := y)) ⟨22, by omega⟩ =
              .fork from rfl, payload_degree_fork]; omega)
        rfl hz q hq hqlen ht (by simpa [revChain, forkTreeChain] using hpar) hqdeg
      exact ⟨rfl, hres.1, hres.2⟩
    · simp only [hur, dite_false] at hpar
      right; left
      have hge := parentLinkLen_ge_four u
      have h0 : ¬ (parentLinkLen u = 0) := by omega
      have h1 : ¬ (parentLinkLen u - 1 = 0) := by omega
      have hlt1 : parentLinkLen u - 1 < parentLinkLen u := by omega
      have hres := chain_unique (by omega)
        (revChain (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hur))
        (revChain_adj _ (payloadEdgeChain_adj G L P r y hL hP hr u hur))
        (revChain_inj _ (payloadEdgeChain_inj L P r y u hur))
        (revChain_deg2 _ (payloadEdgeChain_deg2 G L P r y hL hP hr u hur))
        (by rw [show revChain (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) u hur)
              ⟨parentLinkLen u, by omega⟩ = .payloadNode (u.parent hur) by
              dsimp [revChain, payloadEdgeChain]; simp,
            payload_degree_payloadNode]; omega)
        (by dsimp [revChain, payloadEdgeChain]; simp [h0])
        hz q hq hqlen ht
        (by simp only [revChain, payloadEdgeChain, h1, hlt1, dite_false, dite_true]; exact hpar)
        hqdeg
      exact ⟨hur, hres.1, by simpa [revChain, payloadEdgeChain] using hres.2⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (u.leftChild hu)
    have h0 : ¬ (parentLinkLen (u.leftChild hu) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (u.leftChild hu) := by omega
    have hres := chain_unique (by omega)
      (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) (u.leftChild hu)
        (BinNode.leftChild_ne_root u hu))
      (payloadEdgeChain_adj G L P r y hL hP hr _ _)
      (payloadEdgeChain_inj L P r y _ _)
      (payloadEdgeChain_deg2 G L P r y hL hP hr _ _)
      (by rw [show payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) (u.leftChild hu)
            (BinNode.leftChild_ne_root u hu) ⟨parentLinkLen (u.leftChild hu), by omega⟩ =
            .payloadNode (u.leftChild hu) by dsimp [payloadEdgeChain]; simp [h0],
          payload_degree_payloadNode]; omega)
      (by dsimp [payloadEdgeChain]; rw [BinNode.parent_leftChild])
      hz q hq hqlen ht
      (by simpa [payloadEdgeChain, hlt1] using hlc)
      hqdeg
    exact ⟨hu, Or.inl ⟨hres.1, by simpa [payloadEdgeChain, h0] using hres.2⟩⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (u.rightChild hu)
    have h0 : ¬ (parentLinkLen (u.rightChild hu) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (u.rightChild hu) := by omega
    have hres := chain_unique (by omega)
      (payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) (u.rightChild hu)
        (BinNode.rightChild_ne_root u hu))
      (payloadEdgeChain_adj G L P r y hL hP hr _ _)
      (payloadEdgeChain_inj L P r y _ _)
      (payloadEdgeChain_deg2 G L P r y hL hP hr _ _)
      (by rw [show payloadEdgeChain (S := S) (L := L) (P := P) (r := r) (y := y) (u.rightChild hu)
            (BinNode.rightChild_ne_root u hu) ⟨parentLinkLen (u.rightChild hu), by omega⟩ =
            .payloadNode (u.rightChild hu) by dsimp [payloadEdgeChain]; simp [h0],
          payload_degree_payloadNode]; omega)
      (by dsimp [payloadEdgeChain]; rw [BinNode.parent_rightChild])
      hz q hq hqlen ht
      (by simpa [payloadEdgeChain, hlt1] using hrc)
      hqdeg
    exact ⟨hu, Or.inr ⟨hres.1, by simpa [payloadEdgeChain, h0] using hres.2⟩⟩
  · right; right; right
    have hdeg1 : (PG).degree (.leafDirect (S := S) (L := L) (P := P) (y := y) i) ≠ 2 := by
      rw [payload_degree_leafDirect]; omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (hdir ▸ hdeg1) hqdeg
    exact ⟨i, hi, Or.inl ⟨hres.1, hres.2.trans hdir⟩⟩
  · right; right; right
    have hge := tailLen_ge_two (y i)
    have h0 : ¬ (tailLen (y i) = 0) := by omega
    have hres := chain_unique (by omega)
      (leafTailChain (S := S) (L := L) (P := P) r y hr i)
      (leafTailChain_adj G L P r y hL hP hr i)
      (leafTailChain_inj L P r y hr i)
      (leafTailChain_deg2 G L P r y hL hP hr i)
      (by
        rw [show leafTailChain (S := S) (L := L) (P := P) r y hr i ⟨tailLen (y i), by omega⟩ =
              .leafTail i ⟨tailLen (y i) - 1, by omega⟩ by dsimp [leafTailChain]; simp [h0],
            payload_degree_leafTail_tip G L P r y hL hP hr i _ (by dsimp; omega)]
        omega)
      (by dsimp [leafTailChain]; rw [hi])
      hz q hq hqlen ht
      (by simpa [leafTailChain] using htail)
      hqdeg
    exact ⟨i, hi, Or.inr ⟨hres.1, by simpa [leafTailChain, h0] using hres.2⟩⟩

/-- Any `Deg2Path` starting at a heap vertex `.heap p₀` to a non-deg-2 vertex `z`
either has length `≤ 2` or is the `24`-link from `.heap 0` to `.fork`. -/
lemma payload_deg2Path_from_heap (p₀ : Fin P) {t : ℕ} (ht : 1 ≤ t)
    {z : PayloadTransferVertex S L P r y} (hz : (PG).degree z ≠ 2)
    (h : Deg2Path (PG) t (.heap p₀) z) :
    t ≤ 2 ∨ (p₀.val = 0 ∧ t = 24 ∧ z = .fork) := by
  by_cases hle : t ≤ 2
  · exact Or.inl hle
  · right
    rcases h with ⟨q, hq, hqlen, hqdeg⟩
    have hadj01 : (PG).Adj (.heap p₀) (q.getVert 1) := by
      simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
    rw [payload_adj_heap_iff] at hadj01
    rcases hadj01 with hpar | ⟨_, h1'⟩ | ⟨_, h2'⟩
    · split_ifs at hpar with hp0
      · have hres := chain_unique (by omega)
          (revChain (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP)))
          (revChain_adj _ (forkHeapChain_adj G L P r y hL hP hr))
          (revChain_inj _ (forkHeapChain_inj L P r y hP))
          (revChain_deg2 _ (forkHeapChain_deg2 G L P r y hL hP hr))
          (by rw [show revChain (forkHeapChain (S := S) (L := L) (P := P) (r := r) (y := y) (hP := hP))
                ⟨24, by omega⟩ = .fork from rfl, payload_degree_fork]; omega)
          (by dsimp [revChain, forkHeapChain]; congr 1; exact Fin.ext hp0)
          hz q hq hqlen ht (by simpa [revChain, forkHeapChain] using hpar) hqdeg
        exact ⟨hp0, hres.1, hres.2⟩
      · exfalso
        have hdeg1 : (PG).degree (q.getVert 1) = 2 :=
          hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
        have hdeg2 : (PG).degree (q.getVert 2) = 2 :=
          hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
        have hadj12 : (PG).Adj (q.getVert 1) (q.getVert 2) :=
          SimpleGraph.Walk.adj_getVert_succ q (i := 1) (by omega)
        rw [hpar] at hdeg1 hadj12
        rw [payload_adj_heap_iff] at hadj12
        rcases hadj12 with hp1 | ⟨_, hc1⟩ | ⟨_, hc2⟩
        · split_ifs at hp1 with h0
          · have : (PG).degree (.heap (S := S) (L := L) (r := r) (y := y)
                ⟨(p₀.val - 1) / 2, by omega⟩) = 3 := by
              have hfin : (⟨(p₀.val - 1) / 2, by omega⟩ : Fin P) = ⟨0, by omega⟩ := Fin.ext h0
              rw [hfin]; exact payload_degree_heap_zero G L P r y hL hP hr
            omega
          · rw [hp1] at hdeg2
            rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
            dsimp at hdeg1 hdeg2; omega
        · rw [hc1] at hdeg2
          rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
          dsimp at hdeg1 hdeg2; omega
        · rw [hc2] at hdeg2
          rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
          dsimp at hdeg1 hdeg2; omega
    · exfalso
      have hdeg1 : (PG).degree (q.getVert 1) = 2 :=
        hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
      have hdeg2 : (PG).degree (q.getVert 2) = 2 :=
        hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
      have hadj12 : (PG).Adj (q.getVert 1) (q.getVert 2) :=
        SimpleGraph.Walk.adj_getVert_succ q (i := 1) (by omega)
      rw [h1'] at hdeg1 hadj12
      rw [payload_adj_heap_iff] at hadj12
      rcases hadj12 with hp1 | ⟨_, hc1⟩ | ⟨_, hc2⟩
      · have h0 : ¬ (2 * p₀.val + 1 = 0) := by omega
        simp only [h0, dite_false] at hp1
        rw [hp1] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega
      · rw [hc1] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega
      · rw [hc2] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega
    · exfalso
      have hdeg1 : (PG).degree (q.getVert 1) = 2 :=
        hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
      have hdeg2 : (PG).degree (q.getVert 2) = 2 :=
        hqdeg _ (getVert_mem_support_tail_dropLast q (by omega) (by omega))
      have hadj12 : (PG).Adj (q.getVert 1) (q.getVert 2) :=
        SimpleGraph.Walk.adj_getVert_succ q (i := 1) (by omega)
      rw [h2'] at hdeg1 hadj12
      rw [payload_adj_heap_iff] at hadj12
      rcases hadj12 with hp1 | ⟨_, hc1⟩ | ⟨_, hc2⟩
      · have h0 : ¬ (2 * p₀.val + 2 = 0) := by omega
        simp only [h0, dite_false] at hp1
        rw [hp1] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega
      · rw [hc1] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega
      · rw [hc2] at hdeg2
        rw [payload_degree_heap_eq_two_iff] at hdeg1 hdeg2
        dsimp at hdeg1 hdeg2; omega

/-- Exact characterization of `.base .header`: it is the unique degree-3 vertex in
`payloadTransferGraph` with an `18`-link to a degree-1 vertex. -/
lemma payload_eq_header_iff_deg3_and_link18 (x : PayloadTransferVertex S L P r y) :
    ((PG).degree x = 3 ∧ ∃ z, (PG).degree z = 1 ∧
      x ≠ z ∧ Deg2Path (PG) 18 x z ∧ ∀ s, 1 ≤ s → s < 18 → ¬ Deg2Path (PG) s x z) ↔
    x = .base .header := by
  constructor
  · rintro ⟨hdeg3, z, hdeg1, _, hpath, _⟩
    have hz2 : (PG).degree z ≠ 2 := by omega
    cases x with
    | base v =>
        by_cases hv : v = .header
        · exact congrArg PayloadTransferVertex.base hv
        · exfalso
          obtain ⟨w, rfl, hpath3⟩ := (deg2Path_base_iff G L P r y hL hP hr v hv).mp hpath
          have hdeg3' : (T3).degree (embedBase v) = 3 := by
            rw [← payloadDegree_base_of_ne_header G L P r y hL hP hr hv]; exact hdeg3
          have hw_ne : w ≠ .header := by
            intro hw; subst hw; rw [payload_degree_header] at hdeg1; omega
          have hdeg1' : (T3).degree (embedBase w) = 1 := by
            rw [← payloadDegree_base_of_ne_header G L P r y hL hP hr hw_ne]; exact hdeg1
          have hmin : ∀ s, 1 ≤ s → s < 18 → ¬ Deg2Path (T3) s (embedBase v) (embedBase w) := by
            intro s hs1 hs18 hps
            have hps' := (deg2Path_base_iff G L P r y hL hP hr v hv).mpr ⟨w, rfl, hps⟩
            exact (by assumption : ∀ s, 1 ≤ s → s < 18 → ¬ Deg2Path (PG) s (.base v) (.base w)) s hs1 hs18 hps'
          have hv_eq : embedBase v = .header :=
            (eq_header_iff_deg3_and_link18 G L 3 hL (by omega) (embedBase v)).mp
              ⟨hdeg3', embedBase w, hdeg1', fun h => by
                rw [← h, hdeg3'] at hdeg1'; omega, hpath3, hmin⟩
          exact hv (embedBase_injective hv_eq)
    | fork =>
        rcases payload_deg2Path_from_fork G L P r y hL hP hr (by omega) hz2 hpath with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    | forkTreeLink t => rw [payload_degree_forkTreeLink] at hdeg3; omega
    | forkHeapLink t => rw [payload_degree_forkHeapLink] at hdeg3; omega
    | payloadNode u =>
        rcases payload_deg2Path_from_payloadNode G L P r y hL hP hr u (by omega) hz2 hpath with
          ⟨_, h, _⟩ | ⟨hu, h, _⟩ | ⟨hu, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨i, _, ⟨h, _⟩ | ⟨h, _⟩⟩
        · omega
        · have := parentLinkLen_le_ten u; omega
        · have := parentLinkLen_le_ten (u.leftChild hu); omega
        · have := parentLinkLen_le_ten (u.rightChild hu); omega
        · omega
        · have := tailLen_le_three (y i); omega
    | payloadEdge u hu t => rw [payload_degree_payloadEdge] at hdeg3; omega
    | leafDirect i => rw [payload_degree_leafDirect] at hdeg3; omega
    | leafTail i t =>
        by_cases hlt : t.val + 1 < tailLen (y i)
        · rw [payload_degree_leafTail_interior G L P r y hL hP hr i t hlt] at hdeg3; omega
        · rw [payload_degree_leafTail_tip G L P r y hL hP hr i t (by omega)] at hdeg3; omega
    | heap p =>
        rcases payload_deg2Path_from_heap G L P r y hL hP hr p (by omega) hz2 hpath with
          h | ⟨_, h, _⟩ <;> omega
  · rintro rfl
    have hdegLeaf : (PG).degree (.base .headerLeaf) = 1 := by
      rw [payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
      exact degree_headerLeaf G L 3 hL (by omega)
    refine ⟨payload_degree_header G L P r y hL hP hr, .base .headerLeaf, hdegLeaf, by simp, ?_, ?_⟩
    · exact deg2Path_of_chain
        (payloadHeaderLeafChain (S := S) (L := L) (P := P) (r := r) (y := y))
        (payloadHeaderLeafChain_adj G L P r y hL hP hr)
        (payloadHeaderLeafChain_inj L P r y)
        (payloadHeaderLeafChain_deg2 G L P r y hL hP hr)
    · intro s hs1 hs18 hs
      have hz2 : (PG).degree (.base .headerLeaf) ≠ 2 := by omega
      rcases payload_deg2Path_from_header G L P r y hL hP hr hs1 hz2 hs with
        ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
      · omega
      · cases h2
      · cases h3

end PayloadDeg2Paths

/-! ### Section 6: Seed Recovery and Nonisomorphism for Distinct Seeds -/

section SeedRecovery

lemma iso_degree {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (Φ : G₀ ≃g G₁) (x : V₀) :
    G₁.degree (Φ x) = G₀.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => Φ.symm y) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact Φ.map_rel_iff.mp (by simpa using hy)
  · intro y₁ _ y₂ _ h
    exact Φ.symm.injective h
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨Φ y, ?_, Φ.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset, Φ.map_rel_iff]
    exact hy

private lemma iso_deg2Path_fwd {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀]
    [Fintype V₁] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (Φ : G₀ ≃g G₁) {t : ℕ} {x z : V₀}
    (h : Deg2Path G₀ t x z) : Deg2Path G₁ t (Φ x) (Φ z) := by
  rcases h with ⟨p, hp, hplen, hpdeg⟩
  refine ⟨p.map Φ.toHom, ?_, by simpa using hplen, ?_⟩
  · refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map Φ.injective
  · intro w hw
    rw [SimpleGraph.Walk.support_map, ← List.map_tail, ← map_dropLast, List.mem_map] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    exact (iso_degree Φ w₀).trans (hpdeg w₀ hw₀)

lemma iso_deg2Path_iff {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    (Φ : G₀ ≃g G₁) {t : ℕ} {x z : V₀} :
    Deg2Path G₀ t x z ↔ Deg2Path G₁ t (Φ x) (Φ z) := by
  refine ⟨iso_deg2Path_fwd Φ, fun h => ?_⟩
  have h' := iso_deg2Path_fwd Φ.symm h
  simpa using h'

/-- Any uncolored graph isomorphism between two seed-payload extended transfer graphs
must preserve the seed bitstring (`y₀ = y₁`). -/
theorem seed_eq_of_iso {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S) (L P₀ P₁ r : ℕ) (y₀ y₁ : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP₀ : 3 ≤ P₀) (hP₁ : 3 ≤ P₁) (hr : 1 ≤ r)
    (Φ : payloadTransferGraph G₀ L P₀ r y₀ hL hP₀ hr ≃g
         payloadTransferGraph G₁ L P₁ r y₁ hL hP₁ hr) :
    y₀ = y₁ := by
  let PG₀ := payloadTransferGraph G₀ L P₀ r y₀ hL hP₀ hr
  let PG₁ := payloadTransferGraph G₁ L P₁ r y₁ hL hP₁ hr
  -- Step 1: `Φ (.base .header) = .base .header`.
  have hhdr : Φ (.base .header) = .base .header := by
    have h0 := (payload_eq_header_iff_deg3_and_link18 G₀ L P₀ r y₀ hL hP₀ hr (.base .header)).mpr rfl
    rcases h0 with ⟨hdeg3, z, hdeg1, hne, hpath, hmin⟩
    apply (payload_eq_header_iff_deg3_and_link18 G₁ L P₁ r y₁ hL hP₁ hr (Φ (.base .header))).mp
    refine ⟨(iso_degree Φ _).trans hdeg3, Φ z, (iso_degree Φ z).trans hdeg1,
      fun h => hne (Φ.injective h), (iso_deg2Path_iff Φ).mp hpath, ?_⟩
    intro s hs1 hs18 hs
    exact hmin s hs1 hs18 ((iso_deg2Path_iff Φ).mpr hs)
  -- Step 2: `Φ .fork = .fork` (unique degree-3 neighbor of `.base .header`).
  have hfork : Φ .fork = .fork := by
    have hadj0 : PG₀.Adj (.base .header) .fork := Or.inr (Or.inl rfl)
    have hadj1 : PG₁.Adj (.base .header) (Φ .fork) := by
      rw [← hhdr]; exact Φ.map_rel_iff.mpr hadj0
    have hdeg3 : PG₁.degree (Φ .fork) = 3 :=
      (iso_degree Φ .fork).trans (payload_degree_fork G₀ L P₀ r y₀ hL hP₀ hr)
    rw [payload_adj_header_iff] at hadj1
    rcases hadj1 with h1 | h2 | h3
    · rw [h1, payloadDegree_base_of_ne_header G₁ L P₁ r y₁ hL hP₁ hr (by simp)] at hdeg3
      change (transferGraph G₁ L 3 hL (by omega)).degree (.headerLeafLink ⟨0, by omega⟩) = 3 at hdeg3
      rw [degree_headerLeafLink] at hdeg3; omega
    · rw [h2, payloadDegree_base_of_ne_header G₁ L P₁ r y₁ hL hP₁ hr (by simp)] at hdeg3
      change (transferGraph G₁ L 3 hL (by omega)).degree (.headerMasterLink ⟨0, by omega⟩) = 3 at hdeg3
      rw [degree_headerMasterLink] at hdeg3; omega
    · exact h3
  -- Step 3: `Φ (.payloadNode .root) = .payloadNode .root`.
  have hroot : Φ (.payloadNode .root) = .payloadNode .root := by
    have hpath0 : Deg2Path PG₀ 22 .fork (.payloadNode .root) :=
      deg2Path_of_chain (forkTreeChain (S := S) (L := L) (P := P₀) (r := r) (y := y₀))
        (forkTreeChain_adj G₀ L P₀ r y₀ hL hP₀ hr) (forkTreeChain_inj L P₀ r y₀)
        (forkTreeChain_deg2 G₀ L P₀ r y₀ hL hP₀ hr)
    have hpath1 : Deg2Path PG₁ 22 .fork (Φ (.payloadNode .root)) := by
      rw [← hfork]; exact (iso_deg2Path_iff Φ).mp hpath0
    have hdeg : PG₁.degree (Φ (.payloadNode .root)) ≠ 2 := by
      rw [iso_degree Φ, payload_degree_payloadNode]; omega
    rcases payload_deg2Path_from_fork G₁ L P₁ r y₁ hL hP₁ hr (by omega) hdeg hpath1 with
      ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩
    · omega
    · exact heq
    · omega
  -- Step 4: `Φ (.payloadNode u) = .payloadNode u` for every `u : BinNode (payloadTree r)`.
  have hnode : ∀ u : BinNode (payloadTree r), Φ (.payloadNode u) = .payloadNode u := by
    intro u
    induction hd : u.depth using Nat.strong_induction_on generalizing u with
    | ind d ih =>
        by_cases hu : u = .root
        · subst hu; exact hroot
        · let p := u.parent hu
          have hp_lt : p.depth < d := by dsimp [p]; have := BinNode.depth_parent u hu; omega
          have hΦp : Φ (.payloadNode p) = .payloadNode p := ih p.depth hp_lt p rfl
          have hge := parentLinkLen_ge_four u
          have h0 : ¬ (parentLinkLen u = 0) := by omega
          have hpath0 : Deg2Path PG₀ (parentLinkLen u) (.payloadNode p) (.payloadNode u) := by
            have hc := deg2Path_of_chain
              (payloadEdgeChain (S := S) (L := L) (P := P₀) (r := r) (y := y₀) u hu)
              (payloadEdgeChain_adj G₀ L P₀ r y₀ hL hP₀ hr u hu)
              (payloadEdgeChain_inj L P₀ r y₀ u hu)
              (payloadEdgeChain_deg2 G₀ L P₀ r y₀ hL hP₀ hr u hu)
            simpa [payloadEdgeChain, h0, p] using hc
          have hpath1 : Deg2Path PG₁ (parentLinkLen u) (.payloadNode p) (Φ (.payloadNode u)) := by
            rw [← hΦp]; exact (iso_deg2Path_iff Φ).mp hpath0
          have hdeg : PG₁.degree (Φ (.payloadNode u)) ≠ 2 := by
            rw [iso_degree Φ, payload_degree_payloadNode]; omega
          rcases payload_deg2Path_from_payloadNode G₁ L P₁ r y₁ hL hP₁ hr p (by omega) hdeg hpath1 with
            ⟨_, hlen, _⟩ | ⟨hp_ne, hlen, _⟩ | ⟨hp_l, ⟨hlen, heq⟩ | ⟨hlen, heq⟩⟩ |
            ⟨i, _, ⟨hlen, _⟩ | ⟨hlen, _⟩⟩
          · have := parentLinkLen_le_ten u; omega
          · exact absurd hlen.symm (parentLinkLen_parent_ne u hu hp_ne)
          · rcases BinNode.eq_leftChild_or_rightChild u hu with huc | huc
            · exact heq.trans (congrArg PayloadTransferVertex.payloadNode huc.symm)
            · exfalso
              have := parentLinkLen_leftChild_ne_rightChild p hp_l
              rw [huc] at hlen; exact this hlen.symm
          · rcases BinNode.eq_leftChild_or_rightChild u hu with huc | huc
            · exfalso
              have := parentLinkLen_leftChild_ne_rightChild p hp_l
              rw [huc] at hlen; exact this hlen
            · exact heq.trans (congrArg PayloadTransferVertex.payloadNode huc.symm)
          · omega
          · have := tailLen_le_three (y₁ i); omega
  -- Step 5: At every leaf `i : Fin r`, preserve `tailLen (y₀ i) = tailLen (y₁ i)`, so `y₀ = y₁`.
  funext i
  let uᵢ := payloadLeafNode r hr i
  have hge0 := tailLen_ge_two (y₀ i)
  have hle0 := tailLen_le_three (y₀ i)
  have h0 : ¬ (tailLen (y₀ i) = 0) := by omega
  let tip₀ : PayloadTransferVertex S L P₀ r y₀ := .leafTail i ⟨tailLen (y₀ i) - 1, by omega⟩
  have hpath0 : Deg2Path PG₀ (tailLen (y₀ i)) (.payloadNode uᵢ) tip₀ := by
    have hc := deg2Path_of_chain
      (leafTailChain (S := S) (L := L) (P := P₀) r y₀ hr i)
      (leafTailChain_adj G₀ L P₀ r y₀ hL hP₀ hr i)
      (leafTailChain_inj L P₀ r y₀ hr i)
      (leafTailChain_deg2 G₀ L P₀ r y₀ hL hP₀ hr i)
    simpa [leafTailChain, h0, uᵢ, tip₀] using hc
  have hpath1 : Deg2Path PG₁ (tailLen (y₀ i)) (.payloadNode uᵢ) (Φ tip₀) := by
    rw [← hnode uᵢ]; exact (iso_deg2Path_iff Φ).mp hpath0
  have hdeg : PG₁.degree (Φ tip₀) ≠ 2 := by
    rw [iso_degree Φ, payload_degree_leafTail_tip G₀ L P₀ r y₀ hL hP₀ hr i _ (by dsimp; omega)]
    omega
  rcases payload_deg2Path_from_payloadNode G₁ L P₁ r y₁ hL hP₁ hr uᵢ (by omega) hdeg hpath1 with
    ⟨_, hlen, _⟩ | ⟨hu, hlen, _⟩ | ⟨hu, _⟩ | ⟨i', hi', ⟨hlen, _⟩ | ⟨hlen, _⟩⟩
  · omega
  · have := parentLinkLen_ge_four uᵢ; omega
  · have := isLeaf_payloadLeafNode r hr i
    rw [show payloadLeafNode r hr i = uᵢ from rfl, hu] at this; contradiction
  · omega
  · have hi_eq : i' = i := payloadLeafNode_injective r hr hi'
    subst hi_eq
    exact tailLen_injective hlen

/-- Distinct seed bitstrings produce nonisomorphic seed-payload extended transfer graphs. -/
theorem payload_nonIso_of_ne_seed {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S) (L P₀ P₁ r : ℕ) (y₀ y₁ : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP₀ : 3 ≤ P₀) (hP₁ : 3 ≤ P₁) (hr : 1 ≤ r)
    (hne : y₀ ≠ y₁) :
    IsEmpty (payloadTransferGraph G₀ L P₀ r y₀ hL hP₀ hr ≃g
             payloadTransferGraph G₁ L P₁ r y₁ hL hP₁ hr) :=
  ⟨fun Φ => hne (seed_eq_of_iso G₀ G₁ L P₀ P₁ r y₀ y₁ hL hP₀ hP₁ hr Φ)⟩

end SeedRecovery

/-! ### Section 7: NO-Direction Transfer (`payload_no_transfer`) -/

section PayloadNOTransfer

variable {S : ColoredMatrixSchema} {L P r : ℕ} {y : Fin r → Bool}

/-- Owner of a vertex in `PayloadTransferVertex`: delegates to `owner` on `.base`, `none` on public payload/heap. -/
def payloadOwner : PayloadTransferVertex S L P r y → Option (OrigVertex S)
  | .base v => owner v
  | _ => none

/-- Role of a vertex in `PayloadTransferVertex`: `Sum.inl (role v)` on `.base`, exact vertex on public payload/heap. -/
def payloadRole : PayloadTransferVertex S L P r y →
    TransferRole S L 0 ⊕ PayloadTransferVertex S L P r y
  | .base v => Sum.inl (role v)
  | x => Sum.inr x

private def toBase? : PayloadTransferVertex S L P r y → Option (TransferVertex S L 0)
  | .base v => some v
  | _ => none

private lemma payloadRole_of_toBase_none {x : PayloadTransferVertex S L P r y}
    (h : toBase? x = none) : payloadRole x = Sum.inr x := by
  cases x <;> simp [toBase?, payloadRole] at h ⊢

private lemma ne_base_of_toBase_none {x : PayloadTransferVertex S L P r y}
    (h : toBase? x = none) : ∀ v, x ≠ .base v := by
  intro v hv; subst hv; simp [toBase?] at h

private lemma eq_base_of_toBase_some {x : PayloadTransferVertex S L P r y}
    {v : TransferVertex S L 0} (h : toBase? x = some v) : x = .base v := by
  cases x <;> simp [toBase?] at h; exact congrArg PayloadTransferVertex.base h

lemma payload_eq_of_role_eq_of_owner_eq
    {x z : PayloadTransferVertex S L P r y}
    (hr : payloadRole x = payloadRole z) (ho : payloadOwner x = payloadOwner z) :
    x = z := by
  cases hx : toBase? x with
  | some u =>
      have hxb := eq_base_of_toBase_some hx; subst hxb
      cases hz : toBase? z with
      | some v =>
          have hzb := eq_base_of_toBase_some hz; subst hzb
          simp only [payloadRole, Sum.inl.injEq] at hr
          simp only [payloadOwner] at ho
          exact congrArg PayloadTransferVertex.base (eq_of_role_eq_of_owner_eq hr ho)
      | none =>
          rw [payloadRole_of_toBase_none hz] at hr
          simp [payloadRole] at hr
  | none =>
      rw [payloadRole_of_toBase_none hx] at hr
      cases hz : toBase? z with
      | some v =>
          have hzb := eq_base_of_toBase_some hz; subst hzb
          simp [payloadRole] at hr
      | none =>
          rw [payloadRole_of_toBase_none hz] at hr
          exact Sum.inr.inj hr

/-- Lift a color-preserving bijection `f : OrigVertex S ≃ OrigVertex S` to `PayloadTransferVertex`,
acting as `liftPerm f hf` on `.base` and fixing all fork/payload/heap vertices. -/
def payloadLiftPerm (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color) :
    PayloadTransferVertex S L P r y ≃ PayloadTransferVertex S L P r y where
  toFun
    | .base v => .base (liftPerm f hf v)
    | x => x
  invFun
    | .base v => .base ((liftPerm f hf).symm v)
    | x => x
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

lemma payloadRole_liftPerm (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    (x : PayloadTransferVertex S L P r y) :
    payloadRole (payloadLiftPerm (L := L) (P := P) (r := r) (y := y) f hf x) = payloadRole x := by
  cases x with
  | base v => simp [payloadLiftPerm, payloadRole, role_liftPerm]
  | _ => rfl

lemma payloadOwner_liftPerm (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    (x : PayloadTransferVertex S L P r y) :
    payloadOwner (payloadLiftPerm (L := L) (P := P) (r := r) (y := y) f hf x) =
      (payloadOwner x).map f := by
  cases x with
  | base v => simp [payloadLiftPerm, payloadOwner, owner_liftPerm]
  | _ => rfl

private def embedRole {S : ColoredMatrixSchema} {L : ℕ} :
    TransferRole S L 0 → TransferRole S L 3
  | .header => .header
  | .headerLeaf => .headerLeaf
  | .headerLeafLink t => .headerLeafLink t
  | .headerMasterLink t => .headerMasterLink t
  | .heap p => p.elim0
  | .masterNode u => .masterNode u
  | .masterEdge u hu t => .masterEdge u hu t
  | .anchorFiller i h1 => .anchorFiller i h1
  | .bitLink i t => .bitLink i t
  | .portNode i p => .portNode i p
  | .portEdge i p hp t => .portEdge i p hp t
  | .bitLeaf i h0 b => .bitLeaf i h0 b
  | .tripleCenter j => .tripleCenter j
  | .arm j r t => .arm j r t

private lemma role_embedBase (u : TransferVertex S L 0) :
    role (embedBase u) = embedRole (role u) := by
  cases u with
  | heap p => exact p.elim0
  | _ => rfl

lemma role_embedBase_eq {u v : TransferVertex S L 0}
    (h : role u = role v) : role (embedBase u) = role (embedBase v) := by
  rw [role_embedBase, role_embedBase, h]

lemma owner_embedBase (u : TransferVertex S L 0) :
    owner (embedBase u) = owner u := by
  cases u with
  | heap p => exact p.elim0
  | _ => rfl

lemma payload_adj_iff_of_role_eq
    (G₀ G₁ : ColoredMatrixGraph S)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    {x x' z z' : PayloadTransferVertex S L P r y}
    (hrx : payloadRole x = payloadRole x') (hrz : payloadRole z = payloadRole z')
    (ho : payloadOwner x = payloadOwner z ↔ payloadOwner x' = payloadOwner z')
    (hadj : ∀ vx vz vx' vz',
      payloadOwner x = some vx → payloadOwner z = some vz →
      payloadOwner x' = some vx' → payloadOwner z' = some vz' →
      (G₀.toSimpleGraph.Adj vx vz ↔ G₁.toSimpleGraph.Adj vx' vz')) :
    (payloadTransferGraph G₀ L P r y hL hP hr).Adj x z ↔
      (payloadTransferGraph G₁ L P r y hL hP hr).Adj x' z' := by
  cases hx : toBase? x with
  | some u =>
      have hxb := eq_base_of_toBase_some hx; subst hxb
      cases hx' : toBase? x' with
      | some u' =>
          have hx'b := eq_base_of_toBase_some hx'; subst hx'b
          simp only [payloadRole, Sum.inl.injEq] at hrx
          cases hz : toBase? z with
          | some v =>
              have hzb := eq_base_of_toBase_some hz; subst hzb
              cases hz' : toBase? z' with
              | some v' =>
                  have hz'b := eq_base_of_toBase_some hz'; subst hz'b
                  simp only [payloadRole, Sum.inl.injEq] at hrz
                  rw [payloadAdj_base_base_iff, payloadAdj_base_base_iff]
                  apply adj_iff_of_role_eq G₀ G₁ hL (by omega)
                    (role_embedBase_eq hrx) (role_embedBase_eq hrz)
                  · simpa [owner_embedBase, payloadOwner] using ho
                  · intro vx vz vx' vz' h1 h2 h3 h4
                    rw [owner_embedBase] at h1 h2 h3 h4
                    exact hadj vx vz vx' vz' h1 h2 h3 h4
              | none =>
                  rw [payloadRole_of_toBase_none hz'] at hrz
                  simp [payloadRole] at hrz
          | none =>
              rw [payloadRole_of_toBase_none hz] at hrz
              cases hz' : toBase? z' with
              | some v' =>
                  have hz'b := eq_base_of_toBase_some hz'; subst hz'b
                  simp [payloadRole] at hrz
              | none =>
                  rw [payloadRole_of_toBase_none hz'] at hrz
                  have hzz' : z = z' := Sum.inr.inj hrz
                  subst hzz'
                  rw [payloadAdj_base_nonbase_iff G₀ L P r y hL hP hr u (ne_base_of_toBase_none hz),
                      payloadAdj_base_nonbase_iff G₁ L P r y hL hP hr u' (ne_base_of_toBase_none hz)]
                  have hhdr : u = .header ↔ u' = .header := by
                    cases u <;> cases u' <;> simp [role] at hrx ⊢
                  rw [hhdr]
      | none =>
          rw [payloadRole_of_toBase_none hx'] at hrx
          simp [payloadRole] at hrx
  | none =>
      rw [payloadRole_of_toBase_none hx] at hrx
      cases hx' : toBase? x' with
      | some u' =>
          have hx'b := eq_base_of_toBase_some hx'; subst hx'b
          simp [payloadRole] at hrx
      | none =>
          rw [payloadRole_of_toBase_none hx'] at hrx
          have hxx' : x = x' := Sum.inr.inj hrx
          subst hxx'
          cases hz : toBase? z with
          | some v =>
              have hzb := eq_base_of_toBase_some hz; subst hzb
              cases hz' : toBase? z' with
              | some v' =>
                  have hz'b := eq_base_of_toBase_some hz'; subst hz'b
                  simp only [payloadRole, Sum.inl.injEq] at hrz
                  rw [SimpleGraph.adj_comm,
                      SimpleGraph.adj_comm (G := payloadTransferGraph G₁ L P r y hL hP hr),
                      payloadAdj_base_nonbase_iff G₀ L P r y hL hP hr v (ne_base_of_toBase_none hx),
                      payloadAdj_base_nonbase_iff G₁ L P r y hL hP hr v' (ne_base_of_toBase_none hx)]
                  have hhdr : v = .header ↔ v' = .header := by
                    cases v <;> cases v' <;> simp [role] at hrz ⊢
                  rw [hhdr]
              | none =>
                  rw [payloadRole_of_toBase_none hz'] at hrz
                  simp [payloadRole] at hrz
          | none =>
              rw [payloadRole_of_toBase_none hz] at hrz
              cases hz' : toBase? z' with
              | some v' =>
                  have hz'b := eq_base_of_toBase_some hz'; subst hz'b
                  simp [payloadRole] at hrz
              | none =>
                  rw [payloadRole_of_toBase_none hz'] at hrz
                  have hzz' : z = z' := Sum.inr.inj hrz
                  subst hzz'
                  have hnc : ∀ (H : ColoredMatrixGraph S) (a b : PayloadTransferVertex S L P r y),
                      toBase? a = none → ¬ payloadCrossEdge H L P r y a b := by
                    intro H a b ha hc
                    cases a <;> simp [toBase?, payloadCrossEdge] at ha hc
                  dsimp [payloadTransferGraph]
                  simp [hnc G₀ x z hx, hnc G₀ z x hz, hnc G₁ x z hx, hnc G₁ z x hz]

/-- Simulation invariant for the NO direction on `payloadTransferGraph`. -/
def PayloadSimulates {m : ℕ}
    (tpos : Fin m → Option (PayloadTransferVertex S L P r y × PayloadTransferVertex S L P r y))
    (opos : Fin m → Option (OrigVertex S × OrigVertex S)) : Prop :=
  ∀ (s : Fin m) (x x' : PayloadTransferVertex S L P r y),
    tpos s = some (x, x') →
      payloadRole x = payloadRole x' ∧
      (∀ vx, payloadOwner x = some vx → ∃ vx', payloadOwner x' = some vx' ∧ opos s = some (vx, vx')) ∧
      (payloadOwner x = none → payloadOwner x' = none)

lemma PayloadSimulates.empty (m : ℕ) :
    PayloadSimulates (S := S) (L := L) (P := P) (r := r) (y := y) (emptyPos m) (emptyPos m) := by
  intro s x x' h; simp [emptyPos] at h

lemma isPartialIsoUncolored_of_payloadSimulates
    (G₀ G₁ : ColoredMatrixGraph S)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r) {m : ℕ}
    {tpos : Fin m → Option (PayloadTransferVertex S L P r y × PayloadTransferVertex S L P r y)}
    {opos : Fin m → Option (OrigVertex S × OrigVertex S)}
    (hsim : PayloadSimulates tpos opos)
    (hiso : IsPartialIso G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color opos) :
    IsPartialIsoUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
      (payloadTransferGraph G₁ L P r y hL hP hr) tpos := by
  intro a b x z x' z' ha hb
  obtain ⟨hrx, hox_some, hox_none⟩ := hsim a x x' ha
  obtain ⟨hrz, hoz_some, hoz_none⟩ := hsim b z z' hb
  have ho : payloadOwner x = payloadOwner z ↔ payloadOwner x' = payloadOwner z' := by
    cases hx : payloadOwner x with
    | none =>
        cases hz : payloadOwner z with
        | none => simp [hox_none hx, hoz_none hz]
        | some vz => obtain ⟨vz', hoz', _⟩ := hoz_some vz hz; simp [hox_none hx, hoz']
    | some vx =>
        cases hz : payloadOwner z with
        | none => obtain ⟨vx', hox', _⟩ := hox_some vx hx; simp [hox', hoz_none hz]
        | some vz =>
            obtain ⟨vx', hox', hopa⟩ := hox_some vx hx
            obtain ⟨vz', hoz', hopb⟩ := hoz_some vz hz
            have hveq := (hiso a b vx vz vx' vz' hopa hopb).1
            simp [hox', hoz', hveq]
  refine ⟨?_, ?_, rfl⟩
  · constructor
    · intro hxz
      exact payload_eq_of_role_eq_of_owner_eq
        (hrx.symm.trans ((congrArg payloadRole hxz).trans hrz))
        (ho.mp (congrArg payloadOwner hxz))
    · intro hx'z'
      exact payload_eq_of_role_eq_of_owner_eq
        (hrx.trans ((congrArg payloadRole hx'z').trans hrz.symm))
        (ho.mpr (congrArg payloadOwner hx'z'))
  · apply payload_adj_iff_of_role_eq G₀ G₁ hL hP hr hrx hrz ho
    intro vx vz vx' vz' hx hz hx' hz'
    obtain ⟨vx'', hox'', hopa⟩ := hox_some vx hx
    obtain ⟨vz'', hoz'', hopb⟩ := hoz_some vz hz
    rw [hx'] at hox''; rw [hz'] at hoz''
    cases hox''; cases hoz''
    exact (hiso a b vx vz vx' vz' hopa hopb).2.1

theorem payload_no_transfer_N
    (G₀ G₁ : ColoredMatrixGraph S) (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r) {m : ℕ} :
    ∀ {n : ℕ}
      {tpos : Fin m → Option (PayloadTransferVertex S L P r y × PayloadTransferVertex S L P r y)}
      {opos : Fin m → Option (OrigVertex S × OrigVertex S)},
      PayloadSimulates tpos opos →
      DuplicatorWinsN G₀.toSimpleGraph G₁.toSimpleGraph
        OrigVertex.color OrigVertex.color m n opos →
      DuplicatorWinsNUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
        (payloadTransferGraph G₁ L P r y hL hP hr) m n tpos
  | 0, _, _, hsim, hwin =>
      isPartialIsoUncolored_of_payloadSimulates G₀ G₁ hL hP hr hsim hwin
  | n + 1, tpos, opos, hsim, ⟨hiso, hstep⟩ => by
      refine ⟨isPartialIsoUncolored_of_payloadSimulates G₀ G₁ hL hP hr hsim hiso, fun s => ?_⟩
      obtain ⟨f, hf⟩ := hstep s
      have hfcol : ∀ v : OrigVertex S, (f v).color = v.color := by
        intro v
        have hiso' := (hf v).isPartialIso
        exact (hiso' s s v v (f v) (f v) (by simp) (by simp)).2.2.symm
      refine ⟨payloadLiftPerm f hfcol, fun x => ?_⟩
      cases hx : payloadOwner x with
      | none =>
          let i₀ : S.BitClass := Nonempty.some S.bitNonempty
          let v₀ : OrigVertex S := .bit i₀ ⟨0, S.bitSize_pos i₀⟩
          refine payload_no_transfer_N G₀ G₁ L P r y hL hP hr (n := n) ?_ (hf v₀)
          intro s' z z' hz
          by_cases hs : s' = s
          · subst hs
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hz
            rcases hz with ⟨rfl, rfl⟩
            refine ⟨(payloadRole_liftPerm f hfcol x).symm, ?_, ?_⟩
            · intro vx hvx; rw [hx] at hvx; cases hvx
            · intro _; rw [payloadOwner_liftPerm, hx]; rfl
          · simp only [Function.update_of_ne hs] at hz
            obtain ⟨hrz, hoz_some, hoz_none⟩ := hsim s' z z' hz
            refine ⟨hrz, ?_, hoz_none⟩
            intro vz hvz
            obtain ⟨vz', hoz', hopz⟩ := hoz_some vz hvz
            exact ⟨vz', hoz', by simp [Function.update_of_ne hs, hopz]⟩
      | some vx =>
          refine payload_no_transfer_N G₀ G₁ L P r y hL hP hr (n := n) ?_ (hf vx)
          intro s' z z' hz
          by_cases hs : s' = s
          · subst hs
            simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hz
            rcases hz with ⟨rfl, rfl⟩
            refine ⟨(payloadRole_liftPerm f hfcol x).symm, ?_, ?_⟩
            · intro vx' hvx'; rw [hx] at hvx'; cases hvx'
              exact ⟨f vx, by rw [payloadOwner_liftPerm, hx]; rfl, by simp⟩
            · intro hnone; rw [hx] at hnone; cases hnone
          · simp only [Function.update_of_ne hs] at hz
            obtain ⟨hrz, hoz_some, hoz_none⟩ := hsim s' z z' hz
            refine ⟨hrz, ?_, hoz_none⟩
            intro vz hvz
            obtain ⟨vz', hoz', hopz⟩ := hoz_some vz hvz
            exact ⟨vz', hoz', by simp [Function.update_of_ne hs, hopz]⟩

/-- Infinite-horizon NO transfer for `payloadTransferGraph` (all `m`). -/
theorem payload_no_transfer
    (G₀ G₁ : ColoredMatrixGraph S) (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r) (m : ℕ)
    (h : DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m (emptyPos m)) :
    DuplicatorWinsUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
      (payloadTransferGraph G₁ L P r y hL hP hr) m (emptyPos m) :=
  fun n => payload_no_transfer_N G₀ G₁ L P r y hL hP hr (PayloadSimulates.empty m) (h n)

end PayloadNOTransfer

/-! ### Section 8: YES-Direction Transfer (`payload_yes_transfer`) and Combined Equivalence -/

section PayloadYESTransfer

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P r : ℕ) (y : Fin r → Bool)
  (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)

local notation "PG" => payloadTransferGraph G L P r y hL hP hr
local notation "T3" => transferGraph G L 3 hL (by omega)

private lemma fin4_ne_add1' (x : Fin 4) : x ≠ x + 1 := by revert x; decide
private lemma fin4_ne_add2' (x : Fin 4) : x ≠ x + 2 := by revert x; decide
private lemma fin4_add1_ne_add2' (x : Fin 4) : x + 1 ≠ x + 2 := by revert x; decide

lemma eval_isHeaderFO_payload (x : Fin 4) (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isHeaderFO x).eval (PG) env ↔ env x = .base .header := by
  have hne : x ≠ x + 1 := fin4_ne_add1' x
  have hdeg_upd : ∀ v : PayloadTransferVertex S L P r y,
      (PG).degree (Function.update env (x + 1) v (x + 1)) = (PG).degree v := fun v => by
    rw [Function.update_self]
  simp only [isHeaderFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
    FO4.eval_degEq1 (PG),
    eval_link_iff_deg2Path (PG) 18 (by omega) x (x + 1) hne,
    hdeg_upd, Function.update_self, Function.update_of_ne hne]
  exact payload_eq_header_iff_deg3_and_link18 G L P r y hL hP hr (env x)

lemma eval_isMasterRootFO_payload (x : Fin 4) (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isMasterRootFO x).eval (PG) env ↔ env x = .base (.masterNode .root) := by
  have hne : x + 1 ≠ x := (fin4_ne_add1' x).symm
  simp only [isMasterRootFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
    eval_isHeaderFO_payload G L P r y hL hP hr,
    eval_link_iff_deg2Path (PG) 20 (by omega) (x + 1) x hne,
    Function.update_self, Function.update_of_ne hne.symm]
  constructor
  · rintro ⟨hdeg3, _, rfl, _, hpath, _⟩
    have hz2 : (PG).degree (env x) ≠ 2 := by omega
    rcases payload_deg2Path_from_header G L P r y hL hP hr (by omega) hz2 hpath with
      ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩
    · omega
    · exact heq
    · omega
  · rintro heq
    rw [heq]
    have hdegMR : (PG).degree (.base (.masterNode .root)) = 3 := by
      rw [payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
      exact degree_masterNode G L 3 hL (by omega) .root
    refine ⟨hdegMR, .base .header, rfl, by simp, ?_, ?_⟩
    · exact deg2Path_of_chain
        (payloadHeaderMasterChain (S := S) (L := L) (P := P) (r := r) (y := y))
        (payloadHeaderMasterChain_adj G L P r y hL hP hr)
        (payloadHeaderMasterChain_inj L P r y)
        (payloadHeaderMasterChain_deg2 G L P r y hL hP hr)
    · intro s hs1 hs20 hs
      have hz2 : (PG).degree (.base (.masterNode .root)) ≠ 2 := by omega
      rcases payload_deg2Path_from_header G L P r y hL hP hr hs1 hz2 hs with
        ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
      · cases h1
      · omega
      · cases h3

/-- Helper: `link t` from a non-header `.base u` to a degree-3 vertex `z` in `PG`
matches `link t` from `embedBase u` to `embedBase w` in `T3`. -/
lemma payload_deg3_link_base_iff (u : TransferVertex S L 0) (hu : u ≠ .header)
    {t : ℕ} (z : PayloadTransferVertex S L P r y) :
    ((PG).degree z = 3 ∧ .base u ≠ z ∧ Deg2Path (PG) t (.base u) z ∧
      ∀ s, 1 ≤ s → s < t → ¬ Deg2Path (PG) s (.base u) z) ↔
    ∃ w : TransferVertex S L 0, z = .base w ∧
      (T3).degree (embedBase w) = 3 ∧ embedBase u ≠ embedBase w ∧
      Deg2Path (T3) t (embedBase u) (embedBase w) ∧
      ∀ s, 1 ≤ s → s < t → ¬ Deg2Path (T3) s (embedBase u) (embedBase w) := by
  constructor
  · rintro ⟨hdeg3, hne, hpath, hmin⟩
    obtain ⟨w, rfl, hpath3⟩ := (deg2Path_base_iff G L P r y hL hP hr u hu).mp hpath
    have hdeg3' : (T3).degree (embedBase w) = 3 := by
      by_cases hw : w = .header
      · subst hw; exact degree_header G L 3 hL (by omega)
      · rw [← payloadDegree_base_of_ne_header G L P r y hL hP hr hw]; exact hdeg3
    refine ⟨w, rfl, hdeg3', fun h => hne (congrArg PayloadTransferVertex.base (embedBase_injective h)),
      hpath3, fun s hs1 hst hs => hmin s hs1 hst ((deg2Path_base_iff G L P r y hL hP hr u hu).mpr ⟨w, rfl, hs⟩)⟩
  · rintro ⟨w, rfl, hdeg3', hne', hpath3, hmin3⟩
    have hdeg3 : (PG).degree (.base w) = 3 := by
      by_cases hw : w = .header
      · subst hw; exact payload_degree_header G L P r y hL hP hr
      · rw [payloadDegree_base_of_ne_header G L P r y hL hP hr hw]; exact hdeg3'
    refine ⟨hdeg3, fun h => hne' (by injection h with h'; rw [h']),
      (deg2Path_base_iff G L P r y hL hP hr u hu).mpr ⟨w, rfl, hpath3⟩, ?_⟩
    intro s hs1 hst hs
    obtain ⟨w', hw', hs3⟩ := (deg2Path_base_iff G L P r y hL hP hr u hu).mp hs
    injection hw' with hw''; subst hw''
    exact hmin3 s hs1 hst hs3

lemma eval_isMasterNodeFO_payload (u : BinNode (masterTree S)) (x : Fin 4)
    (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isMasterNodeFO u x).eval (PG) env ↔ env x = .base (.masterNode u) := by
  unfold isMasterNodeFO
  split_ifs with hu
  · subst hu; exact eval_isMasterRootFO_payload G L P r y hL hP hr x env
  · have hne : x + 1 ≠ x := (fin4_ne_add1' x).symm
    have hge := parentLinkLen_ge_four u
    simp only [FO4.eval_and, FO4.eval_ex,
      FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
      eval_isMasterNodeFO_payload (u.parent hu) (x + 1),
      eval_link_iff_deg2Path (PG) (parentLinkLen u) (by omega) (x + 1) x hne,
      Function.update_self, Function.update_of_ne hne.symm]
    let p := u.parent hu
    have hlink_eq : ∀ z : PayloadTransferVertex S L P r y,
        ((PG).degree z = 3 ∧ .base (.masterNode p) ≠ z ∧
          Deg2Path (PG) (parentLinkLen u) (.base (.masterNode p)) z ∧
          ∀ s, 1 ≤ s → s < parentLinkLen u → ¬ Deg2Path (PG) s (.base (.masterNode p)) z) ↔
        z = .base (.masterNode u) := by
      intro z
      rw [payload_deg3_link_base_iff G L P r y hL hP hr (.masterNode p) (by simp) z]
      constructor
      · rintro ⟨w, rfl, hdeg3', hne3, hpath3, hmin3⟩
        have hw_eval : (isMasterNodeFO u 0).eval (T3) (fun _ => embedBase w) := by
          unfold isMasterNodeFO
          simp only [hu, dite_false, FO4.eval_and, FO4.eval_ex,
            FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
            eval_isMasterNodeFO G L 3 hL (by omega),
            eval_link_iff_deg2Path (T3) (parentLinkLen u) (by omega) (0 + 1) 0 (by decide),
            Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 0 + 1)]
          exact ⟨hdeg3', .masterNode p, rfl, hne3, hpath3, hmin3⟩
        rw [eval_isMasterNodeFO G L 3 hL (by omega)] at hw_eval
        exact congrArg PayloadTransferVertex.base
          (embedBase_injective (by simpa [embedBase] using hw_eval))
      · rintro rfl
        have h3 := (eval_isMasterNodeFO G L 3 hL (by omega) u 0 (fun _ => .masterNode u)).mpr rfl
        unfold isMasterNodeFO at h3
        simp only [hu, dite_false, FO4.eval_and, FO4.eval_ex,
          FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
          eval_isMasterNodeFO G L 3 hL (by omega),
          eval_link_iff_deg2Path (T3) (parentLinkLen u) (by omega) (0 + 1) 0 (by decide),
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 0 + 1)] at h3
        rcases h3 with ⟨hdeg3', _, rfl, hne', hpath3, hmin3⟩
        exact ⟨.masterNode u, rfl, hdeg3', hne', hpath3, hmin3⟩
    constructor
    · rintro ⟨hdeg3, _, rfl, hne', hpath, hmin⟩
      exact (hlink_eq (env x)).mp ⟨hdeg3, hne', hpath, hmin⟩
    · rintro heq
      obtain ⟨hdeg3, hne', hpath, hmin⟩ := (hlink_eq (env x)).mpr heq
      exact ⟨hdeg3, .base (.masterNode p), rfl, hne', hpath, hmin⟩
termination_by u.depth
decreasing_by
  have := BinNode.depth_parent u hu
  omega

lemma eval_isAnchorFO_payload (i : S.BitClass) (x : Fin 4)
    (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isAnchorFO i x).eval (PG) env ↔ env x = .base (TransferVertex.anchor S L 0 i) :=
  eval_isMasterNodeFO_payload G L P r y hL hP hr (anchorNode S i) x env

lemma eval_isBitRepFO_payload (i : S.BitClass) (x : Fin 4)
    (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isBitRepFO i x).eval (PG) env ↔
      ∃ u : Fin (S.bitSize i), env x = .base (TransferVertex.bitRep S L 0 i u) := by
  have hne : x + 1 ≠ x := (fin4_ne_add1' x).symm
  simp only [isBitRepFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
    eval_isAnchorFO_payload G L P r y hL hP hr,
    eval_link_iff_deg2Path (PG) 12 (by omega) (x + 1) x hne,
    Function.update_self, Function.update_of_ne hne.symm]
  constructor
  · rintro ⟨hdeg3, _, rfl, hne', hpath, hmin⟩
    obtain ⟨w, hw, hdeg3', hne3, hpath3, hmin3⟩ :=
      (payload_deg3_link_base_iff G L P r y hL hP hr (TransferVertex.anchor S L 0 i)
        (by simp [TransferVertex.anchor]) (env x)).mp ⟨hdeg3, hne', hpath, hmin⟩
    have h3 : (isBitRepFO i 0).eval (T3) (fun _ => embedBase w) := by
      simp only [isBitRepFO, FO4.eval_and, FO4.eval_ex,
        FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
        eval_isAnchorFO G L 3 hL (by omega),
        eval_link_iff_deg2Path (T3) 12 (by omega) (0 + 1) 0 (by decide),
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 0 + 1)]
      exact ⟨hdeg3', TransferVertex.anchor S L 3 i, rfl, hne3, hpath3, hmin3⟩
    rw [eval_isBitRepFO G L 3 hL (by omega)] at h3
    obtain ⟨u, hu⟩ := h3
    exact ⟨u, hw.trans (congrArg PayloadTransferVertex.base
      (embedBase_injective (by simpa [TransferVertex.bitRep, embedBase] using hu)))⟩
  · rintro ⟨u, hu⟩
    have h3 := (eval_isBitRepFO G L 3 hL (by omega) i 0
      (fun _ => TransferVertex.bitRep S L 3 i u)).mpr ⟨u, rfl⟩
    simp only [isBitRepFO, FO4.eval_and, FO4.eval_ex,
      FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
      eval_isAnchorFO G L 3 hL (by omega),
      eval_link_iff_deg2Path (T3) 12 (by omega) (0 + 1) 0 (by decide),
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 0 + 1)] at h3
    rcases h3 with ⟨hdeg3', _, rfl, hne3, hpath3, hmin3⟩
    have hpg := (payload_deg3_link_base_iff G L P r y hL hP hr (TransferVertex.anchor S L 0 i)
      (by simp [TransferVertex.anchor]) (env x)).mpr
      ⟨TransferVertex.bitRep S L 0 i u, hu, hdeg3', hne3, hpath3, hmin3⟩
    exact ⟨hpg.1, .base (TransferVertex.anchor S L 0 i), rfl, hpg.2⟩

lemma eval_isPortNodeRelFO_payload (i : S.BitClass) (p : BinNode (portTree S i))
    (x z : Fin 4) (_hxz : x ≠ z) (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isPortNodeRelFO i p x z).eval (PG) env ↔
      ∃ u : Fin (S.bitSize i),
        env x = .base (TransferVertex.bitRep S L 0 i u) ∧ env z = .base (.portNode i u p) := by
  unfold isPortNodeRelFO
  split_ifs with hp
  · subst hp
    simp only [FO4.eval_and, FO4.eval_eq, eval_isBitRepFO_payload G L P r y hL hP hr]
    constructor
    · rintro ⟨⟨u, hu⟩, heq⟩; exact ⟨u, hu, heq.symm.trans hu⟩
    · rintro ⟨u, hu, hv⟩; exact ⟨⟨u, hu⟩, hu.trans hv.symm⟩
  · have hge := parentLinkLen_ge_four p
    let q := p.parent hp
    rw [FO4.eval_compBin_rel (PG)
      (isPortNodeRelFO i q)
      (fun a b => .and (FO4.degEq3 b) (FO4.link (parentLinkLen p) a b))
      (fun vx vz => ∃ u : Fin (S.bitSize i),
        vx = .base (TransferVertex.bitRep S L 0 i u) ∧ vz = .base (.portNode i u q))
      (fun vz vy => (PG).degree vy = 3 ∧ vz ≠ vy ∧ Deg2Path (PG) (parentLinkLen p) vz vy ∧
        ∀ s, 1 ≤ s → s < parentLinkLen p → ¬ Deg2Path (PG) s vz vy)
      (fun a b hab env' => eval_isPortNodeRelFO_payload i q a b hab env')
      (fun a b hab env' => by
        simp only [FO4.eval_and,
          FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
          eval_link_iff_deg2Path (PG) (parentLinkLen p) (by omega) a b hab])
      x z env]
    constructor
    · rintro ⟨v, ⟨u, hx, rfl⟩, hdeg3, hne', hpath, hmin⟩
      obtain ⟨w, hw, hdeg3', hne3, hpath3, hmin3⟩ :=
        (payload_deg3_link_base_iff G L P r y hL hP hr (.portNode i u q) (by simp) (env z)).mp
          ⟨hdeg3, hne', hpath, hmin⟩
      have h3 : (isPortNodeRelFO i p 0 1).eval (T3)
          (fun k => if k = 0 then TransferVertex.bitRep S L 3 i u else embedBase w) := by
        unfold isPortNodeRelFO
        simp only [hp, dite_false]
        rw [FO4.eval_compBin_rel (T3)
          (isPortNodeRelFO i q)
          (fun a b => .and (FO4.degEq3 b) (FO4.link (parentLinkLen p) a b))
          (fun vx vz => ∃ u' : Fin (S.bitSize i),
            vx = TransferVertex.bitRep S L 3 i u' ∧ vz = .portNode i u' q)
          (fun vz vy => (T3).degree vy = 3 ∧ vz ≠ vy ∧ Deg2Path (T3) (parentLinkLen p) vz vy ∧
            ∀ s, 1 ≤ s → s < parentLinkLen p → ¬ Deg2Path (T3) s vz vy)
          (fun a b hab env' => eval_isPortNodeRelFO G L 3 hL (by omega) i q a b hab env')
          (fun a b hab env' => by
            simp only [FO4.eval_and,
              FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
              eval_link_iff_deg2Path (T3) (parentLinkLen p) (by omega) a b hab])
          0 1]
        exact ⟨.portNode i u q, ⟨u, by simp, rfl⟩, hdeg3', by simpa [embedBase] using hne3,
          by simpa [embedBase] using hpath3, by simpa [embedBase] using hmin3⟩
      rw [eval_isPortNodeRelFO G L 3 hL (by omega) i p 0 1 (by decide)] at h3
      obtain ⟨u', hu', hw'⟩ := h3
      have hu_eq : u' = u := by
        simp only [↓reduceIte, TransferVertex.bitRep] at hu'
        injection hu' with _ h2 _; exact h2.symm
      subst hu_eq
      have h10 : ¬ ((1 : Fin 4) = 0) := by decide
      simp only [h10, ↓reduceIte] at hw'
      exact ⟨u', hx, hw.trans (congrArg PayloadTransferVertex.base
        (embedBase_injective (by simpa [embedBase] using hw')))⟩
    · rintro ⟨u, hx, hz⟩
      have h3 := (eval_isPortNodeRelFO G L 3 hL (by omega) i p 0 1 (by decide)
        (fun k => if k = 0 then TransferVertex.bitRep S L 3 i u else .portNode i u p)).mpr
        ⟨u, by simp, by simp⟩
      unfold isPortNodeRelFO at h3
      simp only [hp, dite_false] at h3
      rw [FO4.eval_compBin_rel (T3)
        (isPortNodeRelFO i q)
        (fun a b => .and (FO4.degEq3 b) (FO4.link (parentLinkLen p) a b))
        (fun vx vz => ∃ u' : Fin (S.bitSize i),
          vx = TransferVertex.bitRep S L 3 i u' ∧ vz = .portNode i u' q)
        (fun vz vy => (T3).degree vy = 3 ∧ vz ≠ vy ∧ Deg2Path (T3) (parentLinkLen p) vz vy ∧
          ∀ s, 1 ≤ s → s < parentLinkLen p → ¬ Deg2Path (T3) s vz vy)
        (fun a b hab env' => eval_isPortNodeRelFO G L 3 hL (by omega) i q a b hab env')
        (fun a b hab env' => by
          simp only [FO4.eval_and,
            FO4.eval_degEq3 (T3) (transferGraph_degree_le_three G L 3 hL (by omega)),
            eval_link_iff_deg2Path (T3) (parentLinkLen p) (by omega) a b hab])
        0 1] at h3
      rcases h3 with ⟨_, ⟨u', hu', rfl⟩, hdeg3', hne3, hpath3, hmin3⟩
      have hu_eq : u' = u := by
        simp only [↓reduceIte, TransferVertex.bitRep] at hu'
        injection hu' with _ h2 _; exact h2.symm
      subst hu_eq
      have h10 : ¬ ((1 : Fin 4) = 0) := by decide
      simp only [h10, ↓reduceIte] at hdeg3' hne3 hpath3 hmin3
      have hpg := (payload_deg3_link_base_iff G L P r y hL hP hr (.portNode i u' q) (by simp)
        (env z)).mpr ⟨.portNode i u' p, hz, hdeg3', hne3, hpath3, hmin3⟩
      exact ⟨.base (.portNode i u' q), ⟨u', hx, rfl⟩, hpg⟩
termination_by p.depth
decreasing_by
  have := BinNode.depth_parent p hp
  omega

lemma eval_isPortRelFO_payload (i : S.BitClass) (j : S.TripleClass) (hj : j ∈ S.incTriples i)
    (x z : Fin 4) (hxz : x ≠ z) (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isPortRelFO i j hj x z).eval (PG) env ↔
      ∃ u : Fin (S.bitSize i),
        env x = .base (TransferVertex.bitRep S L 0 i u) ∧
        env z = .base (TransferVertex.port S L 0 i u j hj) :=
  eval_isPortNodeRelFO_payload G L P r y hL hP hr i (portLeafNode S i j hj) x z hxz env

lemma payload_linkL_from_port_iff (i : S.BitClass) (u : Fin (S.bitSize i))
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) (z : PayloadTransferVertex S L P r y) :
    ((PG).degree z = 3 ∧
      .base (TransferVertex.port S L 0 i u j hj) ≠ z ∧
      Deg2Path (PG) L (.base (TransferVertex.port S L 0 i u j hj)) z ∧
      ∀ s, 1 ≤ s → s < L → ¬ Deg2Path (PG) s (.base (TransferVertex.port S L 0 i u j hj)) z) ↔
    ∃ v : Fin 4, z = .base (.tripleCenter j v) ∧ G.adj i u j v := by
  rw [payload_deg3_link_base_iff G L P r y hL hP hr (TransferVertex.port S L 0 i u j hj)
    (by simp [TransferVertex.port]) z]
  constructor
  · rintro ⟨w, rfl, hdeg3', hne3, hpath3, hmin3⟩
    obtain ⟨v, hv, hadj⟩ := (linkL_from_port_iff G L 3 hL (by omega) i u j hj (embedBase w)).mp
      ⟨hdeg3', hne3, hpath3, hmin3⟩
    exact ⟨v, congrArg PayloadTransferVertex.base
      (embedBase_injective (by simpa [embedBase] using hv)), hadj⟩
  · rintro ⟨v, rfl, hadj⟩
    have h3 := (linkL_from_port_iff G L 3 hL (by omega) i u j hj (.tripleCenter j v)).mpr
      ⟨v, rfl, hadj⟩
    exact ⟨.tripleCenter j v, rfl, h3⟩

lemma eval_isTripleRepFO_payload (j : S.TripleClass) (x : Fin 4)
    (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (isTripleRepFO L j x).eval (PG) env ↔ ∃ v : Fin 4, env x = .base (.tripleCenter j v) := by
  have hL2 := L_sub_one_ge_two hL
  have hne1 : x ≠ x + 1 := fin4_ne_add1' x
  have hne2 : x ≠ x + 2 := fin4_ne_add2' x
  have hne12 : x + 1 ≠ x + 2 := fin4_add1_ne_add2' x
  simp only [isTripleRepFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (PG) (payloadTransferGraph_degree_le_three G L P r y hL hP hr),
    eval_isBitRepFO_payload G L P r y hL hP hr,
    eval_isPortRelFO_payload G L P r y hL hP hr (S.incBits j 0) j
      (S.incTriples_mem_of_incBits j 0) (x + 1) (x + 2) hne12,
    eval_link_iff_deg2Path (PG) L (by omega) (x + 2) x hne2.symm,
    Function.update_self, Function.update_of_ne hne12, Function.update_of_ne hne2,
    Function.update_of_ne hne1]
  constructor
  · rintro ⟨hdeg3, _, ⟨u, rfl⟩, _, ⟨u', _, rfl⟩, hne_pz, hpath, hmin⟩
    obtain ⟨v, hv, _⟩ := (payload_linkL_from_port_iff G L P r y hL hP hr (S.incBits j 0) u' j
      (S.incTriples_mem_of_incBits j 0) (env x)).mp ⟨hdeg3, hne_pz, hpath, hmin⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, _⟩ := G.existsUnique_bit0_adj j v
    have hlink := (payload_linkL_from_port_iff G L P r y hL hP hr (S.incBits j 0) u j
      (S.incTriples_mem_of_incBits j 0) (env x)).mpr ⟨v, hv, hu⟩
    refine ⟨hlink.1, .base (TransferVertex.bitRep S L 0 (S.incBits j 0) u), ⟨u, rfl⟩,
      .base (TransferVertex.port S L 0 (S.incBits j 0) u j (S.incTriples_mem_of_incBits j 0)),
      ⟨u, rfl, rfl⟩, hlink.2⟩

lemma eval_origAdjFO_payload (i : S.BitClass) (j : S.TripleClass) (hj : j ∈ S.incTriples i)
    (x z : Fin 4) (env : Fin 4 → PayloadTransferVertex S L P r y) :
    (origAdjFO L i j hj x z).eval (PG) env ↔
      ∃ (u : Fin (S.bitSize i)) (v : Fin 4),
        env x = .base (TransferVertex.bitRep S L 0 i u) ∧
        env z = .base (.tripleCenter j v) ∧
        G.adj i u j v := by
  have hL2 := L_sub_one_ge_two hL
  have hpx : x ≠ FO4.thirdVar x z := (FO4.thirdVar_ne_left x z).symm
  have hpz : FO4.thirdVar x z ≠ z := FO4.thirdVar_ne_right x z
  simp only [origAdjFO, FO4.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, FO4.eval_ex, FO4.eval_and,
    eval_isBitRepFO_payload G L P r y hL hP hr,
    eval_isTripleRepFO_payload G L P r y hL hP hr,
    eval_isPortRelFO_payload G L P r y hL hP hr i j hj x (FO4.thirdVar x z) hpx,
    eval_link_iff_deg2Path (PG) L (by omega) (FO4.thirdVar x z) z hpz,
    Function.update_self, Function.update_of_ne hpx, Function.update_of_ne hpz.symm]
  constructor
  · rintro ⟨⟨u, hx⟩, ⟨v, hz⟩, _, ⟨u', hx', rfl⟩, hne_pz, hpath, hmin⟩
    have hu_eq : u' = u := by
      have h := hx'.symm.trans hx
      dsimp [TransferVertex.bitRep] at h
      injection h with h'; injection h' with _ h2 _
    subst hu_eq
    have hdeg3 : (PG).degree (env z) = 3 := by
      rw [hz, payloadDegree_base_of_ne_header G L P r y hL hP hr (by simp)]
      exact degree_tripleCenter G L 3 hL (by omega) j v
    obtain ⟨v', hz', hadj_g⟩ :=
      (payload_linkL_from_port_iff G L P r y hL hP hr i u' j hj (env z)).mp
        ⟨hdeg3, hne_pz, hpath, hmin⟩
    have hv_eq : v' = v := by
      have h := hz'.symm.trans hz
      injection h with h'; injection h' with _ h2
    subst hv_eq
    exact ⟨u', v', hx, hz, hadj_g⟩
  · rintro ⟨u, v, hx, hz, hadj_g⟩
    have hlink := (payload_linkL_from_port_iff G L P r y hL hP hr i u j hj (env z)).mpr
      ⟨v, hz, hadj_g⟩
    exact ⟨⟨u, hx⟩, ⟨v, hz⟩, .base (TransferVertex.port S L 0 i u j hj), ⟨u, hx, rfl⟩, hlink.2⟩

/-- Canonical embedding of original vertices into `PayloadTransferVertex S L P r y`. -/
def payloadRep {S : ColoredMatrixSchema} (L P r : ℕ) (y : Fin r → Bool) :
    OrigVertex S → PayloadTransferVertex S L P r y
  | .bit i u => .base (TransferVertex.bitRep S L 0 i u)
  | .triple j v => .base (.tripleCenter j v)

lemma payloadRep_injective {S : ColoredMatrixSchema} (L P r : ℕ) (y : Fin r → Bool) :
    Function.Injective (payloadRep (S := S) L P r y) := by
  intro a b h
  cases a <;> cases b <;> simp only [payloadRep, TransferVertex.bitRep] at h
  · injection h with h'; injection h' with h1 h2 _
    subst h1; have := eq_of_heq h2; subst this; rfl
  · cases h
  · cases h
  · injection h with h'; injection h' with h1 h2
    subst h1; subst h2; rfl

def payloadLiftPos {S : ColoredMatrixSchema} (L P r : ℕ) (y : Fin r → Bool) {m : ℕ}
    (opos : Fin m → Option (OrigVertex S × OrigVertex S)) :
    Fin m → Option (PayloadTransferVertex S L P r y × PayloadTransferVertex S L P r y) :=
  fun s => (opos s).map fun p => (payloadRep L P r y p.1, payloadRep L P r y p.2)

lemma payloadLiftPos_empty {S : ColoredMatrixSchema} (L P r : ℕ) (y : Fin r → Bool) (m : ℕ) :
    payloadLiftPos (S := S) L P r y (emptyPos m) = emptyPos m := by
  funext s; rfl

lemma payloadLiftPos_update {S : ColoredMatrixSchema} (L P r : ℕ) (y : Fin r → Bool) {m : ℕ}
    (opos : Fin m → Option (OrigVertex S × OrigVertex S))
    (s : Fin m) (a b : OrigVertex S) :
    payloadLiftPos L P r y (Function.update opos s (some (a, b))) =
      Function.update (payloadLiftPos L P r y opos) s
        (some (payloadRep L P r y a, payloadRep L P r y b)) := by
  funext t
  by_cases h : t = s
  · subst h; simp [payloadLiftPos]
  · simp [payloadLiftPos, h]

private lemma exists_frequently_eq' {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ a : α, ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ f k = a := by
  by_contra hall
  push Not at hall
  choose bound hbound using hall
  let N : ℕ := Finset.univ.sup bound
  have hle : bound (f N) ≤ N := Finset.le_sup (f := bound) (Finset.mem_univ (f N))
  exact hbound (f N) N hle rfl

private lemma duplicatorWinsUncolored_step_equiv' {V₀ V₁ : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} {m : ℕ}
    {pos : Fin m → Option (V₀ × V₁)}
    (hwin : DuplicatorWinsUncolored G₀ G₁ m pos) (s : Fin m) :
    ∃ F : V₀ ≃ V₁, ∀ x : V₀,
      DuplicatorWinsUncolored G₀ G₁ m (Function.update pos s (some (x, F x))) := by
  have hchoose : ∀ n : ℕ, ∃ F : V₀ ≃ V₁,
      ∀ x : V₀, DuplicatorWinsNUncolored G₀ G₁ m n (Function.update pos s (some (x, F x))) :=
    fun n => (hwin (n + 1)).2 s
  choose Fseq hFseq using hchoose
  obtain ⟨F, hF⟩ := exists_frequently_eq' Fseq
  refine ⟨F, fun x n => ?_⟩
  obtain ⟨k, hnk, hFk⟩ := hF n
  rw [← hFk]
  exact DuplicatorWinsN_mono hnk (hFseq k x)

private lemma payload_paired_with_rep_same_color {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    {m : ℕ} (hm : 4 ≤ m)
    (tpos : Fin m → Option (PayloadTransferVertex S L P r y × PayloadTransferVertex S L P r y))
    (hwin : DuplicatorWinsUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
      (payloadTransferGraph G₁ L P r y hL hP hr) m tpos)
    (s : Fin m) (x : OrigVertex S) (z : PayloadTransferVertex S L P r y)
    (hs : tpos s = some (payloadRep L P r y x, z)) :
    ∃ x' : OrigVertex S, z = payloadRep L P r y x' ∧ x.color = x'.color := by
  cases x with
  | bit i u =>
      have hpres := fo4_preserved_unary hm tpos hwin s (payloadRep L P r y (.bit i u)) z hs
        (isBitRepFO i 0) (fun env env' h0 => by
          rw [eval_isBitRepFO_payload G₁ L P r y hL hP hr,
              eval_isBitRepFO_payload G₁ L P r y hL hP hr, h0])
      have h0 : (isBitRepFO i 0).eval (payloadTransferGraph G₀ L P r y hL hP hr)
          (fun _ => payloadRep L P r y (.bit i u)) :=
        (eval_isBitRepFO_payload G₀ L P r y hL hP hr i 0 _).mpr ⟨u, rfl⟩
      obtain ⟨u', hu'⟩ := (eval_isBitRepFO_payload G₁ L P r y hL hP hr i 0 _).mp (hpres.mp h0)
      exact ⟨.bit i u', hu', rfl⟩
  | triple j v =>
      have hpres := fo4_preserved_unary hm tpos hwin s (payloadRep L P r y (.triple j v)) z hs
        (isTripleRepFO L j 0) (fun env env' h0 => by
          rw [eval_isTripleRepFO_payload G₁ L P r y hL hP hr,
              eval_isTripleRepFO_payload G₁ L P r y hL hP hr, h0])
      have h0 : (isTripleRepFO L j 0).eval (payloadTransferGraph G₀ L P r y hL hP hr)
          (fun _ => payloadRep L P r y (.triple j v)) :=
        (eval_isTripleRepFO_payload G₀ L P r y hL hP hr j 0 _).mpr ⟨v, rfl⟩
      obtain ⟨v', hv'⟩ := (eval_isTripleRepFO_payload G₁ L P r y hL hP hr j 0 _).mp (hpres.mp h0)
      exact ⟨.triple j v', hv', rfl⟩

/-- **YES-direction (converse) transfer theorem** for `payloadTransferGraph` (`m ≥ 4`). -/
theorem payload_yes_transfer {S : ColoredMatrixSchema} (G₀ G₁ : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    {m : ℕ} (hm : 4 ≤ m) :
    DuplicatorWinsUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
      (payloadTransferGraph G₁ L P r y hL hP hr) m (emptyPos m) →
    DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m (emptyPos m) := by
  intro hwin0
  let PG₀ := payloadTransferGraph G₀ L P r y hL hP hr
  let PG₁ := payloadTransferGraph G₁ L P r y hL hP hr
  let Inv : (Fin m → Option (OrigVertex S × OrigVertex S)) → Prop :=
    fun opos => DuplicatorWinsUncolored PG₀ PG₁ m (payloadLiftPos L P r y opos)
  have hiso : ∀ opos, Inv opos →
      IsPartialIso G₀.toSimpleGraph G₁.toSimpleGraph OrigVertex.color OrigVertex.color opos := by
    intro opos hwin a b x z x' z' ha hb
    have ha' : payloadLiftPos L P r y opos a = some (payloadRep L P r y x, payloadRep L P r y x') := by
      simp [payloadLiftPos, ha]
    have hb' : payloadLiftPos L P r y opos b = some (payloadRep L P r y z, payloadRep L P r y z') := by
      simp [payloadLiftPos, hb]
    have heq_rep : payloadRep L P r y x = payloadRep L P r y z ↔
        payloadRep L P r y x' = payloadRep L P r y z' :=
      ((hwin 0) a b (payloadRep L P r y x) (payloadRep L P r y z)
        (payloadRep L P r y x') (payloadRep L P r y z') ha' hb').1
    have heq : x = z ↔ x' = z' := by
      constructor
      · intro h; exact payloadRep_injective L P r y (heq_rep.mp (congrArg (payloadRep L P r y) h))
      · intro h; exact payloadRep_injective L P r y (heq_rep.mpr (congrArg (payloadRep L P r y) h))
    obtain ⟨x'', hx'', hcolx⟩ := payload_paired_with_rep_same_color G₀ G₁ L P r y hL hP hr hm
      (payloadLiftPos L P r y opos) hwin a x (payloadRep L P r y x') ha'
    have hx'_eq : x' = x'' := payloadRep_injective L P r y hx''
    subst hx'_eq
    obtain ⟨z'', hz'', hcolz⟩ := payload_paired_with_rep_same_color G₀ G₁ L P r y hL hP hr hm
      (payloadLiftPos L P r y opos) hwin b z (payloadRep L P r y z') hb'
    have hz'_eq : z' = z'' := payloadRep_injective L P r y hz''
    subst hz'_eq
    refine ⟨heq, ?_, hcolx⟩
    by_cases hab : a = b
    · subst hab
      rw [ha] at hb
      injection hb with hpair
      have hxz : x = z := (Prod.mk.inj hpair).1
      have hxz' : x' = z' := (Prod.mk.inj hpair).2
      subst hxz; subst hxz'
      simp
    · cases x with
      | bit i u =>
          cases x' with
          | triple _ _ => simp [OrigVertex.color] at hcolx
          | bit i' u' =>
              have hi : i = i' := Sum.inl.inj hcolx
              subst hi
              cases z with
              | bit _ _ =>
                  cases z' with
                  | bit _ _ => simp
                  | triple _ _ => simp [OrigVertex.color] at hcolz
              | triple j v =>
                  cases z' with
                  | bit _ _ => simp [OrigVertex.color] at hcolz
                  | triple j' v' =>
                      have hj : j = j' := Sum.inr.inj hcolz
                      subst hj
                      simp only [ColoredMatrixGraph.toSimpleGraph_adj_bit_triple]
                      by_cases hinc : j ∈ S.incTriples i
                      · have hpres := fo4_preserved_binary hm (payloadLiftPos L P r y opos) hwin a b hab
                          (payloadRep L P r y (.bit i u)) (payloadRep L P r y (.triple j v))
                          (payloadRep L P r y (.bit i u')) (payloadRep L P r y (.triple j v'))
                          ha' hb' (origAdjFO L i j hinc 0 1)
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO_payload G₀ L P r y hL hP hr,
                                eval_origAdjFO_payload G₀ L P r y hL hP hr, h0, h1])
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO_payload G₁ L P r y hL hP hr,
                                eval_origAdjFO_payload G₁ L P r y hL hP hr, h0, h1])
                          (fun k => if k = 0 then payloadRep L P r y (.bit i u) else payloadRep L P r y (.triple j v))
                          (fun k => if k = 0 then payloadRep L P r y (.bit i u') else payloadRep L P r y (.triple j v'))
                          (by simp) (by simp) (by simp) (by simp)
                        rw [eval_origAdjFO_payload G₀ L P r y hL hP hr,
                            eval_origAdjFO_payload G₁ L P r y hL hP hr] at hpres
                        constructor
                        · intro hadj0
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj1⟩ := hpres.mp ⟨u, v, by simp [payloadRep], by simp [payloadRep], hadj0⟩
                          have hu_eq : u' = u₁ := by
                            simp only [↓reduceIte, payloadRep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with h'; injection h' with _ h2 _
                          have hv_eq : v' = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, payloadRep] at hv₁
                            injection hv₁ with h'; injection h' with _ h2
                          rwa [hu_eq, hv_eq]
                        · intro hadj1
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj0⟩ := hpres.mpr ⟨u', v', by simp [payloadRep], by simp [payloadRep], hadj1⟩
                          have hu_eq : u = u₁ := by
                            simp only [↓reduceIte, payloadRep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with h'; injection h' with _ h2 _
                          have hv_eq : v = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, payloadRep] at hv₁
                            injection hv₁ with h'; injection h' with _ h2
                          rwa [hu_eq, hv_eq]
                      · exact ⟨fun h => (hinc (G₀.adj_only_inc i u j v h)).elim,
                          fun h => (hinc (G₁.adj_only_inc i u' j v' h)).elim⟩
      | triple j v =>
          cases x' with
          | bit _ _ => simp [OrigVertex.color] at hcolx
          | triple j' v' =>
              have hj : j = j' := Sum.inr.inj hcolx
              subst hj
              cases z with
              | triple _ _ =>
                  cases z' with
                  | triple _ _ => simp
                  | bit _ _ => simp [OrigVertex.color] at hcolz
              | bit i u =>
                  cases z' with
                  | triple _ _ => simp [OrigVertex.color] at hcolz
                  | bit i' u' =>
                      have hi : i = i' := Sum.inl.inj hcolz
                      subst hi
                      simp only [ColoredMatrixGraph.toSimpleGraph_adj_triple_bit]
                      by_cases hinc : j ∈ S.incTriples i
                      · have hpres := fo4_preserved_binary hm (payloadLiftPos L P r y opos) hwin b a (Ne.symm hab)
                          (payloadRep L P r y (.bit i u)) (payloadRep L P r y (.triple j v))
                          (payloadRep L P r y (.bit i u')) (payloadRep L P r y (.triple j v'))
                          hb' ha' (origAdjFO L i j hinc 0 1)
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO_payload G₀ L P r y hL hP hr,
                                eval_origAdjFO_payload G₀ L P r y hL hP hr, h0, h1])
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO_payload G₁ L P r y hL hP hr,
                                eval_origAdjFO_payload G₁ L P r y hL hP hr, h0, h1])
                          (fun k => if k = 0 then payloadRep L P r y (.bit i u) else payloadRep L P r y (.triple j v))
                          (fun k => if k = 0 then payloadRep L P r y (.bit i u') else payloadRep L P r y (.triple j v'))
                          (by simp) (by simp) (by simp) (by simp)
                        rw [eval_origAdjFO_payload G₀ L P r y hL hP hr,
                            eval_origAdjFO_payload G₁ L P r y hL hP hr] at hpres
                        constructor
                        · intro hadj0
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj1⟩ := hpres.mp ⟨u, v, by simp [payloadRep], by simp [payloadRep], hadj0⟩
                          have hu_eq : u' = u₁ := by
                            simp only [↓reduceIte, payloadRep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with h'; injection h' with _ h2 _
                          have hv_eq : v' = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, payloadRep] at hv₁
                            injection hv₁ with h'; injection h' with _ h2
                          rwa [hu_eq, hv_eq]
                        · intro hadj1
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj0⟩ := hpres.mpr ⟨u', v', by simp [payloadRep], by simp [payloadRep], hadj1⟩
                          have hu_eq : u = u₁ := by
                            simp only [↓reduceIte, payloadRep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with h'; injection h' with _ h2 _
                          have hv_eq : v = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, payloadRep] at hv₁
                            injection hv₁ with h'; injection h' with _ h2
                          rwa [hu_eq, hv_eq]
                      · exact ⟨fun h => (hinc (G₀.adj_only_inc i u j v h)).elim,
                          fun h => (hinc (G₁.adj_only_inc i u' j v' h)).elim⟩
  have hstep : ∀ opos, Inv opos → ∀ s : Fin m,
      ∃ f : OrigVertex S ≃ OrigVertex S,
        ∀ x : OrigVertex S, Inv (Function.update opos s (some (x, f x))) := by
    intro opos hwin s
    obtain ⟨F, hF⟩ := duplicatorWinsUncolored_step_equiv' hwin s
    have hmap : ∀ v : OrigVertex S, ∃ v' : OrigVertex S,
        F (payloadRep L P r y v) = payloadRep L P r y v' := by
      intro v
      have hwin_v := hF (payloadRep L P r y v)
      obtain ⟨v', hv', _⟩ := payload_paired_with_rep_same_color G₀ G₁ L P r y hL hP hr hm
        (Function.update (payloadLiftPos L P r y opos) s
          (some (payloadRep L P r y v, F (payloadRep L P r y v))))
        hwin_v s v (F (payloadRep L P r y v)) (by simp)
      exact ⟨v', hv'⟩
    choose fFun hfFun using hmap
    have hfInj : Function.Injective fFun := by
      intro v₁ v₂ h
      apply payloadRep_injective L P r y
      apply F.injective
      rw [hfFun v₁, hfFun v₂, h]
    have hfBij : Function.Bijective fFun :=
      Finite.injective_iff_bijective.mp hfInj
    let f : OrigVertex S ≃ OrigVertex S := Equiv.ofBijective fFun hfBij
    refine ⟨f, fun x => ?_⟩
    dsimp only [Inv]
    rw [payloadLiftPos_update]
    have hfx : payloadRep L P r y (f x) = F (payloadRep L P r y x) := (hfFun x).symm
    rw [hfx]
    exact hF (payloadRep L P r y x)
  exact DuplicatorWins_of_invariant Inv hiso hstep
    (by simpa [Inv, payloadLiftPos_empty] using hwin0)

/-- Combined two-sided `(k + 1)`-pair bijective pebble game equivalence for
`payloadTransferGraph` (all `m ≥ 4`). -/
theorem payload_wl_transfer_iff {S : ColoredMatrixSchema} (G₀ G₁ : ColoredMatrixGraph S)
    (L P r : ℕ) (y : Fin r → Bool)
    (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (hr : 1 ≤ r)
    {m : ℕ} (hm : 4 ≤ m) :
    DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph
      OrigVertex.color OrigVertex.color m (emptyPos m) ↔
    DuplicatorWinsUncolored (payloadTransferGraph G₀ L P r y hL hP hr)
      (payloadTransferGraph G₁ L P r y hL hP hr) m (emptyPos m) :=
  ⟨payload_no_transfer G₀ G₁ L P r y hL hP hr m,
   payload_yes_transfer G₀ G₁ L P r y hL hP hr hm⟩

end PayloadYESTransfer

end WlTransfer

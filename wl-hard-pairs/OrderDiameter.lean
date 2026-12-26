module
public import Defs
public import TransferGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Exact Order Decomposition, Linear Size Bound, and Logarithmic Diameter

This file proves:
1. Exact vertex-count decomposition `transferVertex_card_eq`:
   `Fintype.card (TransferVertex S L P) = baseOrder S L + P`, showing that arbitrary
   heap padding `P ≥ 3` hits every integer order `m ≥ baseOrder S L + 3`.
2. Explicit linear size bounds `baseOrder_le_bitClass_tripleClass`, `baseOrder_le_linear`,
   and `transferVertex_card_le` in terms of `L`, `Fintype.card S.BitClass`,
   `Fintype.card S.TripleClass`, and `Fintype.card (OrigVertex S)`.
3. Logarithmic depth bounds for balanced binary trees (`mkBalTree_depth_le`) and the
   binary padding heap (`heap_dist_header_le`).
4. Logarithmic walk-length and diameter bounds (`dist_to_header_le`,
   `transferGraph_diameter_le`, `transferGraph_dist_le`): every pair of vertices in
   `transferGraph G L P hL hP` is at distance at most
   `40 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 4 * L + 120`.
-/

@[expose] public section

namespace WlTransfer

/-! ### Balanced Binary Tree Cardinality and Schema Double Counting -/

lemma card_binNode_leaf (k : ℕ) : Fintype.card (BinNode (.leaf k)) = 1 := by
  rw [Fintype.card_congr (BinNode.equivLeaf k), Fintype.card_unit]

lemma card_binNode_branch (l r : BinTree) :
    Fintype.card (BinNode (.branch l r)) =
      1 + Fintype.card (BinNode l) + Fintype.card (BinNode r) := by
  rw [Fintype.card_congr (BinNode.equivBranch l r)]
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

lemma card_binNode_mkBalTree_of_pos (start len : ℕ) (hlen : 1 ≤ len) :
    Fintype.card (BinNode (mkBalTree start len)) = 2 * len - 1 := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      by_cases h : n ≤ 1
      · have hn : n = 1 := by omega
        subst hn
        rw [mkBalTree_of_le_one (le_refl 1), card_binNode_leaf]
      · rw [mkBalTree_of_not_le_one h, card_binNode_branch]
        have h1 := ih (n / 2) (Nat.div_lt_self (by omega) (by omega)) start (by omega)
        have h2 := ih (n - n / 2) (Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega)))
          (start + n / 2) (by omega)
        omega

lemma card_binNode_mkBalTree_le (start len : ℕ) :
    Fintype.card (BinNode (mkBalTree start len)) ≤ 2 * len + 1 := by
  by_cases h : len = 0
  · subst h
    rw [mkBalTree_of_le_one (Nat.zero_le 1), card_binNode_leaf]
  · have hpos : 1 ≤ len := by omega
    rw [card_binNode_mkBalTree_of_pos start len hpos]
    omega

lemma sum_incTriples_length (S : ColoredMatrixSchema) :
    ∑ i : S.BitClass, (S.incTriples i).length = 3 * Fintype.card S.TripleClass := by
  have hlen : ∀ i : S.BitClass,
      (S.incTriples i).length =
        ∑ j : S.TripleClass, if j ∈ S.incTriples i then 1 else 0 := by
    intro i
    rw [← List.toFinset_card_of_nodup (S.hIncTriplesNodup i)]
    have hset : (S.incTriples i).toFinset =
        Finset.univ.filter (fun j : S.TripleClass => j ∈ S.incTriples i) := by
      ext j
      simp
    rw [hset, Finset.card_filter]
  simp_rw [hlen]
  rw [Finset.sum_comm]
  have htriple : ∀ j : S.TripleClass,
      (∑ i : S.BitClass, if j ∈ S.incTriples i then 1 else 0) = 3 := by
    intro j
    rw [← Finset.card_filter]
    have hset : Finset.univ.filter (fun i : S.BitClass => j ∈ S.incTriples i) =
        Finset.univ.image (S.incBits j) := by
      ext i
      simp [S.hIncConsistent]
    rw [hset, Finset.card_image_of_injective _ (S.hIncBitsInj j), Finset.card_univ,
      Fintype.card_fin]
  simp_rw [htriple]
  simp [Nat.mul_comm]

lemma card_origVertex_ge (S : ColoredMatrixSchema) :
    Fintype.card S.BitClass + 4 * Fintype.card S.TripleClass ≤ Fintype.card (OrigVertex S) := by
  rw [Fintype.card_congr (OrigVertex.equivSum S), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin]
  have hbit : Fintype.card S.BitClass ≤ ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i)) := by
    calc
      Fintype.card S.BitClass = ∑ _i : S.BitClass, 1 := by simp
      _ ≤ ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Fintype.card_fin]
          exact S.bitSize_pos i
  omega

/-! ### Exact Order Decomposition and Linear Size Bound -/

/-- Exact count of non-heap vertices in `TransferVertex S L P` (independent of `P`). -/
noncomputable def baseOrder (S : ColoredMatrixSchema) (L : ℕ) : ℕ :=
  38 +
  Fintype.card (BinNode (masterTree S)) +
  Fintype.card (Σ u : { u : BinNode (masterTree S) // u ≠ .root }, Fin (parentLinkLen u.1 - 1)) +
  Fintype.card { i : S.BitClass // S.bitSize i = 1 } +
  Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) × Fin 11) +
  Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) × BinNode (portTree S i)) +
  Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) ×
    Σ p : { p : BinNode (portTree S i) // p ≠ .root }, Fin (parentLinkLen p.1 - 1)) +
  Fintype.card (Σ i : { i : S.BitClass // (S.incTriples i).length = 0 },
    Fin (S.bitSize i.1) × Fin 2) +
  Fintype.card (S.TripleClass × Fin 4) +
  Fintype.card (S.TripleClass × Fin 4 × Fin 3 × Fin (L - 1))

/-- Exact order decomposition: `|TransferVertex S L P| = baseOrder S L + P`. -/
theorem transferVertex_card_eq (S : ColoredMatrixSchema) (L P : ℕ) :
    Fintype.card (TransferVertex S L P) = baseOrder S L + P := by
  rw [Fintype.card_congr (TransferVertex.equivSum S L P)]
  unfold TransferVertex.SumRep baseOrder
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Linear bound on `baseOrder S L` in terms of `|S.BitClass|` and `|S.TripleClass|`. -/
theorem baseOrder_le_bitClass_tripleClass (S : ColoredMatrixSchema) (L : ℕ) :
    baseOrder S L ≤
      67 * Fintype.card S.BitClass + (12 * L + 124) * Fintype.card S.TripleClass + 38 := by
  have hmaster : Fintype.card (BinNode (masterTree S)) ≤ 2 * Fintype.card S.BitClass := by
    unfold masterTree
    rw [card_binNode_mkBalTree_of_pos 0 (Fintype.card S.BitClass) Fintype.card_pos]
    omega
  have hmasterEdge :
      Fintype.card (Σ u : { u : BinNode (masterTree S) // u ≠ .root },
        Fin (parentLinkLen u.1 - 1)) ≤ 18 * Fintype.card S.BitClass := by
    rw [Fintype.card_sigma]
    calc
      ∑ u : { u : BinNode (masterTree S) // u ≠ .root }, Fintype.card (Fin (parentLinkLen u.1 - 1))
          ≤ ∑ _u : { u : BinNode (masterTree S) // u ≠ .root }, 9 := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Fintype.card_fin]
            have := parentLinkLen_le_ten u.1
            omega
      _ = Fintype.card { u : BinNode (masterTree S) // u ≠ .root } * 9 := by simp
      _ ≤ Fintype.card (BinNode (masterTree S)) * 9 := by
            exact Nat.mul_le_mul_right 9 (Fintype.card_subtype_le _)
      _ ≤ (2 * Fintype.card S.BitClass) * 9 := Nat.mul_le_mul_right 9 hmaster
      _ = 18 * Fintype.card S.BitClass := by omega
  have hfiller : Fintype.card { i : S.BitClass // S.bitSize i = 1 } ≤ Fintype.card S.BitClass :=
    Fintype.card_subtype_le _
  have hbitLink :
      Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) × Fin 11) ≤
        22 * Fintype.card S.BitClass := by
    rw [Fintype.card_sigma]
    calc
      ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i) × Fin 11)
          ≤ ∑ _i : S.BitClass, 22 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            have := S.bitSize_le_two i
            omega
      _ = 22 * Fintype.card S.BitClass := by simp [Nat.mul_comm]
  have hportNode :
      Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) × BinNode (portTree S i)) ≤
        2 * Fintype.card S.BitClass + 12 * Fintype.card S.TripleClass := by
    rw [Fintype.card_sigma]
    have hsum :
        ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i) × BinNode (portTree S i)) ≤
          ∑ i : S.BitClass, (2 + 4 * (S.incTriples i).length) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.card_prod, Fintype.card_fin]
      have h1 := S.bitSize_le_two i
      have h2 := card_binNode_mkBalTree_le 0 (S.incTriples i).length
      change S.bitSize i * Fintype.card (BinNode (mkBalTree 0 (S.incTriples i).length)) ≤ _
      calc
        S.bitSize i * Fintype.card (BinNode (mkBalTree 0 (S.incTriples i).length))
            ≤ 2 * (2 * (S.incTriples i).length + 1) := Nat.mul_le_mul h1 h2
        _ = 2 + 4 * (S.incTriples i).length := by omega
    calc
      ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i) × BinNode (portTree S i))
          ≤ ∑ i : S.BitClass, (2 + 4 * (S.incTriples i).length) := hsum
      _ = (∑ _i : S.BitClass, 2) + 4 * ∑ i : S.BitClass, (S.incTriples i).length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * Fintype.card S.BitClass + 12 * Fintype.card S.TripleClass := by
            rw [sum_incTriples_length]
            simp [Nat.mul_comm]
            omega
  have hportEdge :
      Fintype.card (Σ i : S.BitClass, Fin (S.bitSize i) ×
        Σ p : { p : BinNode (portTree S i) // p ≠ .root }, Fin (parentLinkLen p.1 - 1)) ≤
        18 * Fintype.card S.BitClass + 108 * Fintype.card S.TripleClass := by
    rw [Fintype.card_sigma]
    have hsum :
        ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i) ×
          Σ p : { p : BinNode (portTree S i) // p ≠ .root }, Fin (parentLinkLen p.1 - 1)) ≤
          ∑ i : S.BitClass, (18 + 36 * (S.incTriples i).length) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
      have hinner :
          ∑ p : { p : BinNode (portTree S i) // p ≠ .root },
              Fintype.card (Fin (parentLinkLen p.1 - 1)) ≤
            9 * (2 * (S.incTriples i).length + 1) := by
        calc
          ∑ p : { p : BinNode (portTree S i) // p ≠ .root },
              Fintype.card (Fin (parentLinkLen p.1 - 1))
              ≤ ∑ _p : { p : BinNode (portTree S i) // p ≠ .root }, 9 := by
                refine Finset.sum_le_sum fun p _ => ?_
                rw [Fintype.card_fin]
                have := parentLinkLen_le_ten p.1
                omega
          _ = Fintype.card { p : BinNode (portTree S i) // p ≠ .root } * 9 := by simp
          _ ≤ Fintype.card (BinNode (portTree S i)) * 9 :=
                Nat.mul_le_mul_right 9 (Fintype.card_subtype_le _)
          _ ≤ (2 * (S.incTriples i).length + 1) * 9 :=
                Nat.mul_le_mul_right 9 (card_binNode_mkBalTree_le 0 (S.incTriples i).length)
          _ = 9 * (2 * (S.incTriples i).length + 1) := by omega
      calc
        S.bitSize i *
            ∑ p : { p : BinNode (portTree S i) // p ≠ .root },
              Fintype.card (Fin (parentLinkLen p.1 - 1))
            ≤ 2 * (9 * (2 * (S.incTriples i).length + 1)) :=
              Nat.mul_le_mul (S.bitSize_le_two i) hinner
        _ = 18 + 36 * (S.incTriples i).length := by omega
    calc
      ∑ i : S.BitClass, Fintype.card (Fin (S.bitSize i) ×
          Σ p : { p : BinNode (portTree S i) // p ≠ .root }, Fin (parentLinkLen p.1 - 1))
          ≤ ∑ i : S.BitClass, (18 + 36 * (S.incTriples i).length) := hsum
      _ = (∑ _i : S.BitClass, 18) + 36 * ∑ i : S.BitClass, (S.incTriples i).length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 18 * Fintype.card S.BitClass + 108 * Fintype.card S.TripleClass := by
            rw [sum_incTriples_length]
            simp [Nat.mul_comm]
            omega
  have hbitLeaf :
      Fintype.card (Σ i : { i : S.BitClass // (S.incTriples i).length = 0 },
        Fin (S.bitSize i.1) × Fin 2) ≤ 4 * Fintype.card S.BitClass := by
    rw [Fintype.card_sigma]
    calc
      ∑ i : { i : S.BitClass // (S.incTriples i).length = 0 },
          Fintype.card (Fin (S.bitSize i.1) × Fin 2)
          ≤ ∑ _i : { i : S.BitClass // (S.incTriples i).length = 0 }, 4 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            have := S.bitSize_le_two i.1
            omega
      _ = Fintype.card { i : S.BitClass // (S.incTriples i).length = 0 } * 4 := by simp
      _ ≤ Fintype.card S.BitClass * 4 := Nat.mul_le_mul_right 4 (Fintype.card_subtype_le _)
      _ = 4 * Fintype.card S.BitClass := by omega
  have htc : Fintype.card (S.TripleClass × Fin 4) = 4 * Fintype.card S.TripleClass := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have harm :
      Fintype.card (S.TripleClass × Fin 4 × Fin 3 × Fin (L - 1)) ≤
        12 * L * Fintype.card S.TripleClass := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hL : L - 1 ≤ L := Nat.sub_le L 1
    calc
      Fintype.card S.TripleClass * (4 * (3 * (L - 1)))
          = 12 * (L - 1) * Fintype.card S.TripleClass := by ring
      _ ≤ 12 * L * Fintype.card S.TripleClass := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hL)
  unfold baseOrder
  have hsum_all := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 38) hmaster)
        hmasterEdge) hfiller) hbitLink) hportNode) hportEdge) hbitLeaf) (le_of_eq htc)) harm
  calc
    baseOrder S L
        ≤ 38 + 2 * Fintype.card S.BitClass + 18 * Fintype.card S.BitClass +
            Fintype.card S.BitClass + 22 * Fintype.card S.BitClass +
            (2 * Fintype.card S.BitClass + 12 * Fintype.card S.TripleClass) +
            (18 * Fintype.card S.BitClass + 108 * Fintype.card S.TripleClass) +
            4 * Fintype.card S.BitClass + 4 * Fintype.card S.TripleClass +
            12 * L * Fintype.card S.TripleClass := hsum_all
    _ = 67 * Fintype.card S.BitClass + (12 * L + 124) * Fintype.card S.TripleClass + 38 := by
          ring

/-- Clean linear bound on `baseOrder S L` in terms of `Fintype.card (OrigVertex S)`. -/
theorem baseOrder_le_linear (S : ColoredMatrixSchema) (L : ℕ) :
    baseOrder S L ≤ (3 * L + 67) * Fintype.card (OrigVertex S) + 38 := by
  have h1 := baseOrder_le_bitClass_tripleClass S L
  have h2 := card_origVertex_ge S
  have h3 : 67 * Fintype.card S.BitClass + (12 * L + 124) * Fintype.card S.TripleClass ≤
      (3 * L + 67) * (Fintype.card S.BitClass + 4 * Fintype.card S.TripleClass) := by
    have hB : 67 * Fintype.card S.BitClass ≤ (3 * L + 67) * Fintype.card S.BitClass :=
      Nat.mul_le_mul_right _ (by omega)
    have hT : (12 * L + 124) * Fintype.card S.TripleClass ≤
        (3 * L + 67) * (4 * Fintype.card S.TripleClass) := by
      have : 12 * L + 124 ≤ (3 * L + 67) * 4 := by omega
      calc
        (12 * L + 124) * Fintype.card S.TripleClass
            ≤ (3 * L + 67) * 4 * Fintype.card S.TripleClass := Nat.mul_le_mul_right _ this
        _ = (3 * L + 67) * (4 * Fintype.card S.TripleClass) := by ring
    calc
      67 * Fintype.card S.BitClass + (12 * L + 124) * Fintype.card S.TripleClass
          ≤ (3 * L + 67) * Fintype.card S.BitClass +
              (3 * L + 67) * (4 * Fintype.card S.TripleClass) := Nat.add_le_add hB hT
      _ = (3 * L + 67) * (Fintype.card S.BitClass + 4 * Fintype.card S.TripleClass) := by ring
  calc
    baseOrder S L
        ≤ 67 * Fintype.card S.BitClass + (12 * L + 124) * Fintype.card S.TripleClass + 38 := h1
    _ ≤ (3 * L + 67) * (Fintype.card S.BitClass + 4 * Fintype.card S.TripleClass) + 38 :=
          Nat.add_le_add_right h3 38
    _ ≤ (3 * L + 67) * Fintype.card (OrigVertex S) + 38 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) 38

/-- Corollary: `|TransferVertex S L P| ≤ (3 * L + 67) * |OrigVertex S| + P + 38`. -/
theorem transferVertex_card_le (S : ColoredMatrixSchema) (L P : ℕ) :
    Fintype.card (TransferVertex S L P) ≤
      (3 * L + 67) * Fintype.card (OrigVertex S) + P + 38 := by
  rw [transferVertex_card_eq]
  have := baseOrder_le_linear S L
  omega

/-! ### Logarithmic Depth of Balanced Trees and Binary Heap -/

lemma BinNode.depth_cast {t₁ t₂ : BinTree} (h : t₁ = t₂) (u : BinNode t₁) :
    (cast (congrArg BinNode h) u).depth = u.depth := by
  subst h; rfl

/-- Exact ceiling-log depth bound for `mkBalTree start len` (`1 ≤ len`). -/
theorem mkBalTree_depth_le_clog (start len : ℕ) (hlen : 1 ≤ len)
    (u : BinNode (mkBalTree start len)) :
    u.depth ≤ Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing start with
  | ind n ih =>
      by_cases h : n ≤ 1
      · have ht : mkBalTree start n = .leaf start := mkBalTree_of_le_one h
        have hu : u = .root := BinNode.eq_root_of_eq_leaf ht u
        subst hu
        simp [BinNode.depth]
      · have ht : mkBalTree start n =
            .branch (mkBalTree start (n / 2)) (mkBalTree (start + n / 2) (n - n / 2)) :=
          mkBalTree_of_not_le_one h
        let u₀ : BinNode (.branch (mkBalTree start (n / 2))
            (mkBalTree (start + n / 2) (n - n / 2))) :=
          cast (congrArg BinNode ht) u
        have hdep : u₀.depth = u.depth := BinNode.depth_cast ht u
        have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
          have := Nat.clog_of_one_lt (b := 2) (n := n) (by omega) (by omega)
          simpa using this
        rw [← hdep, hclog]
        cases u₀ with
        | root => simp [BinNode.depth]
        | left w =>
            simp only [BinNode.depth]
            have hw := ih (n / 2) (Nat.div_lt_self (by omega) (by omega)) start (by omega) w
            have hmono : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            omega
        | right w =>
            simp only [BinNode.depth]
            have hw := ih (n - n / 2)
              (Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega)))
              (start + n / 2) (by omega) w
            have hmono : Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            omega

/-- Logarithmic depth bound for `mkBalTree start len` (`1 ≤ len`). -/
theorem mkBalTree_depth_le (start len : ℕ) (hlen : 1 ≤ len)
    (u : BinNode (mkBalTree start len)) :
    u.depth ≤ Nat.log 2 len + 1 := by
  have h1 := mkBalTree_depth_le_clog start len hlen u
  have h2 : Nat.clog 2 len ≤ Nat.log 2 len + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega)]
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) len)
  omega

lemma mkBalTree_depth_le_all (start len : ℕ) (u : BinNode (mkBalTree start len)) :
    u.depth ≤ Nat.log 2 len + 1 := by
  by_cases h : len = 0
  · subst h
    have ht : mkBalTree start 0 = .leaf start := mkBalTree_of_le_one (Nat.zero_le 1)
    have hu : u = .root := BinNode.eq_root_of_eq_leaf ht u
    subst hu
    simp [BinNode.depth]
  · exact mkBalTree_depth_le start len (by omega) u

lemma binNodeDist_le_ten_mul_depth {t : BinTree} (u : BinNode t) :
    binNodeDist u ≤ 10 * u.depth := by
  induction hd : u.depth using Nat.strong_induction_on generalizing u with
  | ind d ih =>
      by_cases hu : u = .root
      · subst hu; simp [binNodeDist]
      · rw [binNodeDist_of_ne_root u hu]
        have hdp := BinNode.depth_parent u hu
        have hih := ih (u.parent hu).depth (by omega) (u.parent hu) rfl
        have hlen := parentLinkLen_le_ten u
        omega

lemma heapDepth_eq_log (n : ℕ) : heapDepth n = Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
      cases k with
      | zero => simp [heapDepth_zero]
      | succ m =>
          have hstep : heapDepth (m + 1) = heapDepth (m / 2) + 1 := by
            rw [heapDepth]
          rw [hstep, ih (m / 2) (by omega)]
          have hdiv : m / 2 + 1 = (m + 2) / 2 := by omega
          rw [hdiv, show m + 1 + 1 = m + 2 by omega]
          have hlog : Nat.log 2 (m + 2) = Nat.log 2 ((m + 2) / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) (by omega)
          omega

/-! ### Skeleton Walks and Logarithmic Diameter -/

/-- Every non-triple vertex has a skeleton walk to `.header` of length at most `skelDepth x`. -/
lemma walk_to_header_of_nonTriple {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    ∀ (x : TransferVertex S L P),
      (∀ j v, x ≠ .tripleCenter j v) →
      (∀ j v r t, x ≠ .arm j v r t) →
      ∃ w : (transferGraph G L P hL hP).Walk x .header, w.length ≤ skelDepth x := by
  intro x
  induction hd : skelDepth x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
      intro hnt hna
      cases hpar : skelParent x with
      | none =>
          cases x with
          | header => exact ⟨SimpleGraph.Walk.nil, by simp⟩
          | tripleCenter j v => exact (hnt j v rfl).elim
          | headerLeaf => simp [skelParent] at hpar
          | headerLeafLink _ => simp [skelParent] at hpar; split_ifs at hpar
          | headerMasterLink _ => simp [skelParent] at hpar; split_ifs at hpar
          | heap _ => simp [skelParent] at hpar; split_ifs at hpar
          | masterNode _ => simp [skelParent] at hpar; split_ifs at hpar
          | masterEdge _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | anchorFiller _ _ => simp [skelParent] at hpar
          | bitLink _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | portNode _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | portEdge _ _ _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
          | bitLeaf _ _ _ _ => simp [skelParent] at hpar
          | arm j v r t => exact (hna j v r t rfl).elim
      | some y =>
          have hlt : skelDepth y < d := hd ▸ skelDepth_parent_lt hpar
          have hadj : (transferGraph G L P hL hP).Adj x y := Or.inl hpar
          have hynt : ∀ j v, y ≠ .tripleCenter j v := by
            intro j v hy; subst hy
            cases x <;> simp only [skelParent] at hpar
            all_goals try split_ifs at hpar
            all_goals simp at hpar
            exact hna _ _ _ _ rfl
          have hyna : ∀ j v r t, y ≠ .arm j v r t := by
            intro j v r t hy; subst hy
            cases x <;> simp only [skelParent] at hpar
            all_goals try split_ifs at hpar
            all_goals simp at hpar
            exact hna _ _ _ _ rfl
          obtain ⟨wy, hwy⟩ := ih (skelDepth y) hlt y rfl hynt hyna
          exact ⟨SimpleGraph.Walk.cons hadj wy, by simp; omega⟩

/-- Every heap vertex `.heap p` has a walk to `.header` of length at most
`Nat.log 2 (p.val + 1) + 1`. -/
theorem heap_dist_header_le {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) (p : Fin P) :
    ∃ w : (transferGraph G L P hL hP).Walk (.heap p) .header,
      w.length ≤ Nat.log 2 (p.val + 1) + 1 := by
  obtain ⟨w, hw⟩ := walk_to_header_of_nonTriple G L P hL hP (.heap p) (by simp) (by simp)
  refine ⟨w, ?_⟩
  simpa [skelDepth, heapDepth_eq_log] using hw

/-- Walk from an arm vertex `.arm j v r t` back to its `.tripleCenter j v` of length `≤ t.val + 1`. -/
lemma walk_arm_to_tripleCenter {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1)) :
    ∃ w : (transferGraph G L P hL hP).Walk (.arm j v r t) (.tripleCenter j v),
      w.length ≤ t.val + 1 := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
      have hadj : (transferGraph G L P hL hP).Adj (.arm j v r ⟨0, hk⟩) (.tripleCenter j v) :=
        Or.inl (by simp [skelParent])
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
  | succ m ih =>
      have hadj : (transferGraph G L P hL hP).Adj
          (.arm j v r ⟨m + 1, hk⟩) (.arm j v r ⟨m, by omega⟩) :=
        Or.inl (by simp [skelParent])
      obtain ⟨w, hw⟩ := ih (by omega)
      exact ⟨SimpleGraph.Walk.cons hadj w, by simp; omega⟩

lemma card_bitClass_le_transferVertex (S : ColoredMatrixSchema) (L P : ℕ) :
    Fintype.card S.BitClass ≤ Fintype.card (TransferVertex S L P) := by
  refine Fintype.card_le_of_injective
    (fun i : S.BitClass => TransferVertex.masterNode (L := L) (P := P) (anchorNode S i)) ?_
  intro i₁ i₂ h
  injection h with h'
  exact anchorNode_injective S h'

lemma incTriples_length_le_transferVertex (S : ColoredMatrixSchema) (L P : ℕ) (i : S.BitClass) :
    (S.incTriples i).length ≤ Fintype.card (TransferVertex S L P) := by
  by_cases h0 : (S.incTriples i).length = 0
  · omega
  · have hpos : 1 ≤ (S.incTriples i).length := by omega
    have hcard : Fintype.card (BinNode (portTree S i)) = 2 * (S.incTriples i).length - 1 :=
      card_binNode_mkBalTree_of_pos 0 (S.incTriples i).length hpos
    have hinj : Fintype.card (BinNode (portTree S i)) ≤ Fintype.card (TransferVertex S L P) := by
      refine Fintype.card_le_of_injective
        (fun p : BinNode (portTree S i) =>
          TransferVertex.portNode (L := L) (P := P) i ⟨0, S.bitSize_pos i⟩ p) ?_
      intro p₁ p₂ h
      cases h
      rfl
    omega

lemma binNodeDist_masterTree_le (S : ColoredMatrixSchema) (L P : ℕ)
    (u : BinNode (masterTree S)) :
    binNodeDist u ≤ 10 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 10 := by
  have h1 := binNodeDist_le_ten_mul_depth u
  have h2 : u.depth ≤ Nat.log 2 (Fintype.card S.BitClass) + 1 :=
    mkBalTree_depth_le 0 (Fintype.card S.BitClass) Fintype.card_pos u
  have h3 : Nat.log 2 (Fintype.card S.BitClass) ≤
      Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) :=
    Nat.log_mono_right (by have := card_bitClass_le_transferVertex S L P; omega)
  omega

lemma binNodeDist_portTree_le (S : ColoredMatrixSchema) (L P : ℕ) (i : S.BitClass)
    (p : BinNode (portTree S i)) :
    binNodeDist p ≤ 10 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 10 := by
  have h1 := binNodeDist_le_ten_mul_depth p
  have h2 : p.depth ≤ Nat.log 2 (S.incTriples i).length + 1 :=
    mkBalTree_depth_le_all 0 (S.incTriples i).length p
  have h3 : Nat.log 2 (S.incTriples i).length ≤
      Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) :=
    Nat.log_mono_right (by have := incTriples_length_le_transferVertex S L P i; omega)
  omega

/-- Every vertex in `transferGraph G L P hL hP` has a walk to `.header` of length at most
`20 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 2 * L + 60`. -/
theorem dist_to_header_le {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (x : TransferVertex S L P) :
    ∃ w : (transferGraph G L P hL hP).Walk x .header,
      w.length ≤ 20 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 2 * L + 60 := by
  let logM := Nat.log 2 (Fintype.card (TransferVertex S L P) + 2)
  have hport : ∀ (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i)),
      ∃ w : (transferGraph G L P hL hP).Walk (.portNode i u p) .header,
        w.length ≤ 20 * logM + 52 := by
    intro i u p
    obtain ⟨w, hw⟩ := walk_to_header_of_nonTriple G L P hL hP (.portNode i u p) (by simp) (by simp)
    have h1 := binNodeDist_masterTree_le S L P (anchorNode S i)
    have h2 := binNodeDist_portTree_le S L P i p
    refine ⟨w, ?_⟩
    simp only [skelDepth] at hw
    omega
  have htriple : ∀ (j : S.TripleClass) (v : Fin 4),
      ∃ w : (transferGraph G L P hL hP).Walk (.tripleCenter j v) .header,
        w.length ≤ 20 * logM + L + 52 := by
    intro j v
    obtain ⟨u, hu, _⟩ := G.existsUnique_bit0_adj j v
    have hL2 : 2 ≤ L - 1 := by rcases hL.2 with rfl | h <;> omega
    let tip : Fin (L - 1) := ⟨L - 2, by omega⟩
    obtain ⟨w1, hw1⟩ := walk_arm_to_tripleCenter G L P hL hP j v 0 tip
    have hcross : crossEdge G L P
        (.portNode (S.incBits j 0) u
          (portLeafNode S (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0)))
        (.arm j v 0 tip) :=
      ⟨by dsimp [tip]; omega, rfl, rfl, hu⟩
    have hadj : (transferGraph G L P hL hP).Adj (.arm j v 0 tip)
        (.portNode (S.incBits j 0) u
          (portLeafNode S (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0))) :=
      Or.inr (Or.inr (Or.inr hcross))
    obtain ⟨w2, hw2⟩ :=
      hport (S.incBits j 0) u (portLeafNode S (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0))
    refine ⟨w1.reverse.append (SimpleGraph.Walk.cons hadj w2), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons]
    dsimp [tip] at hw1
    omega
  cases x with
  | header =>
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | headerLeaf =>
      obtain ⟨w, hw⟩ := walk_to_header_of_nonTriple G L P hL hP .headerLeaf (by simp) (by simp)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | headerLeafLink t =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.headerLeafLink t) (by simp) (by simp)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | headerMasterLink t =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.headerMasterLink t) (by simp) (by simp)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | heap p =>
      obtain ⟨w, hw⟩ := heap_dist_header_le G L P hL hP p
      have hP_le : P ≤ Fintype.card (TransferVertex S L P) := by
        rw [transferVertex_card_eq]; omega
      have hlog : Nat.log 2 (p.val + 1) ≤ logM :=
        Nat.log_mono_right (by omega)
      exact ⟨w, by omega⟩
  | masterNode u =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.masterNode u) (by simp) (by simp)
      have h1 := binNodeDist_masterTree_le S L P u
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | masterEdge u hu t =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.masterEdge u hu t) (by simp) (by simp)
      have h1 := binNodeDist_masterTree_le S L P (u.parent hu)
      have hlen := parentLinkLen_le_ten u
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | anchorFiller i h1 =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.anchorFiller i h1) (by simp) (by simp)
      have hd := binNodeDist_masterTree_le S L P (anchorNode S i)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | bitLink i u t =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.bitLink i u t) (by simp) (by simp)
      have hd := binNodeDist_masterTree_le S L P (anchorNode S i)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | portNode i u p =>
      obtain ⟨w, hw⟩ := hport i u p
      exact ⟨w, by omega⟩
  | portEdge i u p hp t =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.portEdge i u p hp t) (by simp) (by simp)
      have h1 := binNodeDist_masterTree_le S L P (anchorNode S i)
      have h2 := binNodeDist_portTree_le S L P i p
      have hdist := binNodeDist_of_ne_root p hp
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | bitLeaf i u h0 b =>
      obtain ⟨w, hw⟩ :=
        walk_to_header_of_nonTriple G L P hL hP (.bitLeaf i u h0 b) (by simp) (by simp)
      have hd := binNodeDist_masterTree_le S L P (anchorNode S i)
      refine ⟨w, ?_⟩; simp only [skelDepth] at hw; omega
  | tripleCenter j v =>
      obtain ⟨w, hw⟩ := htriple j v
      exact ⟨w, by omega⟩
  | arm j v r t =>
      obtain ⟨w1, hw1⟩ := walk_arm_to_tripleCenter G L P hL hP j v r t
      obtain ⟨w2, hw2⟩ := htriple j v
      refine ⟨w1.append w2, ?_⟩
      simp only [SimpleGraph.Walk.length_append]
      omega

/-- Logarithmic diameter theorem (walk form): any two vertices `x y` in
`transferGraph G L P hL hP` are joined by a walk of length at most
`40 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 4 * L + 120`. -/
theorem transferGraph_diameter_le {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (x y : TransferVertex S L P) :
    ∃ w : (transferGraph G L P hL hP).Walk x y,
      w.length ≤ 40 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 4 * L + 120 := by
  obtain ⟨wx, hwx⟩ := dist_to_header_le G L P hL hP x
  obtain ⟨wy, hwy⟩ := dist_to_header_le G L P hL hP y
  refine ⟨wx.append wy.reverse, ?_⟩
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-- Logarithmic diameter theorem (`SimpleGraph.dist` form): for all `x y`,
`(transferGraph G L P hL hP).dist x y ≤ 40 * Nat.log 2 (|V| + 2) + 4 * L + 120`. -/
theorem transferGraph_dist_le {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (x y : TransferVertex S L P) :
    (transferGraph G L P hL hP).dist x y ≤
      40 * Nat.log 2 (Fintype.card (TransferVertex S L P) + 2) + 4 * L + 120 := by
  obtain ⟨w, hw⟩ := transferGraph_diameter_le G L P hL hP x y
  exact le_trans (SimpleGraph.dist_le w) hw

end WlTransfer

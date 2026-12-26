module
public import Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option

/-!
# Linear-Size Subcubic Bipartite Transfer Graph

This file implements the "Simpler linear transfer" from a `ColoredMatrixGraph S`
to an uncolored, connected, bipartite, subcubic (`Δ ≤ 3`) simple graph
`transferGraph G L P hL hP` of girth at least `2 * L` on a shared vertex type
`TransferVertex S L P` independent of `G`.

Main exported items:
1. Balanced ordered full binary tree (`BinTree`, `mkBalTree`, `BinNode`, `childLinkLen`).
2. `TransferVertex S L P`, `owner`, `TransferRole S L P`, `role`, `liftPerm`.
3. `transferGraph G L P hL hP : SimpleGraph (TransferVertex S L P)` with `DecidableRel`.
4. Exact degree theorems (`transferGraph_degree_le_three`, `degree_header`,
   `degree_headerLeaf`, `degree_anchor`, `degree_bitRep`, `degree_port`,
   `degree_tripleCenter`, `degree_armInterior`, `degree_armTip_live`,
   `degree_armTip_dead`, `degree_heap_le_three`, `no_18link_in_heap_or_arms`, etc.).
5. Structural theorems: `transferGraph_bipartite`, `transferGraph_connected`,
   `transferGraph_girth_ge`.
6. Owner/role invariance: `role_liftPerm`, `owner_liftPerm`,
   `eq_of_role_eq_of_owner_eq`, `adj_iff_of_role_eq`, `liftPerm_adj_iff`.
-/

@[expose] public section

namespace WlTransfer

/-! ### Balanced Ordered Full Binary Trees -/

/-- A binary tree whose leaves carry natural-number indices. -/
inductive BinTree where
  | leaf (idx : ℕ)
  | branch (left right : BinTree)
deriving DecidableEq

/-- Build a balanced full binary tree with leaf indices `start, ..., start + len - 1`
(for `len ≥ 1`; for `len = 0` it produces a single dummy leaf `.leaf start`). -/
def mkBalTree (start len : ℕ) : BinTree :=
  if _h : len ≤ 1 then
    .leaf start
  else
    .branch (mkBalTree start (len / 2)) (mkBalTree (start + len / 2) (len - len / 2))
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega))

lemma mkBalTree_of_le_one {start len : ℕ} (h : len ≤ 1) :
    mkBalTree start len = .leaf start := by
  rw [mkBalTree, dite_eq_left_iff]
  intro hneg; exact (hneg h).elim

lemma mkBalTree_of_not_le_one {start len : ℕ} (h : ¬ len ≤ 1) :
    mkBalTree start len =
      .branch (mkBalTree start (len / 2)) (mkBalTree (start + len / 2) (len - len / 2)) := by
  rw [mkBalTree, dite_eq_right_iff]
  intro hpos; exact (h hpos).elim

/-- A node inside a fixed binary tree `t`, addressed by its path from the root. -/
inductive BinNode : BinTree → Type where
  | root {t : BinTree} : BinNode t
  | left {l r : BinTree} : BinNode l → BinNode (.branch l r)
  | right {l r : BinTree} : BinNode r → BinNode (.branch l r)
deriving DecidableEq

namespace BinNode

/-- Depth of a node from the root (`root` has depth `0`). -/
def depth {t : BinTree} : BinNode t → ℕ
  | .root => 0
  | .left u => u.depth + 1
  | .right u => u.depth + 1

/-- Whether a node is a leaf of `t`. -/
def isLeaf {t : BinTree} : BinNode t → Bool
  | @root (.leaf _) => true
  | @root (.branch _ _) => false
  | .left u => u.isLeaf
  | .right u => u.isLeaf

/-- The leaf index stored at a leaf node, or `none` at an internal node. -/
def leafVal {t : BinTree} : BinNode t → Option ℕ
  | @root (.leaf k) => some k
  | @root (.branch _ _) => none
  | .left u => u.leafVal
  | .right u => u.leafVal

/-- Direction of the final step from a non-root node's parent (`false` = left, `true` = right). -/
def lastDir {t : BinTree} : BinNode t → Bool
  | .root => false
  | .left .root => false
  | .right .root => true
  | .left u => u.lastDir
  | .right u => u.lastDir

/-- Parent of a non-root node. -/
def parent {t : BinTree} : (u : BinNode t) → u ≠ .root → BinNode t
  | .left .root, _ => .root
  | .right .root, _ => .root
  | .left (.left w), _ => .left ((BinNode.left w).parent (by simp))
  | .left (.right w), _ => .left ((BinNode.right w).parent (by simp))
  | .right (.left w), _ => .right ((BinNode.left w).parent (by simp))
  | .right (.right w), _ => .right ((BinNode.right w).parent (by simp))

/-- Left child of a non-leaf node. -/
def leftChild {t : BinTree} : (u : BinNode t) → u.isLeaf = false → BinNode t
  | @root (.branch _ _), _ => .left .root
  | .left u, h => .left (u.leftChild h)
  | .right u, h => .right (u.leftChild h)

/-- Right child of a non-leaf node. -/
def rightChild {t : BinTree} : (u : BinNode t) → u.isLeaf = false → BinNode t
  | @root (.branch _ _), _ => .right .root
  | .left u, h => .left (u.rightChild h)
  | .right u, h => .right (u.rightChild h)

lemma depth_pos_of_ne_root {t : BinTree} : ∀ (u : BinNode t), u ≠ .root → 0 < u.depth
  | .root, h => (h rfl).elim
  | .left _, _ => Nat.succ_pos _
  | .right _, _ => Nat.succ_pos _

lemma depth_parent {t : BinTree} :
    ∀ (u : BinNode t) (hu : u ≠ .root), (u.parent hu).depth + 1 = u.depth
  | .root, hu => (hu rfl).elim
  | .left .root, _ => rfl
  | .right .root, _ => rfl
  | @BinNode.left (.branch l₁ r₁) _ (.left w), _ => by
      simp only [parent, depth]
      have h := @depth_parent (.branch l₁ r₁) (.left w) (by simp)
      simp only [depth] at h
      omega
  | @BinNode.left (.branch l₁ r₁) _ (.right w), _ => by
      simp only [parent, depth]
      have h := @depth_parent (.branch l₁ r₁) (.right w) (by simp)
      simp only [depth] at h
      omega
  | @BinNode.right _ (.branch l₁ r₁) (.left w), _ => by
      simp only [parent, depth]
      have h := @depth_parent (.branch l₁ r₁) (.left w) (by simp)
      simp only [depth] at h
      omega
  | @BinNode.right _ (.branch l₁ r₁) (.right w), _ => by
      simp only [parent, depth]
      have h := @depth_parent (.branch l₁ r₁) (.right w) (by simp)
      simp only [depth] at h
      omega

lemma isLeaf_parent {t : BinTree} :
    ∀ (u : BinNode t) (hu : u ≠ .root), (u.parent hu).isLeaf = false
  | .root, hu => (hu rfl).elim
  | .left .root, _ => rfl
  | .right .root, _ => rfl
  | .left (.left w), _ => isLeaf_parent (.left w) (by simp)
  | .left (.right w), _ => isLeaf_parent (.right w) (by simp)
  | .right (.left w), _ => isLeaf_parent (.left w) (by simp)
  | .right (.right w), _ => isLeaf_parent (.right w) (by simp)

lemma leftChild_ne_root {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false), u.leftChild h ≠ .root
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => by simp [leftChild]
  | .left _, _ => by simp [leftChild]
  | .right _, _ => by simp [leftChild]

lemma rightChild_ne_root {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false), u.rightChild h ≠ .root
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => by simp [rightChild]
  | .left _, _ => by simp [rightChild]
  | .right _, _ => by simp [rightChild]

lemma parent_leftChild {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false),
      (u.leftChild h).parent (leftChild_ne_root u h) = u
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => rfl
  | .left u, h => by
      have hne := leftChild_ne_root u h
      have ih := parent_leftChild u h
      cases hlc : u.leftChild h with
      | root => exact (hne hlc).elim
      | left w =>
          simp only [leftChild, hlc, parent]
          congr 1
          simpa [hlc] using ih
      | right w =>
          simp only [leftChild, hlc, parent]
          congr 1
          simpa [hlc] using ih
  | .right u, h => by
      have hne := leftChild_ne_root u h
      have ih := parent_leftChild u h
      cases hlc : u.leftChild h with
      | root => exact (hne hlc).elim
      | left w =>
          simp only [leftChild, hlc, parent]
          congr 1
          simpa [hlc] using ih
      | right w =>
          simp only [leftChild, hlc, parent]
          congr 1
          simpa [hlc] using ih

lemma parent_rightChild {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false),
      (u.rightChild h).parent (rightChild_ne_root u h) = u
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => rfl
  | .left u, h => by
      have hne := rightChild_ne_root u h
      have ih := parent_rightChild u h
      cases hrc : u.rightChild h with
      | root => exact (hne hrc).elim
      | left w =>
          simp only [rightChild, hrc, parent]
          congr 1
          simpa [hrc] using ih
      | right w =>
          simp only [rightChild, hrc, parent]
          congr 1
          simpa [hrc] using ih
  | .right u, h => by
      have hne := rightChild_ne_root u h
      have ih := parent_rightChild u h
      cases hrc : u.rightChild h with
      | root => exact (hne hrc).elim
      | left w =>
          simp only [rightChild, hrc, parent]
          congr 1
          simpa [hrc] using ih
      | right w =>
          simp only [rightChild, hrc, parent]
          congr 1
          simpa [hrc] using ih

lemma lastDir_leftChild {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false), (u.leftChild h).lastDir = false
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => rfl
  | .left u, h => by
      have hne := leftChild_ne_root u h
      have ih := lastDir_leftChild u h
      cases hlc : u.leftChild h with
      | root => exact (hne hlc).elim
      | left _ => simpa [leftChild, hlc, lastDir] using ih
      | right _ => simpa [leftChild, hlc, lastDir] using ih
  | .right u, h => by
      have hne := leftChild_ne_root u h
      have ih := lastDir_leftChild u h
      cases hlc : u.leftChild h with
      | root => exact (hne hlc).elim
      | left _ => simpa [leftChild, hlc, lastDir] using ih
      | right _ => simpa [leftChild, hlc, lastDir] using ih

lemma lastDir_rightChild {t : BinTree} :
    ∀ (u : BinNode t) (h : u.isLeaf = false), (u.rightChild h).lastDir = true
  | @root (.leaf _), h => by simp [isLeaf] at h
  | @root (.branch _ _), _ => rfl
  | .left u, h => by
      have hne := rightChild_ne_root u h
      have ih := lastDir_rightChild u h
      cases hrc : u.rightChild h with
      | root => exact (hne hrc).elim
      | left _ => simpa [rightChild, hrc, lastDir] using ih
      | right _ => simpa [rightChild, hrc, lastDir] using ih
  | .right u, h => by
      have hne := rightChild_ne_root u h
      have ih := lastDir_rightChild u h
      cases hrc : u.rightChild h with
      | root => exact (hne hrc).elim
      | left _ => simpa [rightChild, hrc, lastDir] using ih
      | right _ => simpa [rightChild, hrc, lastDir] using ih

lemma leftChild_ne_rightChild {t : BinTree} (u : BinNode t) (h : u.isLeaf = false) :
    u.leftChild h ≠ u.rightChild h := by
  intro heq
  have h1 := lastDir_leftChild u h
  have h2 := lastDir_rightChild u h
  rw [heq] at h1
  rw [h1] at h2
  contradiction

lemma eq_leftChild_or_rightChild {t : BinTree} :
    ∀ (u : BinNode t) (hu : u ≠ .root),
      u = (u.parent hu).leftChild (isLeaf_parent u hu) ∨
      u = (u.parent hu).rightChild (isLeaf_parent u hu)
  | .root, hu => (hu rfl).elim
  | .left .root, _ => Or.inl rfl
  | .right .root, _ => Or.inr rfl
  | .left (.left w), _ => by
      rcases eq_leftChild_or_rightChild (.left w) (by simp) with h | h
      · exact Or.inl (by simp only [parent, leftChild]; exact congrArg BinNode.left h)
      · exact Or.inr (by simp only [parent, rightChild]; exact congrArg BinNode.left h)
  | .left (.right w), _ => by
      rcases eq_leftChild_or_rightChild (.right w) (by simp) with h | h
      · exact Or.inl (by simp only [parent, leftChild]; exact congrArg BinNode.left h)
      · exact Or.inr (by simp only [parent, rightChild]; exact congrArg BinNode.left h)
  | .right (.left w), _ => by
      rcases eq_leftChild_or_rightChild (.left w) (by simp) with h | h
      · exact Or.inl (by simp only [parent, leftChild]; exact congrArg BinNode.right h)
      · exact Or.inr (by simp only [parent, rightChild]; exact congrArg BinNode.right h)
  | .right (.right w), _ => by
      rcases eq_leftChild_or_rightChild (.right w) (by simp) with h | h
      · exact Or.inl (by simp only [parent, leftChild]; exact congrArg BinNode.right h)
      · exact Or.inr (by simp only [parent, rightChild]; exact congrArg BinNode.right h)

lemma parent_eq_iff {t : BinTree} (u p : BinNode t) (hu : u ≠ .root) :
    u.parent hu = p ↔ ∃ hp : p.isLeaf = false, u = p.leftChild hp ∨ u = p.rightChild hp := by
  constructor
  · intro h
    subst h
    exact ⟨isLeaf_parent u hu, eq_leftChild_or_rightChild u hu⟩
  · rintro ⟨hp, rfl | rfl⟩
    · exact parent_leftChild p hp
    · exact parent_rightChild p hp

/-- Equivalence `BinNode (.leaf k) ≃ Unit`. -/
def equivLeaf (k : ℕ) : BinNode (.leaf k) ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Equivalence `BinNode (.branch l r) ≃ Unit ⊕ (BinNode l ⊕ BinNode r)`. -/
def equivBranch (l r : BinTree) :
    BinNode (.branch l r) ≃ Unit ⊕ (BinNode l ⊕ BinNode r) where
  toFun
    | .root => Sum.inl ()
    | .left u => Sum.inr (Sum.inl u)
    | .right u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl u) => .left u
    | Sum.inr (Sum.inr u) => .right u
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | u | u <;> rfl

instance instFintype : ∀ (t : BinTree), Fintype (BinNode t)
  | .leaf k => Fintype.ofEquiv _ (equivLeaf k).symm
  | .branch l r =>
      letI := instFintype l
      letI := instFintype r
      Fintype.ofEquiv _ (equivBranch l r).symm

end BinNode

/-- Alternating child link lengths: `(4, 6)` at even parent depth, `(8, 10)` at odd parent depth. -/
def childLinkLen (depth : ℕ) (isRight : Bool) : ℕ :=
  if depth % 2 = 0 then
    if isRight then 6 else 4
  else
    if isRight then 10 else 8

/-- Link length of the tree edge incoming to a non-root node `u`. -/
def parentLinkLen {t : BinTree} (u : BinNode t) : ℕ :=
  childLinkLen (u.depth - 1) u.lastDir

lemma childLinkLen_ge_four (d : ℕ) (b : Bool) : 4 ≤ childLinkLen d b := by
  unfold childLinkLen; split_ifs <;> omega

lemma childLinkLen_le_ten (d : ℕ) (b : Bool) : childLinkLen d b ≤ 10 := by
  unfold childLinkLen; split_ifs <;> omega

lemma childLinkLen_even (d : ℕ) (b : Bool) : childLinkLen d b % 2 = 0 := by
  unfold childLinkLen; split_ifs <;> omega

lemma parentLinkLen_ge_four {t : BinTree} (u : BinNode t) : 4 ≤ parentLinkLen u :=
  childLinkLen_ge_four _ _

lemma parentLinkLen_le_ten {t : BinTree} (u : BinNode t) : parentLinkLen u ≤ 10 :=
  childLinkLen_le_ten _ _

lemma parentLinkLen_even {t : BinTree} (u : BinNode t) : parentLinkLen u % 2 = 0 :=
  childLinkLen_even _ _

/-- Locate the unique leaf of `mkBalTree start len` with index `k ∈ [start, start + len)`. -/
def mkBalTree.leafNode (start len : ℕ) (_hlen : 0 < len) (k : ℕ)
    (hk1 : start ≤ k) (hk2 : k < start + len) : BinNode (mkBalTree start len) :=
  if h : len ≤ 1 then
    cast (congrArg BinNode (mkBalTree_of_le_one h).symm) (@BinNode.root (.leaf start))
  else
    cast (congrArg BinNode (mkBalTree_of_not_le_one h).symm)
      (if hlt : k < start + len / 2 then
        BinNode.left (mkBalTree.leafNode start (len / 2) (by omega) k hk1 hlt)
      else
        BinNode.right (mkBalTree.leafNode (start + len / 2) (len - len / 2) (by omega) k
          (by omega) (by omega)))
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega))

lemma BinNode.isLeaf_cast {t₁ t₂ : BinTree} (h : t₁ = t₂) (u : BinNode t₁) :
    (cast (congrArg BinNode h) u).isLeaf = u.isLeaf := by
  subst h; rfl

lemma BinNode.leafVal_cast {t₁ t₂ : BinTree} (h : t₁ = t₂) (u : BinNode t₁) :
    (cast (congrArg BinNode h) u).leafVal = u.leafVal := by
  subst h; rfl

lemma mkBalTree.isLeaf_leafNode (start len : ℕ) (hlen : 0 < len) (k : ℕ)
    (hk1 : start ≤ k) (hk2 : k < start + len) :
    (mkBalTree.leafNode start len hlen k hk1 hk2).isLeaf = true := by
  unfold mkBalTree.leafNode
  split_ifs with h hlt
  · rw [BinNode.isLeaf_cast (mkBalTree_of_le_one h).symm]; rfl
  · rw [BinNode.isLeaf_cast (mkBalTree_of_not_le_one h).symm]
    exact mkBalTree.isLeaf_leafNode start (len / 2) (by omega) k hk1 hlt
  · rw [BinNode.isLeaf_cast (mkBalTree_of_not_le_one h).symm]
    exact mkBalTree.isLeaf_leafNode (start + len / 2) (len - len / 2) (by omega) k
      (by omega) (by omega)
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega))

lemma mkBalTree.leafVal_leafNode (start len : ℕ) (hlen : 0 < len) (k : ℕ)
    (hk1 : start ≤ k) (hk2 : k < start + len) :
    (mkBalTree.leafNode start len hlen k hk1 hk2).leafVal = some k := by
  unfold mkBalTree.leafNode
  split_ifs with h hlt
  · rw [BinNode.leafVal_cast (mkBalTree_of_le_one h).symm]
    have hk : k = start := by omega
    subst hk; rfl
  · rw [BinNode.leafVal_cast (mkBalTree_of_not_le_one h).symm]
    exact mkBalTree.leafVal_leafNode start (len / 2) (by omega) k hk1 hlt
  · rw [BinNode.leafVal_cast (mkBalTree_of_not_le_one h).symm]
    exact mkBalTree.leafVal_leafNode (start + len / 2) (len - len / 2) (by omega) k
      (by omega) (by omega)
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega))

lemma mkBalTree.leafNode_proof_irrel (start len : ℕ) (hlen₁ hlen₂ : 0 < len) (k : ℕ)
    (hk1a hk1b : start ≤ k) (hk2a hk2b : k < start + len) :
    mkBalTree.leafNode start len hlen₁ k hk1a hk2a =
      mkBalTree.leafNode start len hlen₂ k hk1b hk2b := rfl

lemma mkBalTree.eq_leafNode_of_isLeaf (start len : ℕ) (hlen : 0 < len)
    (u : BinNode (mkBalTree start len)) (hu : u.isLeaf = true) :
    ∃ (k : ℕ) (hk1 : start ≤ k) (hk2 : k < start + len),
      u = mkBalTree.leafNode start len hlen k hk1 hk2 := by
  by_cases h : len ≤ 1
  · have ht : mkBalTree start len = .leaf start := mkBalTree_of_le_one h
    refine ⟨start, le_rfl, by omega, ?_⟩
    unfold mkBalTree.leafNode
    simp only [h, dite_true]
    have hcast : ∀ (t : BinTree) (heq : t = .leaf start) (x : BinNode t),
        x = cast (congrArg BinNode heq.symm) (@BinNode.root (.leaf start)) := by
      intro t heq x; subst heq; cases x; rfl
    exact hcast _ ht u
  · have ht : mkBalTree start len =
        .branch (mkBalTree start (len / 2)) (mkBalTree (start + len / 2) (len - len / 2)) :=
      mkBalTree_of_not_le_one h
    let u₀ : BinNode (.branch (mkBalTree start (len / 2)) (mkBalTree (start + len / 2) (len - len / 2))) :=
      cast (congrArg BinNode ht) u
    have hu₀_eq : u = cast (congrArg BinNode ht.symm) u₀ := by
      dsimp [u₀]; rw [cast_cast, cast_eq]
    have hu₀_leaf : u₀.isLeaf = true := by
      dsimp [u₀]; rw [BinNode.isLeaf_cast ht]; exact hu
    cases hcase : u₀ with
    | root => rw [hcase] at hu₀_leaf; simp [BinNode.isLeaf] at hu₀_leaf
    | left u' =>
        rw [hcase] at hu₀_leaf
        obtain ⟨k, hk1, hk2, rfl⟩ :=
          mkBalTree.eq_leafNode_of_isLeaf start (len / 2) (by omega) u' hu₀_leaf
        refine ⟨k, hk1, by omega, ?_⟩
        rw [hu₀_eq, hcase]
        conv_rhs => unfold mkBalTree.leafNode
        simp only [h, dite_false, hk2, dite_true]
    | right u' =>
        rw [hcase] at hu₀_leaf
        obtain ⟨k, hk1, hk2, rfl⟩ :=
          mkBalTree.eq_leafNode_of_isLeaf (start + len / 2) (len - len / 2) (by omega) u' hu₀_leaf
        refine ⟨k, by omega, by omega, ?_⟩
        rw [hu₀_eq, hcase]
        conv_rhs => unfold mkBalTree.leafNode
        have hnotlt : ¬ (k < start + len / 2) := by omega
        simp only [h, dite_false, hnotlt]
termination_by len
decreasing_by
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.sub_lt (by omega) (Nat.div_pos (by omega) (by omega))

lemma BinNode.isLeaf_root_of_eq_leaf {t : BinTree} {k : ℕ} (h : t = .leaf k) :
    (@BinNode.root t).isLeaf = true := by
  subst h; rfl

lemma BinNode.eq_root_of_eq_leaf {t : BinTree} {k : ℕ} (h : t = .leaf k) (p : BinNode t) :
    p = .root := by
  subst h; cases p; rfl

lemma mkBalTree.leafNode_injective (start len : ℕ) (hlen : 0 < len)
    {k₁ k₂ : ℕ} (h1a : start ≤ k₁) (h1b : k₁ < start + len)
    (h2a : start ≤ k₂) (h2b : k₂ < start + len)
    (heq : mkBalTree.leafNode start len hlen k₁ h1a h1b =
      mkBalTree.leafNode start len hlen k₂ h2a h2b) : k₁ = k₂ := by
  have h := congrArg BinNode.leafVal heq
  rw [mkBalTree.leafVal_leafNode, mkBalTree.leafVal_leafNode] at h
  exact Option.some.inj h

/-! ### Schema Indexing for Master Tree and Port Trees -/

/-- Canonical enumeration of `S.BitClass` by `Fin (Fintype.card S.BitClass)`. -/
noncomputable def bitClassEquiv (S : ColoredMatrixSchema) :
    S.BitClass ≃ Fin (Fintype.card S.BitClass) :=
  Fintype.equivFin S.BitClass

/-- Master binary tree whose leaves correspond to `S.BitClass`. -/
def masterTree (S : ColoredMatrixSchema) : BinTree :=
  mkBalTree 0 (Fintype.card S.BitClass)

/-- Port binary tree for bit class `i`, whose leaves correspond to `S.incTriples i`. -/
def portTree (S : ColoredMatrixSchema) (i : S.BitClass) : BinTree :=
  mkBalTree 0 (S.incTriples i).length

/-- The unique leaf of `masterTree S` assigned to bit class `i`. -/
noncomputable def anchorNode (S : ColoredMatrixSchema) (i : S.BitClass) :
    BinNode (masterTree S) :=
  mkBalTree.leafNode 0 (Fintype.card S.BitClass) Fintype.card_pos
    (bitClassEquiv S i).val (Nat.zero_le _) (by simp)

lemma isLeaf_anchorNode (S : ColoredMatrixSchema) (i : S.BitClass) :
    (anchorNode S i).isLeaf = true :=
  mkBalTree.isLeaf_leafNode _ _ _ _ _ _

lemma anchorNode_injective (S : ColoredMatrixSchema) :
    Function.Injective (anchorNode S) := by
  intro i₁ i₂ h
  have hval := mkBalTree.leafNode_injective _ _ _ _ _ _ _ h
  exact (bitClassEquiv S).injective (Fin.ext hval)

lemma existsUnique_anchorNode_of_isLeaf (S : ColoredMatrixSchema)
    (p : BinNode (masterTree S)) (hp : p.isLeaf = true) :
    ∃! i : S.BitClass, anchorNode S i = p := by
  obtain ⟨k, hk1, hk2, rfl⟩ :=
    mkBalTree.eq_leafNode_of_isLeaf 0 (Fintype.card S.BitClass) Fintype.card_pos p hp
  have hklt : k < Fintype.card S.BitClass := by omega
  let i₀ := (bitClassEquiv S).symm ⟨k, hklt⟩
  have hi₀ : anchorNode S i₀ =
      mkBalTree.leafNode 0 (Fintype.card S.BitClass) Fintype.card_pos k hk1 hk2 := by
    unfold anchorNode
    simp only [i₀, Equiv.apply_symm_apply]
    rfl
  refine ⟨i₀, hi₀, fun i hi => anchorNode_injective S (hi.trans hi₀.symm)⟩

/-- The unique leaf of `portTree S i` assigned to incident triple class `j ∈ S.incTriples i`. -/
def portLeafNode (S : ColoredMatrixSchema) (i : S.BitClass)
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) : BinNode (portTree S i) :=
  mkBalTree.leafNode 0 (S.incTriples i).length
    (List.length_pos_of_mem hj)
    ((S.incTriples i).idxOf j)
    (Nat.zero_le _)
    (by simpa using List.idxOf_lt_length_of_mem hj)

lemma isLeaf_portLeafNode (S : ColoredMatrixSchema) (i : S.BitClass)
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) :
    (portLeafNode S i j hj).isLeaf = true :=
  mkBalTree.isLeaf_leafNode _ _ _ _ _ _

lemma portLeafNode_injective (S : ColoredMatrixSchema) (i : S.BitClass)
    {j₁ j₂ : S.TripleClass} (hj₁ : j₁ ∈ S.incTriples i) (hj₂ : j₂ ∈ S.incTriples i)
    (heq : portLeafNode S i j₁ hj₁ = portLeafNode S i j₂ hj₂) : j₁ = j₂ := by
  have hval := mkBalTree.leafNode_injective _ _ _ _ _ _ _ heq
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj₁)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj₂)
  rw [← h1, ← h2]
  simp only [hval]

lemma existsUnique_portLeafNode_of_isLeaf (S : ColoredMatrixSchema) (i : S.BitClass)
    (hpos : 0 < (S.incTriples i).length)
    (p : BinNode (portTree S i)) (hp : p.isLeaf = true) :
    ∃! j : { j : S.TripleClass // j ∈ S.incTriples i }, portLeafNode S i j.1 j.2 = p := by
  obtain ⟨k, hk1, hk2, rfl⟩ :=
    mkBalTree.eq_leafNode_of_isLeaf 0 (S.incTriples i).length hpos p hp
  have hklt : k < (S.incTriples i).length := by omega
  let j : S.TripleClass := (S.incTriples i)[k]'hklt
  have hj : j ∈ S.incTriples i := List.getElem_mem hklt
  have hidx : (S.incTriples i).idxOf j = k :=
    List.Nodup.idxOf_getElem (S.hIncTriplesNodup i) k hklt
  have hj₀ : portLeafNode S i j hj =
      mkBalTree.leafNode 0 (S.incTriples i).length hpos k hk1 hk2 := by
    unfold portLeafNode
    simp only [hidx]
    rfl
  refine ⟨⟨j, hj⟩, hj₀, fun j' hj' => Subtype.ext (portLeafNode_injective S i j'.2 hj (hj'.trans hj₀.symm))⟩

/-! ### Shared Vertex Type, Roles, Owners, and Lifted Permutations -/

/-- Shared vertex type of the transfer graph (independent of `G`). -/
inductive TransferVertex (S : ColoredMatrixSchema) (L P : ℕ) where
  | header
  | headerLeaf
  | headerLeafLink (t : Fin 17)
  | headerMasterLink (t : Fin 19)
  | heap (p : Fin P)
  | masterNode (u : BinNode (masterTree S))
  | masterEdge (u : BinNode (masterTree S)) (hu : u ≠ .root)
      (t : Fin (parentLinkLen u - 1))
  | anchorFiller (i : S.BitClass) (h1 : S.bitSize i = 1)
  | bitLink (i : S.BitClass) (u : Fin (S.bitSize i)) (t : Fin 11)
  | portNode (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i))
  | portEdge (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i))
      (hp : p ≠ .root) (t : Fin (parentLinkLen p - 1))
  | bitLeaf (i : S.BitClass) (u : Fin (S.bitSize i))
      (h0 : (S.incTriples i).length = 0) (b : Fin 2)
  | tripleCenter (j : S.TripleClass) (v : Fin 4)
  | arm (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))

namespace TransferVertex

/-- Canonical anchor vertex for bit class `i`. -/
noncomputable def anchor (S : ColoredMatrixSchema) (L P : ℕ) (i : S.BitClass) :
    TransferVertex S L P :=
  .masterNode (anchorNode S i)

/-- Canonical representative vertex for bit vertex `(i, u)`. -/
def bitRep (S : ColoredMatrixSchema) (L P : ℕ) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    TransferVertex S L P :=
  .portNode i u .root

/-- Canonical port vertex of bit vertex `(i, u)` for incident triple class `j`. -/
def port (S : ColoredMatrixSchema) (L P : ℕ) (i : S.BitClass) (u : Fin (S.bitSize i))
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) : TransferVertex S L P :=
  .portNode i u (portLeafNode S i j hj)

/-- Explicit sum representation of `TransferVertex S L P` for `DecidableEq` and `Fintype`. -/
abbrev SumRep (S : ColoredMatrixSchema) (L P : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Fin 17 ⊕ Fin 19 ⊕ Fin P ⊕
  BinNode (masterTree S) ⊕
  (Σ u : { u : BinNode (masterTree S) // u ≠ .root }, Fin (parentLinkLen u.1 - 1)) ⊕
  { i : S.BitClass // S.bitSize i = 1 } ⊕
  (Σ i : S.BitClass, Fin (S.bitSize i) × Fin 11) ⊕
  (Σ i : S.BitClass, Fin (S.bitSize i) × BinNode (portTree S i)) ⊕
  (Σ i : S.BitClass, Fin (S.bitSize i) ×
    Σ p : { p : BinNode (portTree S i) // p ≠ .root }, Fin (parentLinkLen p.1 - 1)) ⊕
  (Σ i : { i : S.BitClass // (S.incTriples i).length = 0 }, Fin (S.bitSize i.1) × Fin 2) ⊕
  (S.TripleClass × Fin 4) ⊕
  (S.TripleClass × Fin 4 × Fin 3 × Fin (L - 1))

/-- Equivalence between `TransferVertex S L P` and `SumRep S L P`. -/
def equivSum (S : ColoredMatrixSchema) (L P : ℕ) :
    TransferVertex S L P ≃ SumRep S L P where
  toFun
    | .header => Sum.inl ()
    | .headerLeaf => Sum.inr (Sum.inl ())
    | .headerLeafLink t => Sum.inr (Sum.inr (Sum.inl t))
    | .headerMasterLink t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .heap p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    | .masterNode u => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))))
    | .masterEdge u hu t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨u, hu⟩, t⟩))))))
    | .anchorFiller i h1 =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, h1⟩)))))))
    | .bitLink i u t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, t⟩))))))))
    | .portNode i u p =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, p⟩)))))))))
    | .portEdge i u p hp t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, ⟨p, hp⟩, t⟩))))))))))
    | .bitLeaf i u h0 b =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, h0⟩, u, b⟩)))))))))))
    | .tripleCenter j v =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, v)))))))))))))
    | .arm j v r t =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, v, r, t)))))))))))))
  invFun
    | Sum.inl () => .header
    | Sum.inr (Sum.inl ()) => .headerLeaf
    | Sum.inr (Sum.inr (Sum.inl t)) => .headerLeafLink t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .headerMasterLink t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .heap p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))) => .masterNode u
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨u, hu⟩, t⟩)))))) =>
        .masterEdge u hu t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, h1⟩))))))) =>
        .anchorFiller i h1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, t⟩)))))))) =>
        .bitLink i u t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, p⟩))))))))) =>
        .portNode i u p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, u, ⟨p, hp⟩, t⟩)))))))))) =>
        .portEdge i u p hp t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨⟨i, h0⟩, u, b⟩))))))))))) =>
        .bitLeaf i u h0 b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, v))))))))))))) =>
        .tripleCenter j v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, v, r, t))))))))))))) =>
        .arm j v r t
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | t | t | p | u | ⟨⟨u, hu⟩, t⟩ | ⟨i, h1⟩ | ⟨i, u, t⟩ |
      ⟨i, u, p⟩ | ⟨i, u, ⟨p, hp⟩, t⟩ | ⟨⟨i, h0⟩, u, b⟩ | ⟨j, v⟩ | ⟨j, v, r, t⟩ <;> rfl

instance instDecidableEq (S : ColoredMatrixSchema) (L P : ℕ) :
    DecidableEq (TransferVertex S L P)
  | .header, .header => isTrue rfl
  | .headerLeaf, .headerLeaf => isTrue rfl
  | .headerLeafLink t₁, .headerLeafLink t₂ =>
      if h : t₁ = t₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .headerMasterLink t₁, .headerMasterLink t₂ =>
      if h : t₁ = t₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .heap p₁, .heap p₂ =>
      if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .masterNode u₁, .masterNode u₂ =>
      if h : u₁ = u₂ then isTrue (h ▸ rfl) else isFalse (fun heq => by cases heq; exact h rfl)
  | .masterEdge u₁ _ t₁, .masterEdge u₂ _ t₂ =>
      if h1 : u₁ = u₂ then by
        subst h1
        exact if h2 : t₁ = t₂ then isTrue (h2 ▸ rfl)
          else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .anchorFiller i₁ _, .anchorFiller i₂ _ =>
      if h : i₁ = i₂ then isTrue (by subst h; rfl)
      else isFalse (fun heq => by cases heq; exact h rfl)
  | .bitLink i₁ u₁ t₁, .bitLink i₂ u₂ t₂ =>
      if h1 : i₁ = i₂ then by
        subst h1
        exact if h2 : u₁ = u₂ then
          if h3 : t₁ = t₂ then isTrue (by subst h2; subst h3; rfl)
          else isFalse (fun heq => by cases heq; exact h3 rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .portNode i₁ u₁ p₁, .portNode i₂ u₂ p₂ =>
      if h1 : i₁ = i₂ then by
        subst h1
        exact if h2 : u₁ = u₂ then
          if h3 : p₁ = p₂ then isTrue (by subst h2; subst h3; rfl)
          else isFalse (fun heq => by cases heq; exact h3 rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .portEdge i₁ u₁ p₁ _ t₁, .portEdge i₂ u₂ p₂ _ t₂ =>
      if h1 : i₁ = i₂ then by
        subst h1
        exact if h2 : u₁ = u₂ then
          if h3 : p₁ = p₂ then by
            subst h2; subst h3
            exact if h4 : t₁ = t₂ then isTrue (h4 ▸ rfl)
              else isFalse (fun heq => by cases heq; exact h4 rfl)
          else isFalse (fun heq => by cases heq; exact h3 rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .bitLeaf i₁ u₁ _ b₁, .bitLeaf i₂ u₂ _ b₂ =>
      if h1 : i₁ = i₂ then by
        subst h1
        exact if h2 : u₁ = u₂ then
          if h3 : b₁ = b₂ then isTrue (by subst h2; subst h3; rfl)
          else isFalse (fun heq => by cases heq; exact h3 rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .tripleCenter j₁ v₁, .tripleCenter j₂ v₂ =>
      if h1 : j₁ = j₂ then
        if h2 : v₁ = v₂ then isTrue (by subst h1; subst h2; rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .arm j₁ v₁ r₁ t₁, .arm j₂ v₂ r₂ t₂ =>
      if h1 : j₁ = j₂ then
        if h2 : v₁ = v₂ then
          if h3 : r₁ = r₂ then
            if h4 : t₁ = t₂ then isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
            else isFalse (fun heq => by cases heq; exact h4 rfl)
          else isFalse (fun heq => by cases heq; exact h3 rfl)
        else isFalse (fun heq => by cases heq; exact h2 rfl)
      else isFalse (fun heq => by cases heq; exact h1 rfl)
  | .header, .headerLeaf | .header, .headerLeafLink _ | .header, .headerMasterLink _
  | .header, .heap _ | .header, .masterNode _ | .header, .masterEdge _ _ _
  | .header, .anchorFiller _ _ | .header, .bitLink _ _ _ | .header, .portNode _ _ _
  | .header, .portEdge _ _ _ _ _ | .header, .bitLeaf _ _ _ _ | .header, .tripleCenter _ _
  | .header, .arm _ _ _ _
  | .headerLeaf, .header | .headerLeaf, .headerLeafLink _ | .headerLeaf, .headerMasterLink _
  | .headerLeaf, .heap _ | .headerLeaf, .masterNode _ | .headerLeaf, .masterEdge _ _ _
  | .headerLeaf, .anchorFiller _ _ | .headerLeaf, .bitLink _ _ _ | .headerLeaf, .portNode _ _ _
  | .headerLeaf, .portEdge _ _ _ _ _ | .headerLeaf, .bitLeaf _ _ _ _ | .headerLeaf, .tripleCenter _ _
  | .headerLeaf, .arm _ _ _ _
  | .headerLeafLink _, .header | .headerLeafLink _, .headerLeaf | .headerLeafLink _, .headerMasterLink _
  | .headerLeafLink _, .heap _ | .headerLeafLink _, .masterNode _ | .headerLeafLink _, .masterEdge _ _ _
  | .headerLeafLink _, .anchorFiller _ _ | .headerLeafLink _, .bitLink _ _ _ | .headerLeafLink _, .portNode _ _ _
  | .headerLeafLink _, .portEdge _ _ _ _ _ | .headerLeafLink _, .bitLeaf _ _ _ _ | .headerLeafLink _, .tripleCenter _ _
  | .headerLeafLink _, .arm _ _ _ _
  | .headerMasterLink _, .header | .headerMasterLink _, .headerLeaf | .headerMasterLink _, .headerLeafLink _
  | .headerMasterLink _, .heap _ | .headerMasterLink _, .masterNode _ | .headerMasterLink _, .masterEdge _ _ _
  | .headerMasterLink _, .anchorFiller _ _ | .headerMasterLink _, .bitLink _ _ _ | .headerMasterLink _, .portNode _ _ _
  | .headerMasterLink _, .portEdge _ _ _ _ _ | .headerMasterLink _, .bitLeaf _ _ _ _ | .headerMasterLink _, .tripleCenter _ _
  | .headerMasterLink _, .arm _ _ _ _
  | .heap _, .header | .heap _, .headerLeaf | .heap _, .headerLeafLink _ | .heap _, .headerMasterLink _
  | .heap _, .masterNode _ | .heap _, .masterEdge _ _ _ | .heap _, .anchorFiller _ _
  | .heap _, .bitLink _ _ _ | .heap _, .portNode _ _ _ | .heap _, .portEdge _ _ _ _ _
  | .heap _, .bitLeaf _ _ _ _ | .heap _, .tripleCenter _ _ | .heap _, .arm _ _ _ _
  | .masterNode _, .header | .masterNode _, .headerLeaf | .masterNode _, .headerLeafLink _
  | .masterNode _, .headerMasterLink _ | .masterNode _, .heap _ | .masterNode _, .masterEdge _ _ _
  | .masterNode _, .anchorFiller _ _ | .masterNode _, .bitLink _ _ _ | .masterNode _, .portNode _ _ _
  | .masterNode _, .portEdge _ _ _ _ _ | .masterNode _, .bitLeaf _ _ _ _ | .masterNode _, .tripleCenter _ _
  | .masterNode _, .arm _ _ _ _
  | .masterEdge _ _ _, .header | .masterEdge _ _ _, .headerLeaf | .masterEdge _ _ _, .headerLeafLink _
  | .masterEdge _ _ _, .headerMasterLink _ | .masterEdge _ _ _, .heap _ | .masterEdge _ _ _, .masterNode _
  | .masterEdge _ _ _, .anchorFiller _ _ | .masterEdge _ _ _, .bitLink _ _ _ | .masterEdge _ _ _, .portNode _ _ _
  | .masterEdge _ _ _, .portEdge _ _ _ _ _ | .masterEdge _ _ _, .bitLeaf _ _ _ _ | .masterEdge _ _ _, .tripleCenter _ _
  | .masterEdge _ _ _, .arm _ _ _ _
  | .anchorFiller _ _, .header | .anchorFiller _ _, .headerLeaf | .anchorFiller _ _, .headerLeafLink _
  | .anchorFiller _ _, .headerMasterLink _ | .anchorFiller _ _, .heap _ | .anchorFiller _ _, .masterNode _
  | .anchorFiller _ _, .masterEdge _ _ _ | .anchorFiller _ _, .bitLink _ _ _ | .anchorFiller _ _, .portNode _ _ _
  | .anchorFiller _ _, .portEdge _ _ _ _ _ | .anchorFiller _ _, .bitLeaf _ _ _ _ | .anchorFiller _ _, .tripleCenter _ _
  | .anchorFiller _ _, .arm _ _ _ _
  | .bitLink _ _ _, .header | .bitLink _ _ _, .headerLeaf | .bitLink _ _ _, .headerLeafLink _
  | .bitLink _ _ _, .headerMasterLink _ | .bitLink _ _ _, .heap _ | .bitLink _ _ _, .masterNode _
  | .bitLink _ _ _, .masterEdge _ _ _ | .bitLink _ _ _, .anchorFiller _ _ | .bitLink _ _ _, .portNode _ _ _
  | .bitLink _ _ _, .portEdge _ _ _ _ _ | .bitLink _ _ _, .bitLeaf _ _ _ _ | .bitLink _ _ _, .tripleCenter _ _
  | .bitLink _ _ _, .arm _ _ _ _
  | .portNode _ _ _, .header | .portNode _ _ _, .headerLeaf | .portNode _ _ _, .headerLeafLink _
  | .portNode _ _ _, .headerMasterLink _ | .portNode _ _ _, .heap _ | .portNode _ _ _, .masterNode _
  | .portNode _ _ _, .masterEdge _ _ _ | .portNode _ _ _, .anchorFiller _ _ | .portNode _ _ _, .bitLink _ _ _
  | .portNode _ _ _, .portEdge _ _ _ _ _ | .portNode _ _ _, .bitLeaf _ _ _ _ | .portNode _ _ _, .tripleCenter _ _
  | .portNode _ _ _, .arm _ _ _ _
  | .portEdge _ _ _ _ _, .header | .portEdge _ _ _ _ _, .headerLeaf | .portEdge _ _ _ _ _, .headerLeafLink _
  | .portEdge _ _ _ _ _, .headerMasterLink _ | .portEdge _ _ _ _ _, .heap _ | .portEdge _ _ _ _ _, .masterNode _
  | .portEdge _ _ _ _ _, .masterEdge _ _ _ | .portEdge _ _ _ _ _, .anchorFiller _ _ | .portEdge _ _ _ _ _, .bitLink _ _ _
  | .portEdge _ _ _ _ _, .portNode _ _ _ | .portEdge _ _ _ _ _, .bitLeaf _ _ _ _ | .portEdge _ _ _ _ _, .tripleCenter _ _
  | .portEdge _ _ _ _ _, .arm _ _ _ _
  | .bitLeaf _ _ _ _, .header | .bitLeaf _ _ _ _, .headerLeaf | .bitLeaf _ _ _ _, .headerLeafLink _
  | .bitLeaf _ _ _ _, .headerMasterLink _ | .bitLeaf _ _ _ _, .heap _ | .bitLeaf _ _ _ _, .masterNode _
  | .bitLeaf _ _ _ _, .masterEdge _ _ _ | .bitLeaf _ _ _ _, .anchorFiller _ _ | .bitLeaf _ _ _ _, .bitLink _ _ _
  | .bitLeaf _ _ _ _, .portNode _ _ _ | .bitLeaf _ _ _ _, .portEdge _ _ _ _ _ | .bitLeaf _ _ _ _, .tripleCenter _ _
  | .bitLeaf _ _ _ _, .arm _ _ _ _
  | .tripleCenter _ _, .header | .tripleCenter _ _, .headerLeaf | .tripleCenter _ _, .headerLeafLink _
  | .tripleCenter _ _, .headerMasterLink _ | .tripleCenter _ _, .heap _ | .tripleCenter _ _, .masterNode _
  | .tripleCenter _ _, .masterEdge _ _ _ | .tripleCenter _ _, .anchorFiller _ _ | .tripleCenter _ _, .bitLink _ _ _
  | .tripleCenter _ _, .portNode _ _ _ | .tripleCenter _ _, .portEdge _ _ _ _ _ | .tripleCenter _ _, .bitLeaf _ _ _ _
  | .tripleCenter _ _, .arm _ _ _ _
  | .arm _ _ _ _, .header | .arm _ _ _ _, .headerLeaf | .arm _ _ _ _, .headerLeafLink _
  | .arm _ _ _ _, .headerMasterLink _ | .arm _ _ _ _, .heap _ | .arm _ _ _ _, .masterNode _
  | .arm _ _ _ _, .masterEdge _ _ _ | .arm _ _ _ _, .anchorFiller _ _ | .arm _ _ _ _, .bitLink _ _ _
  | .arm _ _ _ _, .portNode _ _ _ | .arm _ _ _ _, .portEdge _ _ _ _ _ | .arm _ _ _ _, .bitLeaf _ _ _ _
  | .arm _ _ _ _, .tripleCenter _ _ => isFalse (by intro h; cases h)

instance instFintype (S : ColoredMatrixSchema) (L P : ℕ) :
    Fintype (TransferVertex S L P) :=
  Fintype.ofEquiv _ (equivSum S L P).symm

instance instNonempty (S : ColoredMatrixSchema) (L P : ℕ) :
    Nonempty (TransferVertex S L P) :=
  ⟨.header⟩

end TransferVertex

/-- Owner of a vertex in `TransferVertex S L P`: `none` for public vertices,
`some (.bit i u)` for private bit-side vertices, and `some (.triple j v)` for
private triple-side vertices. -/
def owner {S : ColoredMatrixSchema} {L P : ℕ} :
    TransferVertex S L P → Option (OrigVertex S)
  | .header => none
  | .headerLeaf => none
  | .headerLeafLink _ => none
  | .headerMasterLink _ => none
  | .heap _ => none
  | .masterNode _ => none
  | .masterEdge _ _ _ => none
  | .anchorFiller _ _ => none
  | .bitLink i u _ => some (.bit i u)
  | .portNode i u _ => some (.bit i u)
  | .portEdge i u _ _ _ => some (.bit i u)
  | .bitLeaf i u _ _ => some (.bit i u)
  | .tripleCenter j v => some (.triple j v)
  | .arm j v _ _ => some (.triple j v)

/-- Role of a vertex in `TransferVertex S L P` (stripping the private index `u` or `v`). -/
inductive TransferRole (S : ColoredMatrixSchema) (L P : ℕ) where
  | header
  | headerLeaf
  | headerLeafLink (t : Fin 17)
  | headerMasterLink (t : Fin 19)
  | heap (p : Fin P)
  | masterNode (u : BinNode (masterTree S))
  | masterEdge (u : BinNode (masterTree S)) (hu : u ≠ .root)
      (t : Fin (parentLinkLen u - 1))
  | anchorFiller (i : S.BitClass) (h1 : S.bitSize i = 1)
  | bitLink (i : S.BitClass) (t : Fin 11)
  | portNode (i : S.BitClass) (p : BinNode (portTree S i))
  | portEdge (i : S.BitClass) (p : BinNode (portTree S i))
      (hp : p ≠ .root) (t : Fin (parentLinkLen p - 1))
  | bitLeaf (i : S.BitClass) (h0 : (S.incTriples i).length = 0) (b : Fin 2)
  | tripleCenter (j : S.TripleClass)
  | arm (j : S.TripleClass) (r : Fin 3) (t : Fin (L - 1))

/-- Map each transfer vertex to its role. -/
def role {S : ColoredMatrixSchema} {L P : ℕ} :
    TransferVertex S L P → TransferRole S L P
  | .header => .header
  | .headerLeaf => .headerLeaf
  | .headerLeafLink t => .headerLeafLink t
  | .headerMasterLink t => .headerMasterLink t
  | .heap p => .heap p
  | .masterNode u => .masterNode u
  | .masterEdge u hu t => .masterEdge u hu t
  | .anchorFiller i h1 => .anchorFiller i h1
  | .bitLink i _ t => .bitLink i t
  | .portNode i _ p => .portNode i p
  | .portEdge i _ p hp t => .portEdge i p hp t
  | .bitLeaf i _ h0 b => .bitLeaf i h0 b
  | .tripleCenter j _ => .tripleCenter j
  | .arm j _ r t => .arm j r t

lemma eq_of_role_eq_of_owner_eq {S : ColoredMatrixSchema} {L P : ℕ}
    {x y : TransferVertex S L P}
    (hr : role x = role y) (ho : owner x = owner y) : x = y := by
  cases x <;> cases y <;> simp only [role, owner] at hr ho
  all_goals try exact (by simp only [reduceCtorEq] at hr)
  · rfl
  · rfl
  · cases hr; rfl
  · cases hr; rfl
  · cases hr; rfl
  · cases hr; rfl
  · cases hr; rfl
  · cases hr; rfl
  · cases hr; cases ho; rfl
  · cases hr; cases ho; rfl
  · cases hr; cases ho; rfl
  · cases hr; cases ho; rfl
  · cases hr; cases ho; rfl
  · cases hr; cases ho; rfl

/-! ### Lifting Color-Preserving Permutations of `OrigVertex S` -/

/-- Action of a color-preserving bijection `f` on the index of bit class `i`. -/
def liftBitIdx {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    Fin (S.bitSize i) :=
  match h : f (.bit i u) with
  | .bit i' u' =>
      have hi : i' = i := by
        have hc := hf (.bit i u)
        rw [h] at hc
        exact Sum.inl.inj hc
      cast (by rw [hi]) u'
  | .triple _ _ =>
      False.elim (by have hc := hf (.bit i u); rw [h] at hc; simp [OrigVertex.color] at hc)

/-- Action of a color-preserving bijection `f` on the index of triple class `j`. -/
def liftTripleIdx {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (j : S.TripleClass) (v : Fin 4) : Fin 4 :=
  match h : f (.triple j v) with
  | .triple _ v' => v'
  | .bit _ _ =>
      False.elim (by have hc := hf (.triple j v); rw [h] at hc; simp [OrigVertex.color] at hc)

lemma apply_bit_eq_liftBitIdx {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    f (.bit i u) = .bit i (liftBitIdx f hf i u) := by
  unfold liftBitIdx
  split
  next i' u' h =>
    have hi : i' = i := by
      have hc := hf (.bit i u)
      rw [h] at hc
      exact Sum.inl.inj hc
    subst hi
    exact h
  next j' v' h =>
    exfalso
    have hc := hf (.bit i u)
    rw [h] at hc
    simp [OrigVertex.color] at hc

lemma apply_triple_eq_liftTripleIdx {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (j : S.TripleClass) (v : Fin 4) :
    f (.triple j v) = .triple j (liftTripleIdx f hf j v) := by
  unfold liftTripleIdx
  split
  next j' v' h =>
    have hj : j' = j := by
      have hc := hf (.triple j v)
      rw [h] at hc
      exact Sum.inr.inj hc
    subst hj
    exact h
  next i' u' h =>
    exfalso
    have hc := hf (.triple j v)
    rw [h] at hc
    simp [OrigVertex.color] at hc

lemma symm_color_eq {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (v : OrigVertex S) :
    (f.symm v).color = v.color := by
  have := hf (f.symm v)
  simpa using this.symm

lemma liftBitIdx_symm_left {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    liftBitIdx f.symm (symm_color_eq f hf) i (liftBitIdx f hf i u) = u := by
  have h1 := apply_bit_eq_liftBitIdx f hf i u
  have h2 := apply_bit_eq_liftBitIdx f.symm (symm_color_eq f hf) i (liftBitIdx f hf i u)
  rw [← h1, Equiv.symm_apply_apply] at h2
  have h3 : (⟨i, u⟩ : Σ i : S.BitClass, Fin (S.bitSize i)) =
      ⟨i, liftBitIdx f.symm (symm_color_eq f hf) i (liftBitIdx f hf i u)⟩ := by
    simpa [OrigVertex.equivSum] using congrArg (OrigVertex.equivSum S) h2
  exact (eq_of_heq (Sigma.mk.inj h3).2).symm

lemma liftBitIdx_symm_right {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (i : S.BitClass) (u : Fin (S.bitSize i)) :
    liftBitIdx f hf i (liftBitIdx f.symm (symm_color_eq f hf) i u) = u := by
  have h1 := apply_bit_eq_liftBitIdx f.symm (symm_color_eq f hf) i u
  have h2 := apply_bit_eq_liftBitIdx f hf i (liftBitIdx f.symm (symm_color_eq f hf) i u)
  rw [← h1, Equiv.apply_symm_apply] at h2
  have h3 : (⟨i, u⟩ : Σ i : S.BitClass, Fin (S.bitSize i)) =
      ⟨i, liftBitIdx f hf i (liftBitIdx f.symm (symm_color_eq f hf) i u)⟩ := by
    simpa [OrigVertex.equivSum] using congrArg (OrigVertex.equivSum S) h2
  exact (eq_of_heq (Sigma.mk.inj h3).2).symm

lemma liftTripleIdx_symm_left {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (j : S.TripleClass) (v : Fin 4) :
    liftTripleIdx f.symm (symm_color_eq f hf) j (liftTripleIdx f hf j v) = v := by
  have h1 := apply_triple_eq_liftTripleIdx f hf j v
  have h2 := apply_triple_eq_liftTripleIdx f.symm (symm_color_eq f hf) j (liftTripleIdx f hf j v)
  rw [← h1, Equiv.symm_apply_apply] at h2
  injection h2 with _ hv
  exact hv.symm

lemma liftTripleIdx_symm_right {S : ColoredMatrixSchema} (f : OrigVertex S ≃ OrigVertex S)
    (hf : ∀ v, (f v).color = v.color) (j : S.TripleClass) (v : Fin 4) :
    liftTripleIdx f hf j (liftTripleIdx f.symm (symm_color_eq f hf) j v) = v := by
  have h1 := apply_triple_eq_liftTripleIdx f.symm (symm_color_eq f hf) j v
  have h2 := apply_triple_eq_liftTripleIdx f hf j (liftTripleIdx f.symm (symm_color_eq f hf) j v)
  rw [← h1, Equiv.apply_symm_apply] at h2
  injection h2 with _ hv
  exact hv.symm

/-- Underlying function of `liftPerm`. -/
def liftPermFun {S : ColoredMatrixSchema} {L P : ℕ}
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color) :
    TransferVertex S L P → TransferVertex S L P
  | .header => .header
  | .headerLeaf => .headerLeaf
  | .headerLeafLink t => .headerLeafLink t
  | .headerMasterLink t => .headerMasterLink t
  | .heap p => .heap p
  | .masterNode u => .masterNode u
  | .masterEdge u hu t => .masterEdge u hu t
  | .anchorFiller i h1 => .anchorFiller i h1
  | .bitLink i u t => .bitLink i (liftBitIdx f hf i u) t
  | .portNode i u p => .portNode i (liftBitIdx f hf i u) p
  | .portEdge i u p hp t => .portEdge i (liftBitIdx f hf i u) p hp t
  | .bitLeaf i u h0 b => .bitLeaf i (liftBitIdx f hf i u) h0 b
  | .tripleCenter j v => .tripleCenter j (liftTripleIdx f hf j v)
  | .arm j v r t => .arm j (liftTripleIdx f hf j v) r t

/-- Lift a color-preserving bijection `f : OrigVertex S ≃ OrigVertex S` to a
bijection on `TransferVertex S L P` fixing all public vertices and preserving roles. -/
def liftPerm {S : ColoredMatrixSchema} {L P : ℕ}
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color) :
    TransferVertex S L P ≃ TransferVertex S L P where
  toFun := liftPermFun f hf
  invFun := liftPermFun f.symm (symm_color_eq f hf)
  left_inv x := by
    cases x <;> simp [liftPermFun, liftBitIdx_symm_left, liftTripleIdx_symm_left]
  right_inv x := by
    cases x <;> simp [liftPermFun, liftBitIdx_symm_right, liftTripleIdx_symm_right]

lemma role_liftPerm {S : ColoredMatrixSchema} {L P : ℕ}
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    (x : TransferVertex S L P) :
    role (liftPerm f hf x) = role x := by
  cases x <;> rfl

lemma owner_liftPerm {S : ColoredMatrixSchema} {L P : ℕ}
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    (x : TransferVertex S L P) :
    owner (liftPerm f hf x) = (owner x).map f := by
  cases x <;> simp only [liftPerm, Equiv.coe_fn_mk, liftPermFun, owner, Option.map_none,
    Option.map_some]
  · exact (congrArg some (apply_bit_eq_liftBitIdx f hf _ _)).symm
  · exact (congrArg some (apply_bit_eq_liftBitIdx f hf _ _)).symm
  · exact (congrArg some (apply_bit_eq_liftBitIdx f hf _ _)).symm
  · exact (congrArg some (apply_bit_eq_liftBitIdx f hf _ _)).symm
  · exact (congrArg some (apply_triple_eq_liftTripleIdx f hf _ _)).symm
  · exact (congrArg some (apply_triple_eq_liftTripleIdx f hf _ _)).symm

lemma liftPerm_of_owner_none {S : ColoredMatrixSchema} {L P : ℕ}
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    {x : TransferVertex S L P} (hx : owner x = none) :
    liftPerm f hf x = x := by
  cases x <;> simp [owner] at hx <;> rfl

/-! ### Skeleton Forest and Transfer Graph Construction -/

/-- Parent map for the skeleton forest (all edges except tip–port cross-edges). -/
noncomputable def skelParent {S : ColoredMatrixSchema} {L P : ℕ} :
    TransferVertex S L P → Option (TransferVertex S L P)
  | .header => none
  | .headerLeaf => some (.headerLeafLink ⟨16, by omega⟩)
  | .headerLeafLink t =>
      if _h : t.val = 0 then some .header
      else some (.headerLeafLink ⟨t.val - 1, by omega⟩)
  | .headerMasterLink t =>
      if _h : t.val = 0 then some .header
      else some (.headerMasterLink ⟨t.val - 1, by omega⟩)
  | .heap p =>
      if _h : p.val = 0 then some .header
      else some (.heap ⟨(p.val - 1) / 2, by omega⟩)
  | .masterNode u =>
      if hu : u = .root then some (.headerMasterLink ⟨18, by omega⟩)
      else some (.masterEdge u hu ⟨parentLinkLen u - 2, by have := parentLinkLen_ge_four u; omega⟩)
  | .masterEdge u hu t =>
      if _h : t.val = 0 then some (.masterNode (u.parent hu))
      else some (.masterEdge u hu ⟨t.val - 1, by omega⟩)
  | .anchorFiller i _ => some (.masterNode (anchorNode S i))
  | .bitLink i u t =>
      if _h : t.val = 0 then some (.masterNode (anchorNode S i))
      else some (.bitLink i u ⟨t.val - 1, by omega⟩)
  | .portNode i u p =>
      if hp : p = .root then some (.bitLink i u ⟨10, by omega⟩)
      else some (.portEdge i u p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩)
  | .portEdge i u p hp t =>
      if _h : t.val = 0 then some (.portNode i u (p.parent hp))
      else some (.portEdge i u p hp ⟨t.val - 1, by omega⟩)
  | .bitLeaf i u _ _ => some (.portNode i u .root)
  | .tripleCenter _ _ => none
  | .arm j v r t =>
      if _h : t.val = 0 then some (.tripleCenter j v)
      else some (.arm j v r ⟨t.val - 1, by omega⟩)

/-- Depth in a binary heap (`heapDepth 0 = 0`, `heapDepth (n + 1) = heapDepth (n / 2) + 1`). -/
def heapDepth : ℕ → ℕ
  | 0 => 0
  | n + 1 => heapDepth (n / 2) + 1
termination_by n => n
decreasing_by omega

lemma heapDepth_zero : heapDepth 0 = 0 := by
  rw [heapDepth]

lemma heapDepth_parent {p : ℕ} (hp : 0 < p) :
    heapDepth ((p - 1) / 2) + 1 = heapDepth p := by
  cases p with
  | zero => omega
  | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [heapDepth]

/-- Distance from a `BinNode` to its tree's root in the subdivided tree. -/
def binNodeDist {t : BinTree} : BinNode t → ℕ
  | .root => 0
  | u =>
      if hu : u = .root then 0
      else binNodeDist (u.parent hu) + parentLinkLen u
termination_by u => u.depth
decreasing_by
  have := BinNode.depth_parent u hu
  omega

lemma binNodeDist_of_ne_root {t : BinTree} (u : BinNode t) (hu : u ≠ .root) :
    binNodeDist u = binNodeDist (u.parent hu) + parentLinkLen u := by
  cases u with
  | root => exact (hu rfl).elim
  | left w =>
      conv_lhs => unfold binNodeDist
      simp
  | right w =>
      conv_lhs => unfold binNodeDist
      simp

/-- Depth of each vertex in its skeleton tree (strictly decreases along `skelParent`). -/
noncomputable def skelDepth {S : ColoredMatrixSchema} {L P : ℕ} :
    TransferVertex S L P → ℕ
  | .header => 0
  | .headerLeaf => 18
  | .headerLeafLink t => t.val + 1
  | .headerMasterLink t => t.val + 1
  | .heap p => heapDepth p.val + 1
  | .masterNode u => 20 + binNodeDist u
  | .masterEdge u hu t => 20 + binNodeDist (u.parent hu) + t.val + 1
  | .anchorFiller i _ => 20 + binNodeDist (anchorNode S i) + 1
  | .bitLink i _ t => 20 + binNodeDist (anchorNode S i) + t.val + 1
  | .portNode i _ p => 20 + binNodeDist (anchorNode S i) + 12 + binNodeDist p
  | .portEdge i _ p hp t =>
      20 + binNodeDist (anchorNode S i) + 12 + binNodeDist (p.parent hp) + t.val + 1
  | .bitLeaf i _ _ _ => 20 + binNodeDist (anchorNode S i) + 13
  | .tripleCenter _ _ => 0
  | .arm _ _ _ t => t.val + 1

lemma skelDepth_parent_lt {S : ColoredMatrixSchema} {L P : ℕ}
    {x y : TransferVertex S L P} (h : skelParent x = some y) :
    skelDepth y < skelDepth x := by
  cases x with
  | header => simp [skelParent] at h
  | headerLeaf =>
      simp [skelParent] at h; subst h; simp [skelDepth]
  | headerLeafLink t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega
  | headerMasterLink t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega
  | heap p =>
      simp only [skelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h
        simp only [skelDepth]
        have := heapDepth_parent (p := p.val) (by omega)
        omega
  | masterNode u =>
      simp only [skelParent] at h
      split_ifs at h with hu
      · injection h with h; subst h; subst hu; simp [skelDepth, binNodeDist]
      · injection h with h; subst h
        simp only [skelDepth]
        rw [binNodeDist_of_ne_root u hu]
        have := parentLinkLen_ge_four u
        omega
  | masterEdge u hu t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega
  | anchorFiller i h1 =>
      simp [skelParent] at h; subst h; simp [skelDepth]
  | bitLink i u t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega
  | portNode i u p =>
      simp only [skelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; subst hp; simp [skelDepth, binNodeDist]
      · injection h with h; subst h
        simp only [skelDepth]
        rw [binNodeDist_of_ne_root p hp]
        have := parentLinkLen_ge_four p
        omega
  | portEdge i u p hp t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega
  | bitLeaf i u h0 b =>
      simp [skelParent] at h; subst h; simp [skelDepth, binNodeDist]
  | tripleCenter j v => simp [skelParent] at h
  | arm j v r t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [skelDepth]
      · injection h with h; subst h; simp [skelDepth]; omega

/-- Directed tip–port cross-edge predicate: from a port `x` to a live arm tip `y`. -/
def crossEdge {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S) (L P : ℕ) :
    TransferVertex S L P → TransferVertex S L P → Prop
  | .portNode i u p, .arm j v r t =>
      t.val + 1 = L - 1 ∧
      ∃ hi : S.incBits j r = i,
        p = portLeafNode S i j (hi ▸ S.incTriples_mem_of_incBits j r) ∧
        G.adj i u j v
  | _, _ => False

instance instDecidableRelCrossEdge {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S) (L P : ℕ) :
    DecidableRel (crossEdge G L P) := fun x y => by
  cases x <;> cases y <;> dsimp [crossEdge] <;> infer_instance

/-- The transfer simple graph `transferGraph G L P hL hP`. -/
noncomputable def transferGraph {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (_hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (_hP : 3 ≤ P) :
    SimpleGraph (TransferVertex S L P) where
  Adj x y :=
    skelParent x = some y ∨
    skelParent y = some x ∨
    crossEdge G L P x y ∨
    crossEdge G L P y x
  symm := ⟨fun x y h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h | h
    · exact Nat.lt_irrefl _ (skelDepth_parent_lt h)
    · exact Nat.lt_irrefl _ (skelDepth_parent_lt h)
    · cases x <;> simp [crossEdge] at h
    · cases x <;> simp [crossEdge] at h⟩

noncomputable instance instDecidableRelTransferGraph {S : ColoredMatrixSchema}
    (G : ColoredMatrixGraph S) (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    DecidableRel (transferGraph G L P hL hP).Adj := fun x y => by
  dsimp [transferGraph]
  infer_instance

/-! ### Bipartiteness -/

/-- Explicit 2-coloring witnessing bipartiteness of `transferGraph`. -/
def bipartColor {S : ColoredMatrixSchema} {L P : ℕ} :
    TransferVertex S L P → Bool
  | .header => false
  | .headerLeaf => false
  | .headerLeafLink t => t.val % 2 == 0
  | .headerMasterLink t => t.val % 2 == 0
  | .heap p => heapDepth p.val % 2 == 0
  | .masterNode _ => false
  | .masterEdge _ _ t => t.val % 2 == 0
  | .anchorFiller _ _ => true
  | .bitLink _ _ t => t.val % 2 == 0
  | .portNode _ _ _ => false
  | .portEdge _ _ _ _ t => t.val % 2 == 0
  | .bitLeaf _ _ _ _ => true
  | .tripleCenter _ _ => true
  | .arm _ _ _ t => t.val % 2 == 1

lemma bipartColor_skelParent {S : ColoredMatrixSchema} {L P : ℕ}
    {x y : TransferVertex S L P} (h : skelParent x = some y) :
    bipartColor x ≠ bipartColor y := by
  cases x with
  | header => simp [skelParent] at h
  | headerLeaf =>
      simp [skelParent] at h; subst h; simp [bipartColor]
  | headerLeafLink t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega
  | headerMasterLink t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega
  | heap p =>
      simp only [skelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; simp [bipartColor, hp, heapDepth_zero]
      · injection h with h; subst h
        simp only [bipartColor, ne_eq]
        have hdp := heapDepth_parent (p := p.val) (by omega)
        intro heq
        have hiff : (heapDepth p.val % 2 == 0) = (heapDepth ((p.val - 1) / 2) % 2 == 0) := heq
        have h1 : heapDepth p.val % 2 = 0 ↔ heapDepth ((p.val - 1) / 2) % 2 = 0 := by
          simpa using congrArg (· = true) hiff
        omega
  | masterNode u =>
      simp only [skelParent] at h
      split_ifs at h with hu
      · injection h with h; subst h; simp [bipartColor]
      · injection h with h; subst h
        simp only [bipartColor, ne_eq]
        have hev := parentLinkLen_even u
        have hge := parentLinkLen_ge_four u
        have : (parentLinkLen u - 2) % 2 = 0 := by omega
        simp [this]
  | masterEdge u hu t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega
  | anchorFiller i h1 =>
      simp [skelParent] at h; subst h; simp [bipartColor]
  | bitLink i u t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega
  | portNode i u p =>
      simp only [skelParent] at h
      split_ifs at h with hp
      · injection h with h; subst h; simp [bipartColor]
      · injection h with h; subst h
        simp only [bipartColor, ne_eq]
        have hev := parentLinkLen_even p
        have hge := parentLinkLen_ge_four p
        have : (parentLinkLen p - 2) % 2 = 0 := by omega
        simp [this]
  | portEdge i u p hp t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega
  | bitLeaf i u h0 b =>
      simp [skelParent] at h; subst h; simp [bipartColor]
  | tripleCenter j v => simp [skelParent] at h
  | arm j v r t =>
      simp only [skelParent] at h
      split_ifs at h with ht
      · injection h with h; subst h; simp [bipartColor, ht]
      · injection h with h; subst h; simp [bipartColor]; omega

lemma bipartColor_crossEdge {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    {L P : ℕ} (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L))
    {x y : TransferVertex S L P} (h : crossEdge G L P x y) :
    bipartColor x ≠ bipartColor y := by
  cases x <;> cases y <;> simp only [crossEdge] at h
  rename_i _ _ _ _ _ _ t
  rcases h with ⟨ht, _, _, _⟩
  obtain ⟨k, hk⟩ := hL.1
  have hodd : t.val % 2 = 1 := by omega
  simp [bipartColor, hodd]

/-- `transferGraph` is bipartite, witnessed by `bipartColor`. -/
theorem transferGraph_bipartite {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    ∀ x y : TransferVertex S L P,
      (transferGraph G L P hL hP).Adj x y → bipartColor x ≠ bipartColor y := by
  intro x y h
  rcases h with h | h | h | h
  · exact bipartColor_skelParent h
  · exact (bipartColor_skelParent h).symm
  · exact bipartColor_crossEdge G hL h
  · exact (bipartColor_crossEdge G hL h).symm

/-! ### Connectivity -/

/-- Every vertex is reachable from its skeleton root (`header` or `tripleCenter j v`). -/
lemma reachable_skelParent_chain {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    ∀ (x : TransferVertex S L P),
      (transferGraph G L P hL hP).Reachable x .header ∨
      ∃ j v, (transferGraph G L P hL hP).Reachable x (.tripleCenter j v) := by
  intro x
  induction hd : skelDepth x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
      cases hpar : skelParent x with
      | none =>
          cases x with
          | header => exact Or.inl (SimpleGraph.Reachable.refl _)
          | tripleCenter j v => exact Or.inr ⟨j, v, SimpleGraph.Reachable.refl _⟩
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
          | arm _ _ _ _ => simp [skelParent] at hpar; split_ifs at hpar
      | some y =>
          have hlt : skelDepth y < d := hd ▸ skelDepth_parent_lt hpar
          have hadj : (transferGraph G L P hL hP).Adj x y := Or.inl hpar
          rcases ih (skelDepth y) hlt y rfl with hy | ⟨j, v, hy⟩
          · exact Or.inl (hadj.reachable.trans hy)
          · exact Or.inr ⟨j, v, hadj.reachable.trans hy⟩

lemma portNode_reachable_header {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i)) :
    (transferGraph G L P hL hP).Reachable (.portNode i u p) .header := by
  suffices h : ∀ (x : TransferVertex S L P),
      (∀ j v, x ≠ .tripleCenter j v) →
      (∀ j v r t, x ≠ .arm j v r t) →
      (transferGraph G L P hL hP).Reachable x .header by
    exact h (.portNode i u p) (by simp) (by simp)
  intro x
  induction hd : skelDepth x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
      intro hnt hna
      cases hpar : skelParent x with
      | none =>
          cases x with
          | header => exact SimpleGraph.Reachable.refl _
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
          exact hadj.reachable.trans (ih (skelDepth y) hlt y rfl hynt hyna)

lemma tripleCenter_reachable_arm {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (j : S.TripleClass) (v : Fin 4) (r : Fin 3) :
    ∀ (t : Fin (L - 1)),
      (transferGraph G L P hL hP).Reachable (.tripleCenter j v) (.arm j v r t) := by
  intro ⟨t, ht⟩
  induction t with
  | zero =>
      have hadj : (transferGraph G L P hL hP).Adj (.tripleCenter j v) (.arm j v r ⟨0, ht⟩) :=
        Or.inr (Or.inl (by simp [skelParent]))
      exact hadj.reachable
  | succ k ih =>
      have hprev := ih (by omega)
      have hadj : (transferGraph G L P hL hP).Adj (.arm j v r ⟨k, by omega⟩)
          (.arm j v r ⟨k + 1, ht⟩) :=
        Or.inr (Or.inl (by simp [skelParent]))
      exact hprev.trans hadj.reachable

lemma tripleCenter_reachable_header {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (j : S.TripleClass) (v : Fin 4) :
    (transferGraph G L P hL hP).Reachable (.tripleCenter j v) .header := by
  obtain ⟨u, hu, _⟩ := G.existsUnique_bit0_adj j v
  have hL2 : 2 ≤ L - 1 := by rcases hL.2 with rfl | h <;> omega
  let tip : Fin (L - 1) := ⟨L - 2, by omega⟩
  have h1 : (transferGraph G L P hL hP).Reachable (.tripleCenter j v) (.arm j v 0 tip) :=
    tripleCenter_reachable_arm G L P hL hP j v 0 tip
  have hcross : crossEdge G L P
      (.portNode (S.incBits j 0) u (portLeafNode S (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0)))
      (.arm j v 0 tip) :=
    ⟨by dsimp [tip]; omega, rfl, rfl, hu⟩
  have h2 : (transferGraph G L P hL hP).Adj (.arm j v 0 tip)
      (.portNode (S.incBits j 0) u (portLeafNode S (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0))) :=
    Or.inr (Or.inr (Or.inr hcross))
  exact (h1.trans h2.reachable).trans (portNode_reachable_header G L P hL hP _ _ _)

/-- `transferGraph` is connected. -/
theorem transferGraph_connected {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P) :
    (transferGraph G L P hL hP).Connected := by
  refine ⟨fun x y => ?_⟩
  have hx : (transferGraph G L P hL hP).Reachable x .header := by
    rcases reachable_skelParent_chain G L P hL hP x with h | ⟨j, v, h⟩
    · exact h
    · exact h.trans (tripleCenter_reachable_header G L P hL hP j v)
  have hy : (transferGraph G L P hL hP).Reachable y .header := by
    rcases reachable_skelParent_chain G L P hL hP y with h | ⟨j, v, h⟩
    · exact h
    · exact h.trans (tripleCenter_reachable_header G L P hL hP j v)
  exact hx.trans hy.symm

/-! ### Exact Adjacency and Degree Lemmas -/

section Degrees

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)

lemma L_sub_one_ge_two {L : ℕ} (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) : 2 ≤ L - 1 := by
  rcases hL.2 with rfl | h <;> omega

lemma adj_header_iff (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj .header y ↔
      y = .headerLeafLink ⟨0, by omega⟩ ∨
      y = .headerMasterLink ⟨0, by omega⟩ ∨
      y = .heap ⟨0, by omega⟩ := by
  constructor
  · rintro (h | h | h | h)
    · simp [skelParent] at h
    · cases y with
      | headerLeafLink t =>
          simp only [skelParent] at h
          split_ifs at h with ht
          · left; congr 1; exact Fin.ext ht
          · simp at h
      | headerMasterLink t =>
          simp only [skelParent] at h
          split_ifs at h with ht
          · right; left; congr 1; exact Fin.ext ht
          · simp at h
      | heap p =>
          simp only [skelParent] at h
          split_ifs at h with hp
          · right; right; congr 1; exact Fin.ext hp
          · simp at h
      | header | headerLeaf | masterNode _ | masterEdge _ _ _ | anchorFiller _ _
      | bitLink _ _ _ | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _
      | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl | rfl) <;> exact Or.inr (Or.inl (by simp [skelParent]))

lemma degree_header :
    (transferGraph G L P hL hP).degree .header = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (transferGraph G L P hL hP).neighborFinset .header =
      {.headerLeafLink ⟨0, by omega⟩, .headerMasterLink ⟨0, by omega⟩,
       .heap ⟨0, by omega⟩} := by
    ext y
    simp [SimpleGraph.mem_neighborFinset, adj_header_iff]
  rw [hset]
  rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]

lemma adj_headerLeaf_iff (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj .headerLeaf y ↔
      y = .headerLeafLink ⟨16, by omega⟩ := by
  constructor
  · rintro (h | h | h | h)
    · simp [skelParent] at h; exact h.symm
    · cases y <;> simp only [skelParent] at h
      all_goals try split_ifs at h
      all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro rfl
    exact Or.inl (by simp [skelParent])

lemma degree_headerLeaf :
    (transferGraph G L P hL hP).degree .headerLeaf = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (transferGraph G L P hL hP).neighborFinset .headerLeaf =
      {.headerLeafLink ⟨16, by omega⟩} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_headerLeaf_iff]
  rw [hset, Finset.card_singleton]

lemma adj_headerLeafLink_iff (t : Fin 17) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.headerLeafLink t) y ↔
      y = (if _h : t.val = 0 then .header else .headerLeafLink ⟨t.val - 1, by omega⟩) ∨
      y = (if h : t.val + 1 < 17 then .headerLeafLink ⟨t.val + 1, h⟩ else .headerLeaf) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right
      cases y with
      | headerLeaf =>
          simp only [skelParent] at h
          have h1 := Option.some.inj h
          injection h1 with ht_eq
          have ht : t.val = 16 := by simpa using congrArg Fin.val ht_eq.symm
          simp [ht]
      | headerLeafLink t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with ht_eq
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val ht_eq
            have hlt : t.val + 1 < 17 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | header | headerMasterLink _ | heap _ | masterNode _ | masterEdge _ _ _
      | anchorFiller _ _ | bitLink _ _ _ | portNode _ _ _ | portEdge _ _ _ _ _
      | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with hlt
      · simp only [skelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]
        simp
      · simp only [skelParent]
        congr 1; congr 1; apply Fin.ext; dsimp; omega

lemma degree_headerLeafLink (t : Fin 17) :
    (transferGraph G L P hL hP).degree (.headerLeafLink t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .header else .headerLeafLink ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    if h : t.val + 1 < 17 then .headerLeafLink ⟨t.val + 1, h⟩ else .headerLeaf
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs <;> simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.headerLeafLink t) = {a, b} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_headerLeafLink_iff, a, b]
  rw [hset, Finset.card_pair hab]

lemma adj_headerMasterLink_iff (t : Fin 19) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.headerMasterLink t) y ↔
      y = (if _h : t.val = 0 then .header else .headerMasterLink ⟨t.val - 1, by omega⟩) ∨
      y = (if h : t.val + 1 < 19 then .headerMasterLink ⟨t.val + 1, h⟩ else .masterNode .root) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right
      cases y with
      | masterNode u =>
          simp only [skelParent] at h
          split_ifs at h with hu
          · have h1 := Option.some.inj h
            injection h1 with ht_eq
            have ht : t.val = 18 := by simpa using congrArg Fin.val ht_eq.symm
            subst hu; simp [ht]
          · simp at h
      | headerMasterLink t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with ht_eq
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val ht_eq
            have hlt : t.val + 1 < 19 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | header | headerLeaf | headerLeafLink _ | heap _ | masterEdge _ _ _
      | anchorFiller _ _ | bitLink _ _ _ | portNode _ _ _ | portEdge _ _ _ _ _
      | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with hlt
      · simp only [skelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]
        simp
      · simp only [skelParent, dite_true]
        congr 1; congr 1; apply Fin.ext; dsimp; omega

lemma degree_headerMasterLink (t : Fin 19) :
    (transferGraph G L P hL hP).degree (.headerMasterLink t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .header else .headerMasterLink ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    if h : t.val + 1 < 19 then .headerMasterLink ⟨t.val + 1, h⟩ else .masterNode .root
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs <;> simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.headerMasterLink t) = {a, b} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_headerMasterLink_iff, a, b]
  rw [hset, Finset.card_pair hab]

lemma adj_heap_iff (p : Fin P) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.heap p) y ↔
      y = (if _h : p.val = 0 then .header else .heap ⟨(p.val - 1) / 2, by omega⟩) ∨
      (∃ h1 : 2 * p.val + 1 < P, y = .heap ⟨2 * p.val + 1, h1⟩) ∨
      (∃ h2 : 2 * p.val + 2 < P, y = .heap ⟨2 * p.val + 2, h2⟩) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with hp
      · simp [hp]; exact (Option.some.inj h).symm
      · simp [hp]; exact (Option.some.inj h).symm
    · right
      cases y with
      | heap q =>
          simp only [skelParent] at h
          split_ifs at h with hq
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hq_eq
            have hval : (q.val - 1) / 2 = p.val := by simpa using congrArg Fin.val hq_eq
            have hcases : q.val = 2 * p.val + 1 ∨ q.val = 2 * p.val + 2 := by omega
            rcases hcases with h1' | h2'
            · left; exact ⟨by omega, by congr 1; exact Fin.ext h1'⟩
            · right; exact ⟨by omega, by congr 1; exact Fin.ext h2'⟩
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _
      | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left; simp only [skelParent]
      have h0 : ¬ (2 * p.val + 1 = 0) := by omega
      simp only [h0, dite_false]
      congr 1; congr 1; apply Fin.ext; dsimp; omega
    · right; left; simp only [skelParent]
      have h0 : ¬ (2 * p.val + 2 = 0) := by omega
      simp only [h0, dite_false]
      congr 1; congr 1; apply Fin.ext; dsimp; omega

lemma degree_heap_le_three (p : Fin P) :
    (transferGraph G L P hL hP).degree (.heap p) ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : TransferVertex S L P :=
    if _h : p.val = 0 then .header else .heap ⟨(p.val - 1) / 2, by omega⟩
  let s1 : Finset (TransferVertex S L P) :=
    if h1 : 2 * p.val + 1 < P then {.heap ⟨2 * p.val + 1, h1⟩} else ∅
  let s2 : Finset (TransferVertex S L P) :=
    if h2 : 2 * p.val + 2 < P then {.heap ⟨2 * p.val + 2, h2⟩} else ∅
  have hsub : (transferGraph G L P hL hP).neighborFinset (.heap p) ⊆
      ({par} ∪ s1) ∪ s2 := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, adj_heap_iff] at hy
    rcases hy with rfl | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · simp [par]
    · simp [s1, h1]
    · simp [s2, h2]
  calc
    ((transferGraph G L P hL hP).neighborFinset (.heap p)).card
        ≤ (({par} ∪ s1) ∪ s2).card := Finset.card_le_card hsub
    _ ≤ ({par} ∪ s1).card + s2.card := Finset.card_union_le _ _
    _ ≤ ({par} : Finset _).card + s1.card + s2.card := by
        have := Finset.card_union_le ({par} : Finset _) s1; omega
    _ ≤ 1 + 1 + 1 := by
        have h1 : s1.card ≤ 1 := by dsimp [s1]; split_ifs <;> simp
        have h2 : s2.card ≤ 1 := by dsimp [s2]; split_ifs <;> simp
        simp; omega
    _ = 3 := rfl

lemma degree_heap_eq_two_iff (p : Fin P) :
    (transferGraph G L P hL hP).degree (.heap p) = 2 ↔
      2 * p.val + 1 < P ∧ ¬ (2 * p.val + 2 < P) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : TransferVertex S L P :=
    if _h : p.val = 0 then .header else .heap ⟨(p.val - 1) / 2, by omega⟩
  by_cases h1 : 2 * p.val + 1 < P
  · by_cases h2 : 2 * p.val + 2 < P
    · have hset : (transferGraph G L P hL hP).neighborFinset (.heap p) =
          {par, .heap ⟨2 * p.val + 1, h1⟩, .heap ⟨2 * p.val + 2, h2⟩} := by
        ext y; simp [SimpleGraph.mem_neighborFinset, adj_heap_iff, par, h1, h2]
      have hne1 : par ≠ .heap ⟨2 * p.val + 1, h1⟩ := by
        dsimp [par]; split_ifs
        · simp
        · simp [Fin.ext_iff]; omega
      have hne2 : par ≠ .heap ⟨2 * p.val + 2, h2⟩ := by
        dsimp [par]; split_ifs
        · simp
        · simp [Fin.ext_iff]; omega
      have hne3 : (TransferVertex.heap (S := S) (L := L) ⟨2 * p.val + 1, h1⟩) ≠
          .heap ⟨2 * p.val + 2, h2⟩ := by simp [Fin.ext_iff]
      rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_pair hne3]
      simp [h1, h2]
    · have hset : (transferGraph G L P hL hP).neighborFinset (.heap p) =
          {par, .heap ⟨2 * p.val + 1, h1⟩} := by
        ext y; simp [SimpleGraph.mem_neighborFinset, adj_heap_iff, par, h1, h2]
      have hne1 : par ≠ .heap ⟨2 * p.val + 1, h1⟩ := by
        dsimp [par]; split_ifs
        · simp
        · simp [Fin.ext_iff]; omega
      rw [hset, Finset.card_pair hne1]
      simp [h1, h2]
  · have h2 : ¬ (2 * p.val + 2 < P) := by omega
    have hset : (transferGraph G L P hL hP).neighborFinset (.heap p) = {par} := by
      ext y; simp [SimpleGraph.mem_neighborFinset, adj_heap_iff, par, h1, h2]
    rw [hset, Finset.card_singleton]
    simp [h1]

lemma adj_masterEdge_iff (u : BinNode (masterTree S)) (hu : u ≠ .root)
    (t : Fin (parentLinkLen u - 1)) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.masterEdge u hu t) y ↔
      y = (if _h : t.val = 0 then .masterNode (u.parent hu)
           else .masterEdge u hu ⟨t.val - 1, by omega⟩) ∨
      y = (if h : t.val + 1 < parentLinkLen u - 1 then .masterEdge u hu ⟨t.val + 1, h⟩
           else .masterNode u) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right
      cases y with
      | masterNode u' =>
          simp only [skelParent] at h
          split_ifs at h with hu'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hu_eq ht_eq
            subst u'
            have hval : parentLinkLen u - 2 = t.val := by
              simpa using congrArg Fin.val (eq_of_heq ht_eq)
            have hge := parentLinkLen_ge_four u
            have hnot : ¬ (t.val + 1 < parentLinkLen u - 1) := by omega
            simp [hnot]
      | masterEdge u' hu' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with hu_eq ht_eq
            subst u'
            have hval : t'.val - 1 = t.val := by
              simpa using congrArg Fin.val (eq_of_heq ht_eq)
            have hlt : t.val + 1 < parentLinkLen u - 1 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | anchorFiller _ _ | bitLink _ _ _ | portNode _ _ _ | portEdge _ _ _ _ _
      | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with hlt
      · simp only [skelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]
        simp
      · simp only [skelParent, hu, dite_false]
        congr 1; congr 1; apply Fin.ext; dsimp; have := parentLinkLen_ge_four u; omega

lemma degree_masterEdge (u : BinNode (masterTree S)) (hu : u ≠ .root)
    (t : Fin (parentLinkLen u - 1)) :
    (transferGraph G L P hL hP).degree (.masterEdge u hu t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .masterNode (u.parent hu) else .masterEdge u hu ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    if h : t.val + 1 < parentLinkLen u - 1 then .masterEdge u hu ⟨t.val + 1, h⟩
    else .masterNode u
  have hab : a ≠ b := by
    have hge := parentLinkLen_ge_four u
    dsimp [a, b]
    split_ifs <;> first | omega | simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.masterEdge u hu t) = {a, b} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_masterEdge_iff, a, b]
  rw [hset, Finset.card_pair hab]

lemma adj_anchorFiller_iff (i : S.BitClass) (h1 : S.bitSize i = 1) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.anchorFiller i h1) y ↔
      y = .masterNode (anchorNode S i) := by
  constructor
  · rintro (h | h | h | h)
    · simp [skelParent] at h; exact h.symm
    · cases y <;> simp only [skelParent] at h
      all_goals try split_ifs at h
      all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro rfl; exact Or.inl (by simp [skelParent])

lemma degree_anchorFiller (i : S.BitClass) (h1 : S.bitSize i = 1) :
    (transferGraph G L P hL hP).degree (.anchorFiller i h1) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (transferGraph G L P hL hP).neighborFinset (.anchorFiller i h1) =
      {.masterNode (anchorNode S i)} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_anchorFiller_iff]
  rw [hset, Finset.card_singleton]

lemma adj_masterNode_iff (p : BinNode (masterTree S)) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.masterNode p) y ↔
      y = (if hp : p = .root then .headerMasterLink ⟨18, by omega⟩
           else .masterEdge p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩) ∨
      (∃ hp : p.isLeaf = false,
        y = .masterEdge (p.leftChild hp) (BinNode.leftChild_ne_root p hp)
              ⟨0, by have := parentLinkLen_ge_four (p.leftChild hp); omega⟩ ∨
        y = .masterEdge (p.rightChild hp) (BinNode.rightChild_ne_root p hp)
              ⟨0, by have := parentLinkLen_ge_four (p.rightChild hp); omega⟩) ∨
      (∃ i : S.BitClass, anchorNode S i = p ∧
        ((∃ h1 : S.bitSize i = 1, y = .anchorFiller i h1) ∨
         (∃ u : Fin (S.bitSize i), y = .bitLink i u ⟨0, by omega⟩))) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with hp
      · simp [hp]; exact (Option.some.inj h).symm
      · simp [hp]; exact (Option.some.inj h).symm
    · right
      cases y with
      | masterEdge u hu t =>
          simp only [skelParent] at h
          split_ifs at h with ht
          · have h1 := Option.some.inj h
            injection h1 with hp_eq
            have hpeq := (BinNode.parent_eq_iff u p hu).mp hp_eq
            rcases hpeq with ⟨hleaf, rfl | rfl⟩
            · left; exact ⟨hleaf, Or.inl (by congr 1; exact Fin.ext ht)⟩
            · left; exact ⟨hleaf, Or.inr (by congr 1; exact Fin.ext ht)⟩
          · simp at h
      | anchorFiller i h1 =>
          simp only [skelParent] at h
          have h1' := Option.some.inj h
          injection h1' with hp_eq
          right; exact ⟨i, hp_eq, Or.inl ⟨h1, rfl⟩⟩
      | bitLink i u t =>
          simp only [skelParent] at h
          split_ifs at h with ht
          · have h1 := Option.some.inj h
            injection h1 with hp_eq
            right; exact ⟨i, hp_eq, Or.inr ⟨u, by congr 1; exact Fin.ext ht⟩⟩
          · simp at h
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _
      | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | ⟨hp, rfl | rfl⟩ | ⟨i, rfl, ⟨h1, rfl⟩ | ⟨u, rfl⟩⟩)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left; simp [skelParent, BinNode.parent_leftChild]
    · right; left; simp [skelParent, BinNode.parent_rightChild]
    · right; left; simp [skelParent]
    · right; left; simp [skelParent]

lemma degree_masterNode (p : BinNode (masterTree S)) :
    (transferGraph G L P hL hP).degree (.masterNode p) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : TransferVertex S L P :=
    if hp : p = .root then .headerMasterLink ⟨18, by omega⟩
    else .masterEdge p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩
  cases hleaf : p.isLeaf with
  | false =>
      let l : TransferVertex S L P :=
        .masterEdge (p.leftChild hleaf) (BinNode.leftChild_ne_root p hleaf)
          ⟨0, by have := parentLinkLen_ge_four (p.leftChild hleaf); omega⟩
      let r : TransferVertex S L P :=
        .masterEdge (p.rightChild hleaf) (BinNode.rightChild_ne_root p hleaf)
          ⟨0, by have := parentLinkLen_ge_four (p.rightChild hleaf); omega⟩
      have hset : (transferGraph G L P hL hP).neighborFinset (.masterNode p) = {par, l, r} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, adj_masterNode_iff]
        constructor
        · rintro (rfl | ⟨_, rfl | rfl⟩ | ⟨i, hi, _⟩)
          · simp [par]
          · simp [l]
          · simp [r]
          · exfalso
            have := isLeaf_anchorNode S i
            rw [hi, hleaf] at this
            contradiction
        · intro hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hleaf, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨hleaf, Or.inr rfl⟩)
      have hne_pl : par ≠ l := by
        dsimp [par, l]; split_ifs with hp
        · simp
        · intro heq; injection heq with h1 _
          have hdep := BinNode.depth_parent (p.leftChild hleaf) (BinNode.leftChild_ne_root p hleaf)
          rw [BinNode.parent_leftChild] at hdep
          rw [← h1] at hdep
          omega
      have hne_pr : par ≠ r := by
        dsimp [par, r]; split_ifs with hp
        · simp
        · intro heq; injection heq with h1 _
          have hdep := BinNode.depth_parent (p.rightChild hleaf) (BinNode.rightChild_ne_root p hleaf)
          rw [BinNode.parent_rightChild] at hdep
          rw [← h1] at hdep
          omega
      have hne_lr : l ≠ r := by
        intro heq; injection heq with h1 _
        exact BinNode.leftChild_ne_rightChild p hleaf h1
      rw [hset, Finset.card_insert_of_notMem (by simp [hne_pl, hne_pr]),
          Finset.card_pair hne_lr]
  | true =>
      obtain ⟨i, hi, huniq⟩ := existsUnique_anchorNode_of_isLeaf S p hleaf
      rcases S.hBitSize i with h1 | h2
      · let a : TransferVertex S L P := .anchorFiller i h1
        let b : TransferVertex S L P := .bitLink i ⟨0, by omega⟩ ⟨0, by omega⟩
        have hset : (transferGraph G L P hL hP).neighborFinset (.masterNode p) = {par, a, b} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, adj_masterNode_iff]
          constructor
          · rintro (rfl | ⟨hp, _⟩ | ⟨i', hi', ⟨h1', rfl⟩ | ⟨u, rfl⟩⟩)
            · simp [par]
            · rw [hleaf] at hp; contradiction
            · have heq : i' = i := huniq i' hi'
              subst heq; simp [a]
            · have heq : i' = i := huniq i' hi'
              subst heq
              have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst hu; simp [b]
          · intro hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨i, hi, Or.inl ⟨h1, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨i, hi, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩)
        have hne_pa : par ≠ a := by dsimp [par, a]; split_ifs <;> simp
        have hne_pb : par ≠ b := by dsimp [par, b]; split_ifs <;> simp
        have hne_ab : a ≠ b := by simp [a, b]
        rw [hset, Finset.card_insert_of_notMem (by simp [hne_pa, hne_pb]),
            Finset.card_pair hne_ab]
      · let a : TransferVertex S L P := .bitLink i ⟨0, by omega⟩ ⟨0, by omega⟩
        let b : TransferVertex S L P := .bitLink i ⟨1, by omega⟩ ⟨0, by omega⟩
        have hset : (transferGraph G L P hL hP).neighborFinset (.masterNode p) = {par, a, b} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, adj_masterNode_iff]
          constructor
          · rintro (rfl | ⟨hp, _⟩ | ⟨i', hi', ⟨h1', rfl⟩ | ⟨u, rfl⟩⟩)
            · simp [par]
            · rw [hleaf] at hp; contradiction
            · have heq : i' = i := huniq i' hi'; subst heq; omega
            · have heq : i' = i := huniq i' hi'; subst heq
              have hu : u.val = 0 ∨ u.val = 1 := by omega
              rcases hu with h0 | h1'
              · rw [show u = ⟨0, by omega⟩ from Fin.ext h0]; simp [a]
              · rw [show u = ⟨1, by omega⟩ from Fin.ext h1']; simp [b]
          · intro hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨i, hi, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩)
            · exact Or.inr (Or.inr ⟨i, hi, Or.inr ⟨⟨1, by omega⟩, rfl⟩⟩)
        have hne_pa : par ≠ a := by dsimp [par, a]; split_ifs <;> simp
        have hne_pb : par ≠ b := by dsimp [par, b]; split_ifs <;> simp
        have hne_ab : a ≠ b := by simp [a, b, Fin.ext_iff]
        rw [hset, Finset.card_insert_of_notMem (by simp [hne_pa, hne_pb]),
            Finset.card_pair hne_ab]

lemma degree_anchor (i : S.BitClass) :
    (transferGraph G L P hL hP).degree (TransferVertex.anchor S L P i) = 3 :=
  degree_masterNode G L P hL hP (anchorNode S i)

lemma adj_bitLink_iff (i : S.BitClass) (u : Fin (S.bitSize i)) (t : Fin 11)
    (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.bitLink i u t) y ↔
      y = (if _h : t.val = 0 then .masterNode (anchorNode S i)
           else .bitLink i u ⟨t.val - 1, by omega⟩) ∨
      y = (if h : t.val + 1 < 11 then .bitLink i u ⟨t.val + 1, h⟩
           else .portNode i u .root) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right
      cases y with
      | portNode i' u' p' =>
          simp only [skelParent] at h
          split_ifs at h with hp'
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3'
            subst h1'
            have hu : u' = u := eq_of_heq h2'
            subst hu; subst hp'
            have ht : t.val = 10 := by simpa using congrArg Fin.val h3'.symm
            simp [ht]
          · simp at h
      | bitLink i' u' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3'
            subst h1'
            have hu : u' = u := eq_of_heq h2'
            subst hu
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val h3'
            have hlt : t.val + 1 < 11 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | portEdge _ _ _ _ _
      | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with hlt
      · simp only [skelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]
        simp
      · simp only [skelParent, dite_true]
        congr 1; congr 1; apply Fin.ext; dsimp; omega

lemma degree_bitLink (i : S.BitClass) (u : Fin (S.bitSize i)) (t : Fin 11) :
    (transferGraph G L P hL hP).degree (.bitLink i u t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .masterNode (anchorNode S i) else .bitLink i u ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    if h : t.val + 1 < 11 then .bitLink i u ⟨t.val + 1, h⟩ else .portNode i u .root
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs <;> simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.bitLink i u t) = {a, b} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_bitLink_iff, a, b]
  rw [hset, Finset.card_pair hab]

lemma adj_portEdge_iff (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) (t : Fin (parentLinkLen p - 1))
    (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.portEdge i u p hp t) y ↔
      y = (if _h : t.val = 0 then .portNode i u (p.parent hp)
           else .portEdge i u p hp ⟨t.val - 1, by omega⟩) ∨
      y = (if h : t.val + 1 < parentLinkLen p - 1 then .portEdge i u p hp ⟨t.val + 1, h⟩
           else .portNode i u p) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right
      cases y with
      | portNode i' u' p' =>
          simp only [skelParent] at h
          split_ifs at h with hp'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3' h5'
            subst i'
            have hu : u' = u := eq_of_heq h2'
            subst u'
            have hpeq : p' = p := eq_of_heq h3'
            subst p'
            have hval : parentLinkLen p - 2 = t.val := by
              simpa using congrArg Fin.val (eq_of_heq h5')
            have hge := parentLinkLen_ge_four p
            have hnot : ¬ (t.val + 1 < parentLinkLen p - 1) := by omega
            simp [hnot]
      | portEdge i' u' p' hp' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3' h5'
            subst i'
            have hu : u' = u := eq_of_heq h2'
            subst u'
            have hpeq : p' = p := eq_of_heq h3'
            subst p'
            have hval : t'.val - 1 = t.val := by
              simpa using congrArg Fin.val (eq_of_heq h5')
            have hlt : t.val + 1 < parentLinkLen p - 1 := by omega
            simp only [hlt, dite_true]
            congr 1; apply Fin.ext; dsimp; omega
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | rfl)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left
      split_ifs with hlt
      · simp only [skelParent]
        have h0 : ¬ (t.val + 1 = 0) := by omega
        simp only [h0, dite_false]
        simp
      · simp only [skelParent, hp, dite_false]
        congr 1; congr 1; apply Fin.ext; dsimp; have := parentLinkLen_ge_four p; omega

lemma degree_portEdge (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) (t : Fin (parentLinkLen p - 1)) :
    (transferGraph G L P hL hP).degree (.portEdge i u p hp t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .portNode i u (p.parent hp)
    else .portEdge i u p hp ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    if h : t.val + 1 < parentLinkLen p - 1 then .portEdge i u p hp ⟨t.val + 1, h⟩
    else .portNode i u p
  have hab : a ≠ b := by
    have hge := parentLinkLen_ge_four p
    dsimp [a, b]
    split_ifs <;> first | omega | simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.portEdge i u p hp t) = {a, b} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_portEdge_iff, a, b]
  rw [hset, Finset.card_pair hab]

lemma adj_bitLeaf_iff (i : S.BitClass) (u : Fin (S.bitSize i))
    (h0 : (S.incTriples i).length = 0) (b : Fin 2) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.bitLeaf i u h0 b) y ↔
      y = .portNode i u .root := by
  constructor
  · rintro (h | h | h | h)
    · simp [skelParent] at h; exact h.symm
    · cases y <;> simp only [skelParent] at h
      all_goals try split_ifs at h
      all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro rfl; exact Or.inl (by simp [skelParent])

lemma degree_bitLeaf (i : S.BitClass) (u : Fin (S.bitSize i))
    (h0 : (S.incTriples i).length = 0) (b : Fin 2) :
    (transferGraph G L P hL hP).degree (.bitLeaf i u h0 b) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (transferGraph G L P hL hP).neighborFinset (.bitLeaf i u h0 b) =
      {.portNode i u .root} := by
    ext y; simp [SimpleGraph.mem_neighborFinset, adj_bitLeaf_iff]
  rw [hset, Finset.card_singleton]

lemma adj_portNode_iff (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.portNode i u p) y ↔
      y = (if hp : p = .root then .bitLink i u ⟨10, by omega⟩
           else .portEdge i u p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩) ∨
      (∃ hp : p.isLeaf = false,
        y = .portEdge i u (p.leftChild hp) (BinNode.leftChild_ne_root p hp)
              ⟨0, by have := parentLinkLen_ge_four (p.leftChild hp); omega⟩ ∨
        y = .portEdge i u (p.rightChild hp) (BinNode.rightChild_ne_root p hp)
              ⟨0, by have := parentLinkLen_ge_four (p.rightChild hp); omega⟩) ∨
      (p = .root ∧ ∃ (h0 : (S.incTriples i).length = 0) (b : Fin 2), y = .bitLeaf i u h0 b) ∨
      crossEdge G L P (.portNode i u p) y := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with hp
      · simp [hp]; exact (Option.some.inj h).symm
      · simp [hp]; exact (Option.some.inj h).symm
    · right
      cases y with
      | portEdge i' u' q' hq' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3'
            subst h1'
            have hu : u' = u := eq_of_heq h2'
            subst hu
            have hp_eq : q'.parent hq' = p := eq_of_heq h3'
            rcases (BinNode.parent_eq_iff q' p hq').mp hp_eq with ⟨hleaf, rfl | rfl⟩
            · left; exact ⟨hleaf, Or.inl (by congr 1; exact Fin.ext ht')⟩
            · left; exact ⟨hleaf, Or.inr (by congr 1; exact Fin.ext ht')⟩
          · simp at h
      | bitLeaf i' u' h0' b' =>
          simp only [skelParent] at h
          have h1 := Option.some.inj h
          injection h1 with h1' h2' h3'
          subst h1'
          have hu : u' = u := eq_of_heq h2'
          subst hu
          have hp_eq : p = .root := (eq_of_heq h3').symm
          right; left; exact ⟨hp_eq, h0', b', rfl⟩
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | portNode _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · right; right; right; exact h
    · cases y <;> simp [crossEdge] at h
  · rintro (rfl | ⟨hp, rfl | rfl⟩ | ⟨rfl, h0, b, rfl⟩ | h)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left; simp [skelParent, BinNode.parent_leftChild]
    · right; left; simp [skelParent, BinNode.parent_rightChild]
    · right; left; simp [skelParent]
    · right; right; left; exact h

lemma degree_portNode (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) :
    (transferGraph G L P hL hP).degree (.portNode i u p) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let par : TransferVertex S L P :=
    if hp : p = .root then .bitLink i u ⟨10, by omega⟩
    else .portEdge i u p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩
  cases hleaf : p.isLeaf with
  | false =>
      let l : TransferVertex S L P :=
        .portEdge i u (p.leftChild hleaf) (BinNode.leftChild_ne_root p hleaf)
          ⟨0, by have := parentLinkLen_ge_four (p.leftChild hleaf); omega⟩
      let r : TransferVertex S L P :=
        .portEdge i u (p.rightChild hleaf) (BinNode.rightChild_ne_root p hleaf)
          ⟨0, by have := parentLinkLen_ge_four (p.rightChild hleaf); omega⟩
      have hset : (transferGraph G L P hL hP).neighborFinset (.portNode i u p) = {par, l, r} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, adj_portNode_iff]
        constructor
        · rintro (rfl | ⟨_, rfl | rfl⟩ | ⟨rfl, h0, _, _⟩ | hcross)
          · simp [par]
          · simp [l]
          · simp [r]
          · exfalso
            have ht : portTree S i = .leaf 0 := mkBalTree_of_le_one (by omega)
            have := BinNode.isLeaf_root_of_eq_leaf ht
            rw [hleaf] at this
            contradiction
          · exfalso
            cases y <;> simp only [crossEdge] at hcross
            rcases hcross with ⟨_, hi, hp_eq, _⟩
            have := isLeaf_portLeafNode S i _ (hi ▸ S.incTriples_mem_of_incBits _ _)
            rw [← hp_eq, hleaf] at this
            contradiction
        · intro hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hleaf, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨hleaf, Or.inr rfl⟩)
      have hne_pl : par ≠ l := by
        dsimp [par, l]; split_ifs with hp
        · simp
        · intro heq; injection heq with _ _ h3 _
          have hdep := BinNode.depth_parent (p.leftChild hleaf) (BinNode.leftChild_ne_root p hleaf)
          rw [BinNode.parent_leftChild] at hdep
          rw [← h3] at hdep
          omega
      have hne_pr : par ≠ r := by
        dsimp [par, r]; split_ifs with hp
        · simp
        · intro heq; injection heq with _ _ h3 _
          have hdep := BinNode.depth_parent (p.rightChild hleaf) (BinNode.rightChild_ne_root p hleaf)
          rw [BinNode.parent_rightChild] at hdep
          rw [← h3] at hdep
          omega
      have hne_lr : l ≠ r := by
        intro heq; injection heq with _ _ h3 _
        exact BinNode.leftChild_ne_rightChild p hleaf h3
      rw [hset, Finset.card_insert_of_notMem (by simp [hne_pl, hne_pr]),
          Finset.card_pair hne_lr]
  | true =>
      by_cases hlen : (S.incTriples i).length = 0
      · have hproot : p = .root :=
          BinNode.eq_root_of_eq_leaf (mkBalTree_of_le_one (by omega) : portTree S i = .leaf 0) p
        subst hproot
        let a : TransferVertex S L P := .bitLeaf i u hlen 0
        let b : TransferVertex S L P := .bitLeaf i u hlen 1
        have hset : (transferGraph G L P hL hP).neighborFinset (.portNode i u .root) =
            {par, a, b} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, adj_portNode_iff]
          constructor
          · rintro (rfl | ⟨hp, _⟩ | ⟨_, _, b', rfl⟩ | hcross)
            · simp [par]
            · rw [hleaf] at hp; contradiction
            · have hb' : b' = 0 ∨ b' = 1 := by
                rcases b' with ⟨bv, hbv⟩
                have : bv = 0 ∨ bv = 1 := by omega
                rcases this with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              rcases hb' with rfl | rfl <;> simp [a, b]
            · exfalso
              cases y <;> simp only [crossEdge] at hcross
              rcases hcross with ⟨_, hi, _, _⟩
              have hmem := hi ▸ S.incTriples_mem_of_incBits _ _
              have := List.length_pos_of_mem hmem
              omega
          · intro hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hlen, 0, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hlen, 1, rfl⟩))
        have hne_pa : par ≠ a := by dsimp [par, a]; simp
        have hne_pb : par ≠ b := by dsimp [par, b]; simp
        have hne_ab : a ≠ b := by simp [a, b]
        rw [hset, Finset.card_insert_of_notMem (by simp [hne_pa, hne_pb]),
            Finset.card_pair hne_ab]
      · have hpos : 0 < (S.incTriples i).length := Nat.pos_of_ne_zero hlen
        obtain ⟨⟨j, hj⟩, hjp, huniq⟩ := existsUnique_portLeafNode_of_isLeaf S i hpos p hleaf
        obtain ⟨r, hr⟩ := (S.hIncConsistent i j).mp hj
        have hcard2 := G.bit_deg_two i u j hj
        obtain ⟨v₁, v₂, hvne, hvset⟩ := Finset.card_eq_two.mp hcard2
        have hL2 := L_sub_one_ge_two hL
        let tip : Fin (L - 1) := ⟨L - 2, by omega⟩
        let a : TransferVertex S L P := .arm j v₁ r tip
        let b : TransferVertex S L P := .arm j v₂ r tip
        have hv1_adj : G.adj i u j v₁ := by
          have : v₁ ∈ Finset.univ.filter fun v => G.adj i u j v := by rw [hvset]; simp
          exact (Finset.mem_filter.mp this).2
        have hv2_adj : G.adj i u j v₂ := by
          have : v₂ ∈ Finset.univ.filter fun v => G.adj i u j v := by rw [hvset]; simp
          exact (Finset.mem_filter.mp this).2
        have hset : (transferGraph G L P hL hP).neighborFinset (.portNode i u p) =
            {par, a, b} := by
          ext y
          rw [SimpleGraph.mem_neighborFinset, adj_portNode_iff]
          constructor
          · rintro (rfl | ⟨hp, _⟩ | ⟨_, h0, _, _⟩ | hcross)
            · simp [par]
            · rw [hleaf] at hp; contradiction
            · omega
            · cases y with
              | arm j' v' r' t' =>
                  simp only [crossEdge] at hcross
                  rcases hcross with ⟨ht', hi', hp', hadj'⟩
                  have hj'mem : j' ∈ S.incTriples i := hi' ▸ S.incTriples_mem_of_incBits j' r'
                  have hj'eq : (⟨j', hj'mem⟩ : { x // x ∈ S.incTriples i }) = ⟨j, hj⟩ :=
                    huniq ⟨j', hj'mem⟩ hp'.symm
                  have hjeq : j' = j := congrArg Subtype.val hj'eq
                  subst j'
                  have hreq : r' = r := S.hIncBitsInj j (hi'.trans hr.symm)
                  subst r'
                  have hteq : t' = tip := Fin.ext (by dsimp [tip]; omega)
                  subst t'
                  have hvmem : v' ∈ Finset.univ.filter fun v => G.adj i u j v :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ v', hadj'⟩
                  rw [hvset] at hvmem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvmem
                  rcases hvmem with rfl | rfl <;> simp [a, b]
              | _ => simp [crossEdge] at hcross
          · intro hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [tip]; omega, hr, hjp.symm, hv1_adj⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by dsimp [tip]; omega, hr, hjp.symm, hv2_adj⟩))
        have hne_pa : par ≠ a := by dsimp [par, a]; split_ifs <;> simp
        have hne_pb : par ≠ b := by dsimp [par, b]; split_ifs <;> simp
        have hne_ab : a ≠ b := by intro h; injection h with _ h2; exact hvne h2
        rw [hset, Finset.card_insert_of_notMem (by simp [hne_pa, hne_pb]),
            Finset.card_pair hne_ab]

lemma degree_bitRep (i : S.BitClass) (u : Fin (S.bitSize i)) :
    (transferGraph G L P hL hP).degree (TransferVertex.bitRep S L P i u) = 3 :=
  degree_portNode G L P hL hP i u .root

lemma degree_port (i : S.BitClass) (u : Fin (S.bitSize i))
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) :
    (transferGraph G L P hL hP).degree (TransferVertex.port S L P i u j hj) = 3 :=
  degree_portNode G L P hL hP i u (portLeafNode S i j hj)

lemma adj_tripleCenter_iff (j : S.TripleClass) (v : Fin 4) (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.tripleCenter j v) y ↔
      ∃ r : Fin 3, y = .arm j v r ⟨0, by have := L_sub_one_ge_two hL; omega⟩ := by
  constructor
  · rintro (h | h | h | h)
    · simp [skelParent] at h
    · cases y with
      | arm j' v' r' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · have h1 := Option.some.inj h
            injection h1 with h1' h2'
            subst h1'; subst h2'
            exact ⟨r', by congr 1; exact Fin.ext ht'⟩
          · simp at h
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · cases y <;> simp [crossEdge] at h
  · rintro ⟨r, rfl⟩
    exact Or.inr (Or.inl (by simp [skelParent]))

lemma degree_tripleCenter (j : S.TripleClass) (v : Fin 4) :
    (transferGraph G L P hL hP).degree (.tripleCenter j v) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hL2 := L_sub_one_ge_two hL
  let a0 : TransferVertex S L P := .arm j v 0 ⟨0, by omega⟩
  let a1 : TransferVertex S L P := .arm j v 1 ⟨0, by omega⟩
  let a2 : TransferVertex S L P := .arm j v 2 ⟨0, by omega⟩
  have hset : (transferGraph G L P hL hP).neighborFinset (.tripleCenter j v) = {a0, a1, a2} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, adj_tripleCenter_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
        rcases r with ⟨rv, hrv⟩
        have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hr with rfl | rfl | rfl <;> simp [a0, a1, a2]
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [a0, a1, a2]),
      Finset.card_pair (by simp [a1, a2])]

lemma adj_arm_iff (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))
    (y : TransferVertex S L P) :
    (transferGraph G L P hL hP).Adj (.arm j v r t) y ↔
      y = (if _h : t.val = 0 then .tripleCenter j v else .arm j v r ⟨t.val - 1, by omega⟩) ∨
      (∃ hlt : t.val + 1 < L - 1, y = .arm j v r ⟨t.val + 1, hlt⟩) ∨
      (t.val + 1 = L - 1 ∧
        ∃ u : Fin (S.bitSize (S.incBits j r)),
          G.adj (S.incBits j r) u j v ∧
          y = TransferVertex.port S L P (S.incBits j r) u j (S.incTriples_mem_of_incBits j r)) := by
  constructor
  · rintro (h | h | h | h)
    · left
      simp only [skelParent] at h
      split_ifs at h with ht
      · simp [ht]; exact (Option.some.inj h).symm
      · simp [ht]; exact (Option.some.inj h).symm
    · right; left
      cases y with
      | arm j' v' r' t' =>
          simp only [skelParent] at h
          split_ifs at h with ht'
          · simp at h
          · have h1 := Option.some.inj h
            injection h1 with h1' h2' h3' h4'
            subst h1'; subst h2'; subst h3'
            have hval : t'.val - 1 = t.val := by simpa using congrArg Fin.val h4'
            exact ⟨by omega, by congr 1; apply Fin.ext; dsimp; omega⟩
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ =>
          simp only [skelParent] at h
          try split_ifs at h
          all_goals simp at h
    · simp [crossEdge] at h
    · right; right
      cases y with
      | portNode i u p =>
          simp only [crossEdge] at h
          rcases h with ⟨ht, hi, hp, hadj⟩
          subst hi
          exact ⟨ht, u, hadj, by subst hp; rfl⟩
      | _ => simp [crossEdge] at h
  · rintro (rfl | ⟨hlt, rfl⟩ | ⟨ht, u, hadj, rfl⟩)
    · left; simp only [skelParent]; split_ifs <;> rfl
    · right; left; simp only [skelParent]
      have h0 : ¬ (t.val + 1 = 0) := by omega
      simp only [h0, dite_false]
      simp
    · right; right; right
      exact ⟨ht, rfl, rfl, hadj⟩

lemma degree_armInterior (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))
    (ht : t.val + 1 < L - 1) :
    (transferGraph G L P hL hP).degree (.arm j v r t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let a : TransferVertex S L P :=
    if _h : t.val = 0 then .tripleCenter j v else .arm j v r ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P := .arm j v r ⟨t.val + 1, ht⟩
  have hab : a ≠ b := by
    dsimp [a, b]
    split_ifs <;> simp
  have hset : (transferGraph G L P hL hP).neighborFinset (.arm j v r t) = {a, b} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, adj_arm_iff]
    constructor
    · rintro (rfl | ⟨_, rfl⟩ | ⟨heq, _⟩)
      · simp [a]
      · simp [b]
      · omega
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ht, rfl⟩)
  rw [hset, Finset.card_pair hab]

lemma degree_armTip_live (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))
    (ht : t.val + 1 = L - 1)
    (u : Fin (S.bitSize (S.incBits j r))) (hu : G.adj (S.incBits j r) u j v) :
    (transferGraph G L P hL hP).degree (.arm j v r t) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hL2 := L_sub_one_ge_two hL
  let a : TransferVertex S L P := .arm j v r ⟨t.val - 1, by omega⟩
  let b : TransferVertex S L P :=
    TransferVertex.port S L P (S.incBits j r) u j (S.incTriples_mem_of_incBits j r)
  have huniq : ∀ u' : Fin (S.bitSize (S.incBits j r)),
      G.adj (S.incBits j r) u' j v → u' = u := by
    intro u' hu'
    have hle := G.triple_deg_le_one j v r
    have hm1 : u ∈ Finset.univ.filter (fun x => G.adj (S.incBits j r) x j v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hm2 : u' ∈ Finset.univ.filter (fun x => G.adj (S.incBits j r) x j v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u', hu'⟩
    exact Finset.card_le_one.mp hle u' hm2 u hm1
  have hset : (transferGraph G L P hL hP).neighborFinset (.arm j v r t) = {a, b} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, adj_arm_iff]
    constructor
    · rintro (rfl | ⟨hlt, _⟩ | ⟨_, u', hu', rfl⟩)
      · have ht0 : t.val ≠ 0 := by omega
        simp [a, ht0]
      · omega
      · rw [huniq u' hu']; simp [b]
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · left
        have ht0 : t.val ≠ 0 := by omega
        simp [a, ht0]
      · exact Or.inr (Or.inr ⟨ht, u, hu, rfl⟩)
  have hab : a ≠ b := by simp [a, b, TransferVertex.port]
  rw [hset, Finset.card_pair hab]

lemma degree_armTip_dead (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))
    (ht : t.val + 1 = L - 1)
    (hdead : ∀ u : Fin (S.bitSize (S.incBits j r)), ¬ G.adj (S.incBits j r) u j v) :
    (transferGraph G L P hL hP).degree (.arm j v r t) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hL2 := L_sub_one_ge_two hL
  let a : TransferVertex S L P := .arm j v r ⟨t.val - 1, by omega⟩
  have hset : (transferGraph G L P hL hP).neighborFinset (.arm j v r t) = {a} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, adj_arm_iff]
    constructor
    · rintro (rfl | ⟨hlt, _⟩ | ⟨_, u', hu', _⟩)
      · have ht0 : t.val ≠ 0 := by omega
        simp [a, ht0]
      · omega
      · exact (hdead u' hu').elim
    · intro hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      left
      have ht0 : t.val ≠ 0 := by omega
      simp [a, ht0]
  rw [hset, Finset.card_singleton]

/-- Every vertex of `transferGraph` has degree at most `3`. -/
theorem transferGraph_degree_le_three :
    ∀ x : TransferVertex S L P, (transferGraph G L P hL hP).degree x ≤ 3 := by
  intro x
  cases x with
  | header => rw [degree_header]
  | headerLeaf => rw [degree_headerLeaf]; omega
  | headerLeafLink t => rw [degree_headerLeafLink]; omega
  | headerMasterLink t => rw [degree_headerMasterLink]; omega
  | heap p => exact degree_heap_le_three G L P hL hP p
  | masterNode u => rw [degree_masterNode]
  | masterEdge u hu t => rw [degree_masterEdge]; omega
  | anchorFiller i h1 => rw [degree_anchorFiller]; omega
  | bitLink i u t => rw [degree_bitLink]; omega
  | portNode i u p => rw [degree_portNode]
  | portEdge i u p hp t => rw [degree_portEdge]; omega
  | bitLeaf i u h0 b => rw [degree_bitLeaf]; omega
  | tripleCenter j v => rw [degree_tripleCenter]
  | arm j v r t =>
      by_cases hlt : t.val + 1 < L - 1
      · rw [degree_armInterior G L P hL hP j v r t hlt]; omega
      · have ht : t.val + 1 = L - 1 := by omega
        by_cases hlive : ∃ u : Fin (S.bitSize (S.incBits j r)), G.adj (S.incBits j r) u j v
        · obtain ⟨u, hu⟩ := hlive
          rw [degree_armTip_live G L P hL hP j v r t ht u hu]; omega
        · push Not at hlive
          rw [degree_armTip_dead G L P hL hP j v r t ht hlive]; omega

/-- No 18-link to a leaf can occur in the heap or on any triple arm:
1. At most one heap vertex has degree 2 (so no two adjacent heap vertices have degree 2).
2. Arm length `L - 1 ≠ 18` and `L ≠ 18` (since `L = 3 ∨ 23 ≤ L`). -/
theorem no_18link_in_heap_or_arms :
    (∀ p₁ p₂ : Fin P,
      (transferGraph G L P hL hP).degree (.heap p₁) = 2 →
      (transferGraph G L P hL hP).degree (.heap p₂) = 2 → p₁ = p₂) ∧
    L - 1 ≠ 18 ∧ L ≠ 18 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ h1 h2
    rw [degree_heap_eq_two_iff] at h1 h2
    exact Fin.ext (by omega)
  · rcases hL.2 with rfl | h <;> omega
  · rcases hL.2 with rfl | h <;> omega

end Degrees

/-! ### Girth Lower Bound (`girth ≥ 2 * L`) -/

section Girth

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)

/-- In a cycle `q`, `q.getVert k ≠ q.getVert (k + 2)` whenever `k + 2 ≤ q.length`. -/
lemma cycle_getVert_ne_add_two {v : TransferVertex S L P}
    (q : (transferGraph G L P hL hP).Walk v v) (hq : q.IsCycle)
    {k : ℕ} (hk : k + 2 ≤ q.length) :
    q.getVert k ≠ q.getVert (k + 2) := by
  intro heq
  have h3 : 3 ≤ q.length := hq.three_le_length
  have hnodup : q.support.tail.Nodup := hq.support_nodup
  have hlen_tail : q.support.tail.length = q.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have htail_get : ∀ i (hi : 0 < i) (hle : i ≤ q.length),
      q.getVert i = q.support.tail[i - 1]'(by omega) := by
    intro i hi hle
    rw [SimpleGraph.Walk.getVert_eq_support_getElem q hle, List.getElem_tail]
    congr 1; omega
  by_cases hk0 : k = 0
  · subst hk0
    have h2 : q.getVert 2 = q.support.tail[1]'(by omega) := htail_get 2 (by omega) (by omega)
    have hlast : q.getVert q.length = q.support.tail[q.length - 1]'(by omega) :=
      htail_get q.length (by omega) le_rfl
    have hEqIdx : q.support.tail[1]'(by omega) = q.support.tail[q.length - 1]'(by omega) := by
      rw [← h2, ← hlast, ← heq, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨1, by omega⟩) (a₂ := ⟨q.length - 1, by omega⟩) hEqIdx
    have : (1 : ℕ) = q.length - 1 := congrArg Fin.val hidx
    omega
  · have h1 : q.getVert k = q.support.tail[k - 1]'(by omega) := htail_get k (by omega) (by omega)
    have h2 : q.getVert (k + 2) = q.support.tail[k + 1]'(by omega) :=
      htail_get (k + 2) (by omega) hk
    have hEqIdx : q.support.tail[k - 1]'(by omega) = q.support.tail[k + 1]'(by omega) := by
      rw [← h1, ← h2, heq]
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k + 1, by omega⟩) hEqIdx
    have : k - 1 = k + 1 := congrArg Fin.val hidx
    omega

/-- In a cycle `q`, `q.getVert 1 ≠ q.reverse.getVert 1`. -/
lemma cycle_first_ne_reverse_first {v : TransferVertex S L P}
    (q : (transferGraph G L P hL hP).Walk v v) (hq : q.IsCycle) :
    q.getVert 1 ≠ q.reverse.getVert 1 := by
  have h3 : 3 ≤ q.length := hq.three_le_length
  have hrev1 : q.reverse.getVert 1 = q.getVert (q.length - 1) :=
    SimpleGraph.Walk.getVert_reverse q 1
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
  have h1 : q.getVert 1 = q.support.tail[0]'(by omega) := htail_get 1 (by omega) (by omega)
  have h2 : q.getVert (q.length - 1) = q.support.tail[q.length - 2]'(by omega) :=
    htail_get (q.length - 1) (by omega) (by omega)
  have hEqIdx : q.support.tail[0]'(by omega) = q.support.tail[q.length - 2]'(by omega) := by
    rw [← h1, ← h2, heq]
  have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨q.length - 2, by omega⟩) hEqIdx
  have : (0 : ℕ) = q.length - 2 := congrArg Fin.val hidx
  omega

/-- Every cycle uses at least one cross-edge (because the skeleton `skelParent` is a forest). -/
lemma cycle_has_crossEdge {v : TransferVertex S L P}
    (p : (transferGraph G L P hL hP).Walk v v) (hp : p.IsCycle) :
    ∃ x y, x ∈ p.support ∧ y ∈ p.support ∧ crossEdge G L P x y := by
  by_contra hno
  push Not at hno
  have hskel : ∀ x y, x ∈ p.support → y ∈ p.support →
      (transferGraph G L P hL hP).Adj x y →
      skelParent x = some y ∨ skelParent y = some x := by
    intro x y hx hy hadj
    rcases hadj with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno x y hx hy h).elim
    · exact (hno y x hy hx h).elim
  have hne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m, hm_fin, hmax⟩ := Finset.exists_max_image p.support.toFinset skelDepth hne
  have hm : m ∈ p.support := List.mem_toFinset.mp hm_fin
  let q := p.rotate m hm
  have hq : q.IsCycle := hp.rotate hm
  have hq_len : 3 ≤ q.length := hq.three_le_length
  have hq_sub : ∀ z, z ∈ q.support → z ∈ p.support := fun z hz =>
    (SimpleGraph.Walk.mem_support_rotate_iff p m hm).mp hz
  let w₁ := q.getVert 1
  let w₂ := q.reverse.getVert 1
  have hmw₁ : (transferGraph G L P hL hP).Adj m w₁ := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (by omega : 0 < q.length)
  have hmw₂ : (transferGraph G L P hL hP).Adj m w₂ := by
    have hqrev_len : 0 < q.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
    have h0 := SimpleGraph.Walk.adj_getVert_succ q.reverse hqrev_len
    rwa [SimpleGraph.Walk.getVert_zero] at h0
  have hw₁_mem : w₁ ∈ p.support := hq_sub w₁ (SimpleGraph.Walk.getVert_mem_support q 1)
  have hw₂_mem : w₂ ∈ p.support := by
    have : w₂ ∈ q.reverse.support := SimpleGraph.Walk.getVert_mem_support q.reverse 1
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    exact hq_sub w₂ this
  have hw₁_ne_w₂ : w₁ ≠ w₂ := cycle_first_ne_reverse_first G L P hL hP q hq
  have hpar₁ : skelParent m = some w₁ := by
    rcases hskel m w₁ hm hw₁_mem hmw₁ with h | h
    · exact h
    · have hlt := skelDepth_parent_lt h
      have hle := hmax w₁ (List.mem_toFinset.mpr hw₁_mem)
      omega
  have hpar₂ : skelParent m = some w₂ := by
    rcases hskel m w₂ hm hw₂_mem hmw₂ with h | h
    · exact h
    · have hlt := skelDepth_parent_lt h
      have hle := hmax w₂ (List.mem_toFinset.mpr hw₂_mem)
      omega
  rw [hpar₁] at hpar₂
  exact hw₁_ne_w₂ (Option.some.inj hpar₂)

/-- If a cycle contains an arm tip `arm j v r ⟨L - 2, _⟩`, it also contains `tripleCenter j v`. -/
lemma cycle_mem_tripleCenter_of_mem_armTip {v₀ : TransferVertex S L P}
    (p : (transferGraph G L P hL hP).Walk v₀ v₀) (hp : p.IsCycle)
    {j : S.TripleClass} {v : Fin 4} {r : Fin 3}
    (htip : TransferVertex.arm j v r ⟨L - 2, by have := L_sub_one_ge_two hL; omega⟩ ∈ p.support) :
    .tripleCenter j v ∈ p.support := by
  have hL2 := L_sub_one_ge_two hL
  let tip : Fin (L - 1) := ⟨L - 2, by omega⟩
  let q := p.rotate (.arm j v r tip) htip
  have hq : q.IsCycle := hp.rotate htip
  have hq_len : 3 ≤ q.length := hq.three_le_length
  have hq_sub : ∀ z, z ∈ q.support → z ∈ p.support := fun z hz =>
    (SimpleGraph.Walk.mem_support_rotate_iff p (.arm j v r tip) htip).mp hz
  -- One of `q` or `q.reverse` steps from `arm j v r tip` to `arm j v r ⟨L - 3, _⟩`.
  have hstep : ∃ q₁ : (transferGraph G L P hL hP).Walk (.arm j v r tip) (.arm j v r tip),
      q₁.IsCycle ∧
      (∀ z, z ∈ q₁.support → z ∈ p.support) ∧
      q₁.getVert 1 = .arm j v r ⟨L - 3, by omega⟩ := by
    have hne := cycle_first_ne_reverse_first G L P hL hP q hq
    have hadj1 : (transferGraph G L P hL hP).Adj (.arm j v r tip) (q.getVert 1) := by
      simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (by omega : 0 < q.length)
    have hadj2 : (transferGraph G L P hL hP).Adj (.arm j v r tip) (q.reverse.getVert 1) := by
      have : 0 < q.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
      simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q.reverse this
    rw [adj_arm_iff] at hadj1 hadj2
    have htip0 : ¬ (tip.val = 0) := by dsimp [tip]; omega
    have htip_lt : ¬ (tip.val + 1 < L - 1) := by dsimp [tip]; omega
    rcases hadj1 with h1 | ⟨hlt, _⟩ | ⟨_, u₁, hu₁, h1⟩
    · simp only [htip0, dite_false] at h1
      refine ⟨q, hq, hq_sub, ?_⟩
      rw [h1]; congr 1
    · exact (htip_lt hlt).elim
    · rcases hadj2 with h2 | ⟨hlt, _⟩ | ⟨_, u₂, hu₂, h2⟩
      · simp only [htip0, dite_false] at h2
        refine ⟨q.reverse, hq.reverse, fun z hz => ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          exact hq_sub z hz
        · rw [h2]; congr 1
      · exact (htip_lt hlt).elim
      · exfalso
        have hu_eq : u₁ = u₂ := by
          have hle := G.triple_deg_le_one j v r
          have hm1 : u₁ ∈ Finset.univ.filter (fun x => G.adj (S.incBits j r) x j v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁⟩
          have hm2 : u₂ ∈ Finset.univ.filter (fun x => G.adj (S.incBits j r) x j v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hu₂⟩
          exact Finset.card_le_one.mp hle u₁ hm1 u₂ hm2
        subst hu_eq
        exact hne (h1.trans h2.symm)
  obtain ⟨q₁, hq₁, hq₁_sub, hfirst⟩ := hstep
  -- Strong induction walking down the arm from `tip = L - 2` to `0`.
  have hwalk : ∀ m (hm : m ≤ L - 2),
      m < q₁.length ∧ q₁.getVert m = .arm j v r ⟨L - 2 - m, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        cases m with
        | zero =>
            exact ⟨by have := hq₁.three_le_length; omega, SimpleGraph.Walk.getVert_zero q₁⟩
        | succ k =>
            cases k with
            | zero =>
                exact ⟨by have := hq₁.three_le_length; omega, hfirst⟩
            | succ k' =>
                obtain ⟨hklt, hkv⟩ := ih (k' + 1) (by omega) (by omega)
                obtain ⟨_, hk'v⟩ := ih k' (by omega) (by omega)
                have hadj : (transferGraph G L P hL hP).Adj
                    (q₁.getVert (k' + 1)) (q₁.getVert (k' + 2)) :=
                  SimpleGraph.Walk.adj_getVert_succ q₁ hklt
                rw [hkv, adj_arm_iff] at hadj
                have hne2 := cycle_getVert_ne_add_two G L P hL hP q₁ hq₁ (k := k') (by omega)
                have hnot0 : ¬ (L - 2 - (k' + 1) = 0) := by omega
                have hnotend : ¬ (L - 2 - (k' + 1) + 1 = L - 1) := by omega
                rcases hadj with h1 | ⟨_, h2⟩ | ⟨hend, _⟩
                · simp only [hnot0, dite_false] at h1
                  have hnext : q₁.getVert (k' + 2) = .arm j v r ⟨L - 2 - (k' + 2), by omega⟩ := by
                    rw [h1]; congr 1
                  have hlt_len : k' + 2 < q₁.length := by
                    by_contra hge
                    have heq_len : k' + 2 = q₁.length := by omega
                    have hend_v : q₁.getVert (k' + 2) = .arm j v r tip := by
                      rw [heq_len, SimpleGraph.Walk.getVert_length]
                    rw [hnext] at hend_v
                    injection hend_v with _ _ _ ht_eq
                    have := congrArg Fin.val ht_eq
                    dsimp [tip] at this; omega
                  exact ⟨hlt_len, hnext⟩
                · exfalso
                  apply hne2
                  rw [hk'v, h2]; congr 1; apply Fin.ext; dsimp; omega
                · exact (hnotend hend).elim
  obtain ⟨hlast_lt, hlast_v⟩ := hwalk (L - 2) le_rfl
  have hidx_L : L - 2 + 1 = L - 1 := by omega
  have hadj_tc : (transferGraph G L P hL hP).Adj (q₁.getVert (L - 2)) (q₁.getVert (L - 1)) := by
    simpa [hidx_L] using SimpleGraph.Walk.adj_getVert_succ q₁ hlast_lt
  rw [hlast_v, adj_arm_iff] at hadj_tc
  have hzero : L - 2 - (L - 2) = 0 := by omega
  have hnotend : ¬ (L - 2 - (L - 2) + 1 = L - 1) := by omega
  have htc_eq : q₁.getVert (L - 1) = .tripleCenter j v := by
    rcases hadj_tc with h1 | ⟨_, h2⟩ | ⟨hend, _⟩
    · simp only [hzero, dite_true] at h1; exact h1
    · exfalso
      obtain ⟨_, hprev_v⟩ := hwalk (L - 3) (by omega)
      have hne2 := cycle_getVert_ne_add_two G L P hL hP q₁ hq₁ (k := L - 3) (by omega)
      apply hne2
      have hidx : L - 3 + 2 = L - 1 := by omega
      rw [hidx, hprev_v, h2]; congr 1; apply Fin.ext; dsimp; omega
    · exact (hnotend hend).elim
  exact hq₁_sub _ (htc_eq ▸ SimpleGraph.Walk.getVert_mem_support q₁ (L - 1))

/-- A cycle starting at `tripleCenter j v` with first step `arm j v r 0` must traverse
the entire arm `r` and then step to a `portNode`. -/
lemma cycle_from_tripleCenter_arm_prefix
    {j : S.TripleClass} {v : Fin 4} {r : Fin 3}
    (q : (transferGraph G L P hL hP).Walk (.tripleCenter j v) (.tripleCenter j v))
    (hq : q.IsCycle)
    (hfirst : q.getVert 1 = .arm j v r ⟨0, by have := L_sub_one_ge_two hL; omega⟩) :
    (∀ t : Fin (L - 1), q.getVert (t.val + 1) = .arm j v r t) ∧
    (∃ i u p, q.getVert L = .portNode i u p) := by
  have hL2 := L_sub_one_ge_two hL
  have harm : ∀ k (hk : k < L - 1),
      k + 1 < q.length ∧ q.getVert (k + 1) = .arm j v r ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        cases k with
        | zero =>
            exact ⟨by have := hq.three_le_length; omega, hfirst⟩
        | succ k' =>
            obtain ⟨hklt, hkv⟩ := ih k' (by omega) (by omega)
            have hadj : (transferGraph G L P hL hP).Adj (q.getVert (k' + 1)) (q.getVert (k' + 2)) :=
              SimpleGraph.Walk.adj_getVert_succ q hklt
            rw [hkv, adj_arm_iff] at hadj
            have hprev : q.getVert k' =
                (if _h : k' = 0 then .tripleCenter j v else .arm j v r ⟨k' - 1, by omega⟩) := by
              split_ifs with hk0
              · subst hk0; exact SimpleGraph.Walk.getVert_zero q
              · obtain ⟨_, hpv⟩ := ih (k' - 1) (by omega) (by omega)
                have : (k' - 1) + 1 = k' := by omega
                rwa [this] at hpv
            have hne2 := cycle_getVert_ne_add_two G L P hL hP q hq (k := k') (by omega)
            have hnotend : ¬ (k' + 1 = L - 1) := by omega
            rcases hadj with h1 | ⟨_, h2⟩ | ⟨hend, _⟩
            · exact (hne2 (hprev.trans h1.symm)).elim
            · have hlt_len : k' + 2 < q.length := by
                by_contra hge
                have heq_len : k' + 2 = q.length := by omega
                have hend_v : q.getVert (k' + 2) = .tripleCenter j v := by
                  rw [heq_len, SimpleGraph.Walk.getVert_length]
                rw [h2] at hend_v
                cases hend_v
              exact ⟨hlt_len, h2⟩
            · exact (hnotend hend).elim
  refine ⟨fun t => (harm t.val t.isLt).2, ?_⟩
  obtain ⟨hlast_lt, hlast_v⟩ := harm (L - 2) (by omega)
  have hidx1 : (L - 2) + 1 = L - 1 := by omega
  have hidx2 : (L - 1) + 1 = L := by omega
  rw [hidx1] at hlast_lt hlast_v
  have hadj_port : (transferGraph G L P hL hP).Adj (q.getVert (L - 1)) (q.getVert L) := by
    simpa [hidx2] using SimpleGraph.Walk.adj_getVert_succ q hlast_lt
  rw [hlast_v, adj_arm_iff] at hadj_port
  have hnot0 : ¬ (L - 2 = 0) := by omega
  have hnotlt : ¬ (L - 2 + 1 < L - 1) := by omega
  rcases hadj_port with h1 | ⟨hlt, _⟩ | ⟨_, u, _, hport⟩
  · exfalso
    simp only [hnot0, dite_false] at h1
    obtain ⟨_, hprev_v⟩ := harm (L - 3) (by omega)
    have hidx3 : (L - 3) + 1 = L - 2 := by omega
    rw [hidx3] at hprev_v
    have hne2 := cycle_getVert_ne_add_two G L P hL hP q hq (k := L - 2) (by omega)
    have hidx4 : L - 2 + 2 = L := by omega
    rw [hidx4] at hne2
    apply hne2
    rw [hprev_v, h1]
    congr 1
  · exact (hnotlt hlt).elim
  · exact ⟨S.incBits j r, u, portLeafNode S (S.incBits j r) j (S.incTriples_mem_of_incBits j r), hport⟩

/-- Every cycle in `transferGraph` has length at least `2 * L`. -/
theorem transferGraph_girth_ge {v₀ : TransferVertex S L P}
    (p : (transferGraph G L P hL hP).Walk v₀ v₀) (hp : p.IsCycle) :
    2 * L ≤ p.length := by
  have hL2 := L_sub_one_ge_two hL
  obtain ⟨x, y, _, hy, hcross⟩ := cycle_has_crossEdge G L P hL hP p hp
  cases x <;> cases y <;> simp only [crossEdge] at hcross
  rename_i j v r₀ t₀
  rcases hcross with ⟨ht₀, _, _, _⟩
  rw [show t₀ = ⟨L - 2, by omega⟩ from by apply Fin.ext; dsimp; omega] at hy
  have htc_mem : .tripleCenter j v ∈ p.support :=
    cycle_mem_tripleCenter_of_mem_armTip G L P hL hP p hp hy
  let q := p.rotate (.tripleCenter j v) htc_mem
  have hq : q.IsCycle := hp.rotate htc_mem
  have hq_len_eq : q.length = p.length := SimpleGraph.Walk.length_rotate p (.tripleCenter j v) htc_mem
  have hq_len : 3 ≤ q.length := hq.three_le_length
  -- Identify the two distinct arms `r₁ ≠ r₂` leaving `tripleCenter j v`.
  have hadj1 : (transferGraph G L P hL hP).Adj (.tripleCenter j v) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (by omega : 0 < q.length)
  have hadj2 : (transferGraph G L P hL hP).Adj (.tripleCenter j v) (q.reverse.getVert 1) := by
    have : 0 < q.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q.reverse this
  rw [adj_tripleCenter_iff] at hadj1 hadj2
  obtain ⟨r₁, hr₁⟩ := hadj1
  obtain ⟨r₂, hr₂⟩ := hadj2
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    subst heq
    exact cycle_first_ne_reverse_first G L P hL hP q hq (hr₁.trans hr₂.symm)
  obtain ⟨harm₁, i₁, u₁, p₁, hport₁⟩ :=
    cycle_from_tripleCenter_arm_prefix G L P hL hP q hq hr₁
  obtain ⟨harm₂, _⟩ :=
    cycle_from_tripleCenter_arm_prefix G L P hL hP q.reverse hq.reverse hr₂
  -- Every vertex in `q.support` lies in `q.support.tail` (since `q` is a closed walk of length ≥ 3).
  have hmem_tail : ∀ z, z ∈ q.support → z ∈ q.support.tail := by
    intro z hz
    cases hsup : q.support with
    | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil q)
    | cons hd tl =>
        rw [hsup] at hz
        rcases List.mem_cons.mp hz with rfl | htl
        · have hz_eq : z = .tripleCenter j v := by
            have h0 := SimpleGraph.Walk.getVert_zero q
            rw [SimpleGraph.Walk.getVert_eq_support_getElem q (Nat.zero_le _)] at h0
            simpa [hsup] using h0
          have hlast_mem : q.getVert q.length ∈ q.support.tail := by
            rw [SimpleGraph.Walk.getVert_eq_support_getElem q le_rfl]
            have hlen_tail : q.support.tail.length = q.length := by
              rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
            have hget : q.support[q.length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
                q.support.tail[q.length - 1]'(by omega) := by
              rw [List.getElem_tail]; congr 1; omega
            rw [hget]
            exact List.getElem_mem (by omega)
          rw [hz_eq, ← SimpleGraph.Walk.getVert_length q]
          simpa [hsup] using hlast_mem
        · exact htl
  -- Count `2 * L` pairwise distinct vertices in `q.support.tail.toFinset`.
  let S₀ : Finset (TransferVertex S L P) := {.tripleCenter j v}
  let S₁ : Finset (TransferVertex S L P) :=
    Finset.univ.image (fun t : Fin (L - 1) => TransferVertex.arm j v r₁ t)
  let S₂ : Finset (TransferVertex S L P) :=
    Finset.univ.image (fun t : Fin (L - 1) => TransferVertex.arm j v r₂ t)
  let S₃ : Finset (TransferVertex S L P) := {.portNode i₁ u₁ p₁}
  have hsub₀ : S₀ ⊆ q.support.tail.toFinset := by
    intro z hz; simp only [S₀, Finset.mem_singleton] at hz; subst hz
    exact List.mem_toFinset.mpr (hmem_tail _ q.start_mem_support)
  have hsub₁ : S₁ ⊆ q.support.tail.toFinset := by
    intro z hz; simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨t, rfl⟩ := hz
    exact List.mem_toFinset.mpr (hmem_tail _ (harm₁ t ▸ SimpleGraph.Walk.getVert_mem_support q (t.val + 1)))
  have hsub₂ : S₂ ⊆ q.support.tail.toFinset := by
    intro z hz; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨t, rfl⟩ := hz
    have hmem_rev : TransferVertex.arm j v r₂ t ∈ q.reverse.support :=
      harm₂ t ▸ SimpleGraph.Walk.getVert_mem_support q.reverse (t.val + 1)
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem_rev
    exact List.mem_toFinset.mpr (hmem_tail _ hmem_rev)
  have hsub₃ : S₃ ⊆ q.support.tail.toFinset := by
    intro z hz; simp only [S₃, Finset.mem_singleton] at hz; subst hz
    exact List.mem_toFinset.mpr (hmem_tail _ (hport₁ ▸ SimpleGraph.Walk.getVert_mem_support q L))
  have hsub_all : ((S₀ ∪ S₁) ∪ S₂) ∪ S₃ ⊆ q.support.tail.toFinset :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset hsub₀ hsub₁) hsub₂) hsub₃
  have hcard₁ : S₁.card = L - 1 := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
  have hcard₂ : S₂.card = L - 1 := by
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    simp only [S₀, Finset.mem_singleton] at hz0
    simp only [S₁, Finset.mem_image] at hz1
    rcases hz1 with ⟨_, _, h⟩; rw [hz0] at h; cases h
  have hdisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := by
    rw [Finset.disjoint_left]; intro z hz01 hz2
    simp only [S₂, Finset.mem_image] at hz2
    rcases hz2 with ⟨t, _, rfl⟩
    simp only [Finset.mem_union, S₀, S₁, Finset.mem_singleton, Finset.mem_image] at hz01
    rcases hz01 with h | ⟨_, _, h⟩
    · cases h
    · injection h with _ _ hr_eq; exact hr_ne hr_eq
  have hdisj012_3 : Disjoint ((S₀ ∪ S₁) ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]; intro z hz012 hz3
    simp only [S₃, Finset.mem_singleton] at hz3; subst hz3
    simp only [Finset.mem_union, S₀, S₁, S₂, Finset.mem_singleton, Finset.mem_image] at hz012
    rcases hz012 with (h | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h
  have hcard_all : (((S₀ ∪ S₁) ∪ S₂) ∪ S₃).card = 2 * L := by
    rw [Finset.card_union_of_disjoint hdisj012_3,
        Finset.card_union_of_disjoint hdisj01_2,
        Finset.card_union_of_disjoint hdisj01,
        hcard₁, hcard₂]
    simp only [S₀, S₃, Finset.card_singleton]
    omega
  have hle_tail : 2 * L ≤ q.support.tail.length := by
    calc
      2 * L = (((S₀ ∪ S₁) ∪ S₂) ∪ S₃).card := hcard_all.symm
      _ ≤ q.support.tail.toFinset.card := Finset.card_le_card hsub_all
      _ ≤ q.support.tail.length := List.toFinset_card_le q.support.tail
  have htail_len : q.support.tail.length = q.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  omega

end Girth

/-! ### Owner/Role Adjacency Characterization and `liftPerm` Invariance -/

section RoleInvariance

variable {S : ColoredMatrixSchema} {L P : ℕ}

lemma owner_none_of_role_eq {a a' : TransferVertex S L P}
    (hr : role a = role a') (ho : owner a = none) : owner a' = none := by
  cases a <;> cases a' <;> simp only [role, owner] at hr ho ⊢
  all_goals try exact (by simp only [reduceCtorEq] at hr)
  all_goals exact (by simp only [reduceCtorEq] at ho)

lemma skelParent_role_and_owner {a a' b : TransferVertex S L P}
    (hra : role a = role a') (hpar : skelParent a = some b) :
    (owner b = none ∨ owner b = owner a) ∧
    ∃ b', skelParent a' = some b' ∧ role b' = role b ∧
      (owner b = none → owner b' = none) ∧
      (owner b = owner a → owner b' = owner a') := by
  cases a with
  | header => simp [skelParent] at hpar
  | headerLeaf =>
      have ha' : a' = .headerLeaf := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'; simp [skelParent] at hpar; subst hpar
      exact ⟨Or.inl rfl, _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | headerLeafLink t =>
      have ha' : a' = .headerLeafLink t := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'
      have hbo : owner b = none := by
        simp only [skelParent] at hpar; split_ifs at hpar <;> (injection hpar with h; subst h; rfl)
      exact ⟨Or.inl hbo, b, hpar, rfl, fun _ => hbo, fun _ => hbo⟩
  | headerMasterLink t =>
      have ha' : a' = .headerMasterLink t := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'
      have hbo : owner b = none := by
        simp only [skelParent] at hpar; split_ifs at hpar <;> (injection hpar with h; subst h; rfl)
      exact ⟨Or.inl hbo, b, hpar, rfl, fun _ => hbo, fun _ => hbo⟩
  | heap p =>
      have ha' : a' = .heap p := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'
      have hbo : owner b = none := by
        simp only [skelParent] at hpar; split_ifs at hpar <;> (injection hpar with h; subst h; rfl)
      exact ⟨Or.inl hbo, b, hpar, rfl, fun _ => hbo, fun _ => hbo⟩
  | masterNode u =>
      have ha' : a' = .masterNode u := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'
      have hbo : owner b = none := by
        simp only [skelParent] at hpar; split_ifs at hpar <;> (injection hpar with h; subst h; rfl)
      exact ⟨Or.inl hbo, b, hpar, rfl, fun _ => hbo, fun _ => hbo⟩
  | masterEdge u hu t =>
      have ha' : a' = .masterEdge u hu t := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'
      have hbo : owner b = none := by
        simp only [skelParent] at hpar; split_ifs at hpar <;> (injection hpar with h; subst h; rfl)
      exact ⟨Or.inl hbo, b, hpar, rfl, fun _ => hbo, fun _ => hbo⟩
  | anchorFiller i h1 =>
      have ha' : a' = .anchorFiller i h1 := eq_of_role_eq_of_owner_eq hra.symm (owner_none_of_role_eq hra rfl)
      subst ha'; simp [skelParent] at hpar; subst hpar
      exact ⟨Or.inl rfl, _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | bitLink i u t =>
      cases a' with
      | bitLink i' u' t' =>
          simp only [role] at hra; cases hra
          simp only [skelParent] at hpar
          split_ifs at hpar with ht
          · injection hpar with hb; subst hb
            exact ⟨Or.inl rfl, .masterNode (anchorNode S i), by simp [skelParent, ht], rfl,
              fun _ => rfl, fun h => by simp [owner] at h⟩
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .bitLink i u' ⟨t.val - 1, by omega⟩, by simp [skelParent, ht], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
      | _ => simp [role] at hra
  | portNode i u p =>
      cases a' with
      | portNode i' u' p' =>
          simp only [role] at hra; cases hra
          simp only [skelParent] at hpar
          split_ifs at hpar with hp
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .bitLink i u' ⟨10, by omega⟩, by simp [skelParent, hp], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl,
              .portEdge i u' p hp ⟨parentLinkLen p - 2, by have := parentLinkLen_ge_four p; omega⟩,
              by simp [skelParent, hp], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
      | _ => simp [role] at hra
  | portEdge i u p hp t =>
      cases a' with
      | portEdge i' u' p' hp' t' =>
          simp only [role] at hra; cases hra
          simp only [skelParent] at hpar
          split_ifs at hpar with ht
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .portNode i u' (p.parent hp), by simp [skelParent, ht], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .portEdge i u' p hp ⟨t.val - 1, by omega⟩, by simp [skelParent, ht], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
      | _ => simp [role] at hra
  | bitLeaf i u h0 k =>
      cases a' with
      | bitLeaf i' u' h0' k' =>
          simp only [role] at hra; cases hra
          simp [skelParent] at hpar; subst hpar
          exact ⟨Or.inr rfl, .portNode i u' .root, rfl, rfl,
            fun h => by simp [owner] at h, fun _ => rfl⟩
      | _ => simp [role] at hra
  | tripleCenter j v => simp [skelParent] at hpar
  | arm j v r t =>
      cases a' with
      | arm j' v' r' t' =>
          simp only [role] at hra; cases hra
          simp only [skelParent] at hpar
          split_ifs at hpar with ht
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .tripleCenter j v', by simp [skelParent, ht], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
          · injection hpar with hb; subst hb
            exact ⟨Or.inr rfl, .arm j v' r ⟨t.val - 1, by omega⟩, by simp [skelParent, ht], rfl,
              fun h => by simp [owner] at h, fun _ => rfl⟩
      | _ => simp [role] at hra

lemma skelParent_iff_of_role_eq
    {x x' y y' : TransferVertex S L P}
    (hrx : role x = role x') (hry : role y = role y')
    (ho : owner x = owner y ↔ owner x' = owner y') :
    skelParent x = some y ↔ skelParent x' = some y' := by
  have aux : ∀ {a a' b b' : TransferVertex S L P},
      role a = role a' → role b = role b' →
      (owner a = owner b → owner a' = owner b') →
      skelParent a = some b → skelParent a' = some b' := by
    intro a a' b b' hra hrb hab hpar
    obtain ⟨hcase, b'', hb''_par, hb''_role, hb''_none, hb''_same⟩ :=
      skelParent_role_and_owner hra hpar
    have hbeq : b'' = b' := by
      apply eq_of_role_eq_of_owner_eq (hb''_role.trans hrb)
      rcases hcase with hnone | hsame
      · rw [hb''_none hnone, owner_none_of_role_eq hrb hnone]
      · rw [hb''_same hsame, hab hsame.symm]
    rwa [← hbeq]
  exact ⟨aux hrx hry ho.mp, aux hrx.symm hry.symm ho.mpr⟩

lemma crossEdge_iff_of_role_eq
    (G₀ G₁ : ColoredMatrixGraph S)
    {x x' y y' : TransferVertex S L P}
    (hrx : role x = role x') (hry : role y = role y')
    (hadj : ∀ vx vy vx' vy',
      owner x = some vx → owner y = some vy →
      owner x' = some vx' → owner y' = some vy' →
      (G₀.toSimpleGraph.Adj vx vy ↔ G₁.toSimpleGraph.Adj vx' vy')) :
    crossEdge G₀ L P x y ↔ crossEdge G₁ L P x' y' := by
  have aux : ∀ (H₀ H₁ : ColoredMatrixGraph S) {a a' b b' : TransferVertex S L P},
      role a = role a' → role b = role b' →
      (∀ vx vy vx' vy',
        owner a = some vx → owner b = some vy →
        owner a' = some vx' → owner b' = some vy' →
        (H₀.toSimpleGraph.Adj vx vy → H₁.toSimpleGraph.Adj vx' vy')) →
      crossEdge H₀ L P a b → crossEdge H₁ L P a' b' := by
    intro H₀ H₁ a a' b b' hra hrb hmap hcross
    cases a with
    | portNode i u p =>
        cases b with
        | arm j v r t =>
            cases a' with
            | portNode i' u' p' =>
                cases b' with
                | arm j' v' r' t' =>
                    simp only [role] at hra hrb
                    cases hra; cases hrb
                    rcases hcross with ⟨ht, hi, hp, h⟩
                    have h' := hmap (.bit i u) (.triple j v) (.bit i u') (.triple j v')
                      rfl rfl rfl rfl h
                    exact ⟨ht, hi, hp, h'⟩
                | _ => simp [role] at hrb
            | _ => simp [role] at hra
        | _ => simp [crossEdge] at hcross
    | _ => simp [crossEdge] at hcross
  exact ⟨aux G₀ G₁ hrx hry (fun vx vy vx' vy' h1 h2 h3 h4 => (hadj vx vy vx' vy' h1 h2 h3 h4).mp),
    aux G₁ G₀ hrx.symm hry.symm (fun vx vy vx' vy' h1 h2 h3 h4 => (hadj vx' vy' vx vy h3 h4 h1 h2).mpr)⟩

/-- Adjacency in `transferGraph` is completely determined by vertex roles, owner equality,
and original adjacency between owners. -/
theorem adj_iff_of_role_eq
    (G₀ G₁ : ColoredMatrixGraph S) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {x x' y y' : TransferVertex S L P}
    (hrx : role x = role x') (hry : role y = role y')
    (ho : owner x = owner y ↔ owner x' = owner y')
    (hadj : ∀ vx vy vx' vy',
      owner x = some vx → owner y = some vy →
      owner x' = some vx' → owner y' = some vy' →
      (G₀.toSimpleGraph.Adj vx vy ↔ G₁.toSimpleGraph.Adj vx' vy')) :
    (transferGraph G₀ L P hL hP).Adj x y ↔ (transferGraph G₁ L P hL hP).Adj x' y' := by
  have h1 := skelParent_iff_of_role_eq hrx hry ho
  have h2 := skelParent_iff_of_role_eq hry hrx (by rw [eq_comm, ho, eq_comm])
  have h3 := crossEdge_iff_of_role_eq G₀ G₁ hrx hry hadj
  have h4 := crossEdge_iff_of_role_eq G₀ G₁ hry hrx (fun vy vx vy' vx' hy hx hy' hx' => by
    have := hadj vx vy vx' vy' hx hy hx' hy'
    rwa [G₀.toSimpleGraph.adj_comm, G₁.toSimpleGraph.adj_comm])
  exact or_congr h1 (or_congr h2 (or_congr h3 h4))

/-- Characterization of adjacency under `liftPerm f hf`: it is preserved whenever `f`
preserves original adjacency on the owners of `x` and `y`. -/
theorem liftPerm_adj_iff
    (G₀ G₁ : ColoredMatrixGraph S) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    (f : OrigVertex S ≃ OrigVertex S) (hf : ∀ v, (f v).color = v.color)
    {x y : TransferVertex S L P}
    (hadj : ∀ vx vy, owner x = some vx → owner y = some vy →
      (G₀.toSimpleGraph.Adj vx vy ↔ G₁.toSimpleGraph.Adj (f vx) (f vy))) :
    (transferGraph G₀ L P hL hP).Adj x y ↔
      (transferGraph G₁ L P hL hP).Adj (liftPerm f hf x) (liftPerm f hf y) := by
  apply adj_iff_of_role_eq G₀ G₁ hL hP
    (role_liftPerm f hf x).symm (role_liftPerm f hf y).symm
  · rw [owner_liftPerm, owner_liftPerm]
    constructor
    · intro h; rw [h]
    · intro h
      cases hx : owner x <;> cases hy : owner y <;> simp [hx, hy] at h
      · rfl
      · exact congrArg some h
  · intro vx vy vx' vy' hx hy hx' hy'
    rw [owner_liftPerm, hx] at hx'
    rw [owner_liftPerm, hy] at hy'
    injection hx' with hx'
    injection hy' with hy'
    subst hx'; subst hy'
    exact hadj vx vy hx hy

end RoleInvariance

end WlTransfer

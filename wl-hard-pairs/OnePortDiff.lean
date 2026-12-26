module
public import Defs
public import TransferGraph

/-!
# One-Port Difference (4-Edge Symmetric Difference)

This file formalizes the **one-vertex / one-port difference** promise from the
WL bounded-degree transfer construction:

When two `ColoredMatrixGraph S` instances `G₀` and `G₁` agree everywhere except
at a single singleton bit class `i₀` (`S.bitSize i₀ = 1`) and a single incident
triple class `j₀ ∈ S.incTriples i₀`, where `G₁` complements `G₀`'s two edges out
of `Fin 4`:
1. Deleting the single designated port vertex `p₀ = TransferVertex.port S L P i₀ u₀ j₀ hinc`
   yields identical induced subgraphs of `transferGraph G₀ L P hL hP` and
   `transferGraph G₁ L P hL hP` (`onePort_adj_eq_off_port`, `onePort_induce_eq_off_port`).
2. The symmetric difference of their `edgeFinset`s consists of exactly the 4 edges
   `s(p₀, .arm j₀ v r₀ ⟨L - 2, _⟩)` for `v : Fin 4` (`onePort_symmDiff_edgeFinset_eq`,
   `onePort_symmDiff_edgeFinset_card`), split into exactly 2 deleted edges and
   2 inserted edges (`onePort_sdiff_left_edgeFinset_card`,
   `onePort_sdiff_right_edgeFinset_card`).
-/

@[expose] public section

namespace WlTransfer

/-- Witness that two colored matrix graphs `G₀` and `G₁` over the same schema `S`
agree on every incidence except a single singleton bit class `i₀` and a single
incident triple class `j₀`, where their adjacencies are complementary. -/
structure DiffersAtOneSingletonIncidence {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S) where
  i₀ : S.BitClass
  hsize : S.bitSize i₀ = 1
  j₀ : S.TripleClass
  hinc : j₀ ∈ S.incTriples i₀
  agree_other : ∀ i (u : Fin (S.bitSize i)) j v,
    (i ≠ i₀ ∨ j ≠ j₀) → (G₀.adj i u j v ↔ G₁.adj i u j v)
  complement_at : ∀ (u : Fin (S.bitSize i₀)) (v : Fin 4),
    G₁.adj i₀ u j₀ v ↔ ¬ G₀.adj i₀ u j₀ v

namespace DiffersAtOneSingletonIncidence

variable {S : ColoredMatrixSchema} {G₀ G₁ : ColoredMatrixGraph S}

/-- The unique bit vertex index in the singleton bit class `h.i₀`. -/
def u₀ (h : DiffersAtOneSingletonIncidence G₀ G₁) : Fin (S.bitSize h.i₀) :=
  ⟨0, by have := h.hsize; omega⟩

lemma eq_u₀ (h : DiffersAtOneSingletonIncidence G₀ G₁) (u : Fin (S.bitSize h.i₀)) :
    u = h.u₀ := by
  apply Fin.ext
  have := h.hsize
  have := u.isLt
  dsimp [u₀]
  omega

/-- The single designated port vertex where `transferGraph G₀` and `transferGraph G₁` differ. -/
def portVertex (h : DiffersAtOneSingletonIncidence G₀ G₁) (L P : ℕ) :
    TransferVertex S L P :=
  TransferVertex.port S L P h.i₀ h.u₀ h.j₀ h.hinc

/-- The unique arm slot `r₀ : Fin 3` of triple class `h.j₀` pointing to `h.i₀`. -/
noncomputable def r₀ (h : DiffersAtOneSingletonIncidence G₀ G₁) : Fin 3 :=
  ((S.hIncConsistent h.i₀ h.j₀).mp h.hinc).choose

lemma incBits_r₀ (h : DiffersAtOneSingletonIncidence G₀ G₁) :
    S.incBits h.j₀ h.r₀ = h.i₀ :=
  ((S.hIncConsistent h.i₀ h.j₀).mp h.hinc).choose_spec

lemma eq_r₀_of_incBits (h : DiffersAtOneSingletonIncidence G₀ G₁) {r : Fin 3}
    (hr : S.incBits h.j₀ r = h.i₀) : r = h.r₀ :=
  S.hIncBitsInj h.j₀ (hr.trans h.incBits_r₀.symm)

/-- The arm tip of triple vertex `(h.j₀, v)` facing the designated port `h.portVertex L P`. -/
noncomputable def armTip (h : DiffersAtOneSingletonIncidence G₀ G₁)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (v : Fin 4) : TransferVertex S L P :=
  .arm h.j₀ v h.r₀ ⟨L - 2, by have := L_sub_one_ge_two hL; omega⟩

lemma portVertex_ne_armTip (h : DiffersAtOneSingletonIncidence G₀ G₁)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (v : Fin 4) :
    h.portVertex L P ≠ h.armTip L P hL v := by
  simp [portVertex, TransferVertex.port, armTip]

lemma armTip_injective (h : DiffersAtOneSingletonIncidence G₀ G₁)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) :
    Function.Injective (h.armTip L P hL) := by
  intro v₁ v₂ heq
  simp only [armTip, TransferVertex.arm.injEq] at heq
  exact heq.2.1

/-- The candidate changed edge `s(h.portVertex L P, h.armTip L P hL v)` for `v : Fin 4`. -/
noncomputable def diffEdge (h : DiffersAtOneSingletonIncidence G₀ G₁)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (v : Fin 4) :
    Sym2 (TransferVertex S L P) :=
  s(h.portVertex L P, h.armTip L P hL v)

lemma diffEdge_injective (h : DiffersAtOneSingletonIncidence G₀ G₁)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) :
    Function.Injective (h.diffEdge L P hL) := by
  intro v₁ v₂ heq
  simp only [diffEdge, Sym2.eq_iff] at heq
  rcases heq with ⟨_, hv⟩ | ⟨hcontra, _⟩
  · exact h.armTip_injective L P hL hv
  · exact (h.portVertex_ne_armTip L P hL v₂ hcontra).elim

end DiffersAtOneSingletonIncidence

section OnePortDiffTheorems

variable {S : ColoredMatrixSchema} {G₀ G₁ : ColoredMatrixGraph S}
  (h : DiffersAtOneSingletonIncidence G₀ G₁)
  (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)

private lemma skelParent_portNode_ne_arm
    (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i))
    (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1)) :
    skelParent (S := S) (L := L) (P := P) (.portNode i u p) ≠ some (.arm j v r t) := by
  simp only [skelParent]
  split_ifs <;> simp

private lemma skelParent_arm_ne_portNode
    (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (t : Fin (L - 1))
    (i : S.BitClass) (u : Fin (S.bitSize i)) (p : BinNode (portTree S i)) :
    skelParent (S := S) (L := L) (P := P) (.arm j v r t) ≠ some (.portNode i u p) := by
  simp only [skelParent]
  split_ifs <;> simp

private lemma crossEdge_iff_off_port {x y : TransferVertex S L P}
    (hx : x ≠ h.portVertex L P) :
    crossEdge G₀ L P x y ↔ crossEdge G₁ L P x y := by
  cases x with
  | portNode i u p =>
      cases y with
      | arm j v r t =>
          simp only [crossEdge]
          constructor
          · rintro ⟨ht, hi, hp, hadj⟩
            refine ⟨ht, hi, hp, ?_⟩
            by_cases hij : i = h.i₀ ∧ j = h.j₀
            · exfalso
              rcases hij with ⟨rfl, rfl⟩
              have hu : u = h.u₀ := h.eq_u₀ u
              subst hu
              exact hx (by simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, hp])
            · have hor : i ≠ h.i₀ ∨ j ≠ h.j₀ := by tauto
              exact (h.agree_other i u j v hor).mp hadj
          · rintro ⟨ht, hi, hp, hadj⟩
            refine ⟨ht, hi, hp, ?_⟩
            by_cases hij : i = h.i₀ ∧ j = h.j₀
            · exfalso
              rcases hij with ⟨rfl, rfl⟩
              have hu : u = h.u₀ := h.eq_u₀ u
              subst hu
              exact hx (by simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, hp])
            · have hor : i ≠ h.i₀ ∨ j ≠ h.j₀ := by tauto
              exact (h.agree_other i u j v hor).mpr hadj
      | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
      | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
      | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ =>
          simp [crossEdge]
  | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
  | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
  | portEdge _ _ _ _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ | arm _ _ _ _ =>
      simp [crossEdge]

/-- Deleting the single designated port vertex `h.portVertex L P` leaves all remaining
adjacencies identical between `transferGraph G₀ L P hL hP` and `transferGraph G₁ L P hL hP`. -/
theorem onePort_adj_eq_off_port {x y : TransferVertex S L P}
    (hx : x ≠ h.portVertex L P) (hy : y ≠ h.portVertex L P) :
    (transferGraph G₀ L P hL hP).Adj x y ↔ (transferGraph G₁ L P hL hP).Adj x y := by
  simp only [transferGraph, crossEdge_iff_off_port h L P hx, crossEdge_iff_off_port h L P hy]

/-- Induced-subgraph formulation of one-vertex deletion equality:
deleting `h.portVertex L P` yields identical labelled graphs. -/
theorem onePort_induce_eq_off_port :
    (transferGraph G₀ L P hL hP).induce {v : TransferVertex S L P | v ≠ h.portVertex L P} =
    (transferGraph G₁ L P hL hP).induce {v : TransferVertex S L P | v ≠ h.portVertex L P} := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  exact onePort_adj_eq_off_port h L P hL hP hx hy

private lemma crossEdge_at_port_iff (G : ColoredMatrixGraph S) (y : TransferVertex S L P) :
    crossEdge G L P (h.portVertex L P) y ↔
      ∃ v : Fin 4, y = h.armTip L P hL v ∧ G.adj h.i₀ h.u₀ h.j₀ v := by
  cases y with
  | arm j v r t =>
      simp only [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, crossEdge]
      constructor
      · rintro ⟨ht, hi, hp, hadj⟩
        have hj : j = h.j₀ := (portLeafNode_injective S h.i₀ h.hinc _ hp).symm
        subst hj
        have hr : r = h.r₀ := h.eq_r₀_of_incBits hi
        subst hr
        have ht_eq : t = ⟨L - 2, by have := L_sub_one_ge_two hL; omega⟩ := by
          apply Fin.ext; dsimp; have := L_sub_one_ge_two hL; omega
        exact ⟨v, by simp [DiffersAtOneSingletonIncidence.armTip, ht_eq], hadj⟩
      · rintro ⟨v', hv', hadj⟩
        simp only [DiffersAtOneSingletonIncidence.armTip, TransferVertex.arm.injEq] at hv'
        rcases hv' with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨by dsimp; have := L_sub_one_ge_two hL; omega, h.incBits_r₀, rfl, hadj⟩
  | header | headerLeaf | headerLeafLink _ | headerMasterLink _ | heap _
  | masterNode _ | masterEdge _ _ _ | anchorFiller _ _ | bitLink _ _ _
  | portNode _ _ _ | portEdge _ _ _ _ _ | bitLeaf _ _ _ _ | tripleCenter _ _ =>
      constructor
      · intro hce; simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, crossEdge] at hce
      · rintro ⟨v, hv, _⟩; simp [DiffersAtOneSingletonIncidence.armTip] at hv

private lemma adj_at_port_armTip_iff (G : ColoredMatrixGraph S) (v : Fin 4) :
    (transferGraph G L P hL hP).Adj (h.portVertex L P) (h.armTip L P hL v) ↔
      G.adj h.i₀ h.u₀ h.j₀ v := by
  constructor
  · rintro (hs1 | hs2 | hc1 | hc2)
    · exact (skelParent_portNode_ne_arm L P _ _ _ _ _ _ _ hs1).elim
    · exact (skelParent_arm_ne_portNode L P _ _ _ _ _ _ _ hs2).elim
    · obtain ⟨v', hv', hadj⟩ := (crossEdge_at_port_iff h L P hL G _).mp hc1
      have := h.armTip_injective L P hL hv'
      subst this
      exact hadj
    · simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port,
        DiffersAtOneSingletonIncidence.armTip, crossEdge] at hc2
  · intro hadj
    exact Or.inr (Or.inr (Or.inl ((crossEdge_at_port_iff h L P hL G _).mpr ⟨v, rfl, hadj⟩)))

private lemma adj_sdiff_iff {x y : TransferVertex S L P} :
    ((transferGraph G₀ L P hL hP).Adj x y ∧ ¬ (transferGraph G₁ L P hL hP).Adj x y) ↔
      ∃ v : Fin 4, G₀.adj h.i₀ h.u₀ h.j₀ v ∧
        ((x = h.portVertex L P ∧ y = h.armTip L P hL v) ∨
         (x = h.armTip L P hL v ∧ y = h.portVertex L P)) := by
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hx : x = h.portVertex L P
    · subst hx
      rcases h0 with hs1 | hs2 | hc1 | hc2
      · exact (h1 (Or.inl hs1)).elim
      · exact (h1 (Or.inr (Or.inl hs2))).elim
      · obtain ⟨v, rfl, hadj⟩ := (crossEdge_at_port_iff h L P hL G₀ y).mp hc1
        exact ⟨v, hadj, Or.inl ⟨rfl, rfl⟩⟩
      · cases y <;>
          simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, crossEdge] at hc2
    · by_cases hy : y = h.portVertex L P
      · subst hy
        rcases h0 with hs1 | hs2 | hc1 | hc2
        · exact (h1 (Or.inl hs1)).elim
        · exact (h1 (Or.inr (Or.inl hs2))).elim
        · cases x <;>
            simp [DiffersAtOneSingletonIncidence.portVertex, TransferVertex.port, crossEdge] at hc1
        · obtain ⟨v, rfl, hadj⟩ := (crossEdge_at_port_iff h L P hL G₀ x).mp hc2
          exact ⟨v, hadj, Or.inr ⟨rfl, rfl⟩⟩
      · exact (h1 ((onePort_adj_eq_off_port h L P hL hP hx hy).mp h0)).elim
  · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨(adj_at_port_armTip_iff h L P hL hP G₀ v).mpr hadj, ?_⟩
      rw [adj_at_port_armTip_iff h L P hL hP G₁ v, h.complement_at]
      exact not_not.mpr hadj
    · refine ⟨(transferGraph G₀ L P hL hP).symm.symm _ _
          ((adj_at_port_armTip_iff h L P hL hP G₀ v).mpr hadj), ?_⟩
      intro h1
      have h1' := (transferGraph G₁ L P hL hP).symm.symm _ _ h1
      rw [adj_at_port_armTip_iff h L P hL hP G₁ v, h.complement_at] at h1'
      exact h1' hadj

private lemma adj_sdiff_rev_iff {x y : TransferVertex S L P} :
    ((transferGraph G₁ L P hL hP).Adj x y ∧ ¬ (transferGraph G₀ L P hL hP).Adj x y) ↔
      ∃ v : Fin 4, G₁.adj h.i₀ h.u₀ h.j₀ v ∧
        ((x = h.portVertex L P ∧ y = h.armTip L P hL v) ∨
         (x = h.armTip L P hL v ∧ y = h.portVertex L P)) := by
  let hsymm : DiffersAtOneSingletonIncidence G₁ G₀ :=
    { i₀ := h.i₀
      hsize := h.hsize
      j₀ := h.j₀
      hinc := h.hinc
      agree_other := fun i u j v hor => (h.agree_other i u j v hor).symm
      complement_at := fun u v => by rw [h.complement_at u v, not_not] }
  simpa [hsymm, DiffersAtOneSingletonIncidence.portVertex, DiffersAtOneSingletonIncidence.u₀,
    DiffersAtOneSingletonIncidence.armTip, DiffersAtOneSingletonIncidence.r₀] using
    adj_sdiff_iff hsymm L P hL hP (x := x) (y := y)

/-- The set of deleted edges (`G₀ \ G₁`) is the image of the 2 `G₀`-live triple indices under `diffEdge`. -/
theorem onePort_sdiff_left_edgeFinset_eq :
    (transferGraph G₀ L P hL hP).edgeFinset \ (transferGraph G₁ L P hL hP).edgeFinset =
      (Finset.univ.filter fun v : Fin 4 => G₀.adj h.i₀ h.u₀ h.j₀ v).image (h.diffEdge L P hL) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        DiffersAtOneSingletonIncidence.diffEdge]
      rw [adj_sdiff_iff h L P hL hP]
      constructor
      · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨v, hadj, rfl⟩
        · exact ⟨v, hadj, Sym2.eq_swap⟩
      · rintro ⟨v, hadj, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨v, hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, hadj, Or.inr ⟨rfl, rfl⟩⟩

/-- The set of inserted edges (`G₁ \ G₀`) is the image of the 2 `G₁`-live triple indices under `diffEdge`. -/
theorem onePort_sdiff_right_edgeFinset_eq :
    (transferGraph G₁ L P hL hP).edgeFinset \ (transferGraph G₀ L P hL hP).edgeFinset =
      (Finset.univ.filter fun v : Fin 4 => G₁.adj h.i₀ h.u₀ h.j₀ v).image (h.diffEdge L P hL) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        DiffersAtOneSingletonIncidence.diffEdge]
      rw [adj_sdiff_rev_iff h L P hL hP]
      constructor
      · rintro ⟨v, hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨v, hadj, rfl⟩
        · exact ⟨v, hadj, Sym2.eq_swap⟩
      · rintro ⟨v, hadj, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨v, hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, hadj, Or.inr ⟨rfl, rfl⟩⟩

include h in
/-- Exactly 2 edges are deleted when passing from `transferGraph G₀` to `transferGraph G₁`. -/
theorem onePort_sdiff_left_edgeFinset_card :
    ((transferGraph G₀ L P hL hP).edgeFinset \ (transferGraph G₁ L P hL hP).edgeFinset).card = 2 := by
  rw [onePort_sdiff_left_edgeFinset_eq h L P hL hP,
    Finset.card_image_of_injective _ (h.diffEdge_injective L P hL)]
  exact G₀.bit_deg_two h.i₀ h.u₀ h.j₀ h.hinc

include h in
/-- Exactly 2 edges are inserted when passing from `transferGraph G₀` to `transferGraph G₁`. -/
theorem onePort_sdiff_right_edgeFinset_card :
    ((transferGraph G₁ L P hL hP).edgeFinset \ (transferGraph G₀ L P hL hP).edgeFinset).card = 2 := by
  rw [onePort_sdiff_right_edgeFinset_eq h L P hL hP,
    Finset.card_image_of_injective _ (h.diffEdge_injective L P hL)]
  exact G₁.bit_deg_two h.i₀ h.u₀ h.j₀ h.hinc

/-- The symmetric difference of the edge sets of `transferGraph G₀` and `transferGraph G₁`
is precisely the set of 4 edges `s(h.portVertex L P, h.armTip L P hL v)` for `v : Fin 4`. -/
theorem onePort_symmDiff_edgeFinset_eq :
    symmDiff (transferGraph G₀ L P hL hP).edgeFinset (transferGraph G₁ L P hL hP).edgeFinset =
      Finset.univ.image (h.diffEdge L P hL) := by
  rw [symmDiff_def,
    onePort_sdiff_left_edgeFinset_eq h L P hL hP,
    onePort_sdiff_right_edgeFinset_eq h L P hL hP,
    ← Finset.image_union]
  congr 1
  ext v
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h.complement_at]
  exact ⟨fun _ => trivial, fun _ => em _⟩

/-- Elementwise characterization of `symmDiff` of the two edge sets. -/
theorem onePort_mem_symmDiff_edgeFinset_iff (e : Sym2 (TransferVertex S L P)) :
    e ∈ symmDiff (transferGraph G₀ L P hL hP).edgeFinset (transferGraph G₁ L P hL hP).edgeFinset ↔
      ∃ v : Fin 4, e = s(h.portVertex L P, h.armTip L P hL v) := by
  rw [onePort_symmDiff_edgeFinset_eq h L P hL hP]
  simp [DiffersAtOneSingletonIncidence.diffEdge, eq_comm]

include h in
/-- The symmetric difference of the edge sets of `transferGraph G₀` and `transferGraph G₁`
has cardinality exactly 4. -/
theorem onePort_symmDiff_edgeFinset_card :
    (symmDiff (transferGraph G₀ L P hL hP).edgeFinset (transferGraph G₁ L P hL hP).edgeFinset).card = 4 := by
  rw [onePort_symmDiff_edgeFinset_eq h L P hL hP,
    Finset.card_image_of_injective _ (h.diffEdge_injective L P hL),
    Finset.card_univ, Fintype.card_fin]

end OnePortDiffTheorems

end WlTransfer

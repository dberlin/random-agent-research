import Mathlib
import Hypercube

/-!
# The graphs `Y₂`, `Y₄` and `Q₄⁻` on sixteen vertices (Section 12.6)

`Y2` and `Y4` are the two graphs defined before Theorem 35.14, on the vertex type `Fin 16`, and
`Qm i j` is `Q_k^+` without the edges of `M_(i,0)` and `M_(j,0)`; for `k = 4` and the first two
directions it is the graph `Q_4^-` of Proposition 35.13. For each of the three graphs: 32 edges,
the numbers of vertices of degrees `3`, `4`, `5`, an odd cycle, and a partition of the edges into
eight induced matchings of four edges. `Y4iso` is the isomorphism from `Y4` to `Q_4^-` printed in
the proof of Theorem 35.14(c).

The finite statements are checked by `decide +kernel`, that is, by evaluation in the kernel.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

/-! ## Two general remarks -/

/-- A graph with a closed walk of length `3` has no proper `2`-colouring. -/
lemma not_colorable_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : ¬ G.Colorable 2 := by
  rintro ⟨C⟩
  have key : ∀ p q r : Fin 2, p ≠ q → q ≠ r → r ≠ p → False := by decide
  exact key _ _ _ (C.valid h1) (C.valid h2) (C.valid h3)

/-- A graph with a closed walk of length `5` has no proper `2`-colouring. -/
lemma not_colorable_of_five {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a) :
    ¬ G.Colorable 2 := by
  rintro ⟨C⟩
  have key : ∀ p q r s t : Fin 2, ¬ (p ≠ q ∧ q ≠ r ∧ r ≠ s ∧ s ≠ t ∧ t ≠ p) := by decide
  exact key _ _ _ _ _ ⟨C.valid h1, C.valid h2, C.valid h3, C.valid h4, C.valid h5⟩

/-- The graph whose edges are the pairs in `E` (all of them pairs of different vertices). -/
def ofEdges {V : Type*} (E : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

instance {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : DecidableRel (ofEdges E).Adj :=
  fun a b => decidable_of_iff (s(a, b) ∈ E ∧ a ≠ b) (by simp [ofEdges])

lemma ofEdges_adj {V : Type*} {E : Finset (Sym2 V)} {a b : V} :
    (ofEdges E).Adj a b ↔ s(a, b) ∈ E ∧ a ≠ b := by simp [ofEdges]

lemma ofEdges_edgeSet {V : Type*} {E : Finset (Sym2 V)} (h : ∀ e ∈ E, ¬ e.IsDiag) :
    (ofEdges E).edgeSet = E := by
  ext e
  simp only [ofEdges, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h e h'⟩⟩

/-- The conditions of `IsInducedList` for a graph given by its set of edges. -/
lemma isInducedList_ofEdges {V ι : Type*} [DecidableEq V] [Fintype ι] {E : Finset (Sym2 V)}
    {N : ι → Finset (Sym2 V)} (hd : ∀ e ∈ E, ¬ e.IsDiag)
    (hsub : ∀ c, ∀ e ∈ N c, e ∈ E)
    (hmatch : ∀ c, ∀ e ∈ N c, ∀ f ∈ N c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, s(u, w) ∈ E → (∃ e ∈ N c, u ∈ e) → (∃ f ∈ N c, w ∈ f) → s(u, w) ∈ N c)
    (hpart : ∀ e ∈ E, (univ.filter (fun c => e ∈ N c)).card = 1) :
    IsInducedList (ofEdges E) N where
  sub c e he := by rw [ofEdges_edgeSet hd]; exact hsub c e he
  matching := hmatch
  induced c u w h := hind c u w (ofEdges_adj.mp h).1
  part e he := by
    rw [ofEdges_edgeSet hd] at he
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hpart e he)
    refine ⟨c, ?_, fun c' hc' => ?_⟩
    · have : c ∈ univ.filter (fun c => e ∈ N c) := by rw [hc]; simp
      exact (Finset.mem_filter.mp this).2
    · have : c' ∈ univ.filter (fun c => e ∈ N c) := by simp [hc']
      rw [hc] at this
      exact Finset.mem_singleton.mp this

/-! ## The graph `Y₂` -/

namespace Y2V

/-- The vertices of `Y₂`: `h = 0`, `h' = 1`, `a = 2`, `b = 3`, `x_i = 4 + i`, `y_i = 7 + i` for
`i : Fin 3`, `z_j = 10 + j` for `j : Fin 6`. -/
def h : Fin 16 := 0
@[inherit_doc h] def h' : Fin 16 := 1
@[inherit_doc h] def a : Fin 16 := 2
@[inherit_doc h] def b : Fin 16 := 3
@[inherit_doc h] def x (i : Fin 3) : Fin 16 := ⟨4 + i, by omega⟩
@[inherit_doc h] def y (i : Fin 3) : Fin 16 := ⟨7 + i, by omega⟩
@[inherit_doc h] def z (j : Fin 6) : Fin 16 := ⟨10 + j, by omega⟩
/-- The residue of `j` modulo `3`. -/
def md (j : Fin 6) : Fin 3 := ⟨j % 3, by omega⟩
/-- `i` as an element of `Fin 6`. -/
def six (i : Fin 3) : Fin 6 := ⟨i, by omega⟩

end Y2V

open Y2V in
/-- The edges of `Y₂`. -/
def Y2E : Finset (Sym2 (Fin 16)) :=
  {s(a, b), s(h, a), s(h, b), s(h', a), s(h', b)}
    ∪ univ.image (fun i => s(h, x i)) ∪ univ.image (fun i => s(h', y i))
    ∪ univ.image (fun i => s(x i, y (i + 1)))
    ∪ univ.image (fun j => s(z j, z (j + 1)))
    ∪ univ.image (fun j => s(z j, x (md j))) ∪ univ.image (fun j => s(z j, y (md j)))

/-- The graph `Y₂`. -/
abbrev Y2 : SimpleGraph (Fin 16) := ofEdges Y2E

open Y2V in
/-- The eight matchings of `Y₂`, in the order of the table in the paper. -/
def Y2M : Fin 8 → Finset (Sym2 (Fin 16)) :=
  let c (i : Fin 3) : Finset (Sym2 (Fin 16)) :=
    {s(h, x i), s(h', y i), s(z (six i + 1), z (six i + 2)), s(z (six i + 4), z (six i + 5))}
  ![{s(a, b), s(x 0, y 1), s(x 1, y 2), s(x 2, y 0)}, c 0, c 1, c 2,
    {s(h, a), s(y 0, z 0), s(y 2, z 2), s(y 1, z 4)},
    {s(h, b), s(y 1, z 1), s(y 0, z 3), s(y 2, z 5)},
    {s(h', a), s(x 0, z 0), s(x 2, z 2), s(x 1, z 4)},
    {s(h', b), s(x 1, z 1), s(x 0, z 3), s(x 2, z 5)}]

lemma Y2E_not_diag : ∀ e ∈ Y2E, ¬ e.IsDiag := by decide +kernel

lemma Y2_edgeFinset : Y2.edgeFinset = Y2E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, ofEdges_edgeSet Y2E_not_diag, Finset.mem_coe]

theorem Y2_card_edges : Y2.edgeFinset.card = 32 := by
  rw [Y2_edgeFinset]; decide +kernel

open Y2V in
/-- `h`, `h'` have degree `5`, `a`, `b` degree `3`, the other vertices degree `4`. -/
theorem Y2_degree (p : Fin 16) :
    Y2.degree p = if p = h ∨ p = h' then 5 else if p = a ∨ p = b then 3 else 4 := by
  revert p; decide +kernel

/-- `Y₂` has `2`, `12`, `2` vertices of degrees `3`, `4`, `5`. -/
theorem Y2_degree_counts : (univ.filter (fun p => Y2.degree p = 3)).card = 2 ∧
    (univ.filter (fun p => Y2.degree p = 4)).card = 12 ∧
    (univ.filter (fun p => Y2.degree p = 5)).card = 2 := by
  simp only [Y2_degree]; decide +kernel

open Y2V in
/-- `Y₂` contains the triangle `h a b`. -/
theorem Y2_triangle : Y2.Adj h a ∧ Y2.Adj a b ∧ Y2.Adj b h := by decide +kernel

theorem Y2_not_colorable : ¬ Y2.Colorable 2 :=
  not_colorable_of_triangle Y2_triangle.1 Y2_triangle.2.1 Y2_triangle.2.2

/-- The eight matchings of `Y₂` are induced matchings partitioning its edges. -/
theorem Y2_isList : IsInducedList Y2 Y2M :=
  isInducedList_ofEdges Y2E_not_diag (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem Y2_class_card (c : Fin 8) : (Y2M c).card = 4 := by
  revert c; decide +kernel

/-! ## The graph `Y₄` -/

namespace Y4V

/-- The vertices of `Y₄`: `h_i = i`, `l_i = 4 + i`, `u_i^s = 8 + 4 s + i` for `i : Fin 4`,
`s : Fin 2`. -/
def h (i : Fin 4) : Fin 16 := ⟨i, by omega⟩
@[inherit_doc h] def l (i : Fin 4) : Fin 16 := ⟨4 + i, by omega⟩
@[inherit_doc h] def u (s : Fin 2) (i : Fin 4) : Fin 16 := ⟨8 + 4 * s + i, by omega⟩

end Y4V

open Y4V in
/-- The edges of `Y₄`. -/
def Y4E : Finset (Sym2 (Fin 16)) :=
  (univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).image (fun p => s(h p.1, l p.2))
    ∪ univ.image (fun p : Fin 4 × Fin 2 => s(h p.1, u p.2 p.1))
    ∪ (univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).image (fun p => s(u 0 p.1, u 1 p.2))

/-- The graph `Y₄`. -/
abbrev Y4 : SimpleGraph (Fin 16) := ofEdges Y4E

open Y4V in
/-- The eight matchings of `Y₄`: the two sets `{h_i u_i^s}` and, for `i < j` with complementary
pair `g < k`, the sets `{u_i^0 u_j^1, u_i^1 u_j^0, h_g l_k, h_k l_g}`. -/
def Y4M : Fin 8 → Finset (Sym2 (Fin 16)) :=
  let t (s : Fin 2) : Finset (Sym2 (Fin 16)) := univ.image (fun i => s(h i, u s i))
  let c (i j g k : Fin 4) : Finset (Sym2 (Fin 16)) :=
    {s(u 0 i, u 1 j), s(u 1 i, u 0 j), s(h g, l k), s(h k, l g)}
  ![t 0, t 1, c 0 1 2 3, c 0 2 1 3, c 0 3 1 2, c 1 2 0 3, c 1 3 0 2, c 2 3 0 1]

lemma Y4E_not_diag : ∀ e ∈ Y4E, ¬ e.IsDiag := by decide +kernel

lemma Y4_edgeFinset : Y4.edgeFinset = Y4E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, ofEdges_edgeSet Y4E_not_diag, Finset.mem_coe]

theorem Y4_card_edges : Y4.edgeFinset.card = 32 := by
  rw [Y4_edgeFinset]; decide +kernel

open Y4V in
/-- The `h_i` have degree `5`, the `l_i` degree `3`, the `u_i^s` degree `4`. -/
theorem Y4_degree (i : Fin 4) :
    Y4.degree (h i) = 5 ∧ Y4.degree (l i) = 3 ∧ ∀ s, Y4.degree (u s i) = 4 := by
  revert i; decide +kernel

/-- `Y₄` has `4`, `8`, `4` vertices of degrees `3`, `4`, `5`. -/
theorem Y4_degree_counts : (univ.filter (fun p => Y4.degree p = 3)).card = 4 ∧
    (univ.filter (fun p => Y4.degree p = 4)).card = 8 ∧
    (univ.filter (fun p => Y4.degree p = 5)).card = 4 := by decide +kernel

open Y4V in
/-- `Y₄` contains the 5-cycle `h_0, u_0^0, u_1^1, u_2^0, u_0^1`. -/
theorem Y4_five_cycle : Y4.Adj (h 0) (u 0 0) ∧ Y4.Adj (u 0 0) (u 1 1) ∧
    Y4.Adj (u 1 1) (u 0 2) ∧ Y4.Adj (u 0 2) (u 1 0) ∧ Y4.Adj (u 1 0) (h 0) ∧
    [h 0, u 0 0, u 1 1, u 0 2, u 1 0].Nodup := by decide +kernel

theorem Y4_not_colorable : ¬ Y4.Colorable 2 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Y4_five_cycle
  exact not_colorable_of_five h1 h2 h3 h4 h5

/-- The eight matchings of `Y₄` are induced matchings partitioning its edges. -/
theorem Y4_isList : IsInducedList Y4 Y4M :=
  isInducedList_ofEdges Y4E_not_diag (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem Y4_class_card (c : Fin 8) : (Y4M c).card = 4 := by
  revert c; decide +kernel

/-- `Y₂` and `Y₄` are not isomorphic. -/
theorem Y2_not_iso_Y4 : IsEmpty (Y2 ≃g Y4) := by
  refine ⟨fun f => ?_⟩
  have h : (univ.filter (fun p => Y2.degree p = 5)).card
      = (univ.filter (fun p => Y4.degree p = 5)).card := by
    refine Finset.card_equiv f.toEquiv (fun p => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show f.toEquiv p = f p from rfl, f.degree_eq]
  rw [Y2_degree_counts.2.2, Y4_degree_counts.2.2] at h
  omega

/-- The cube `Q 4` is isomorphic to neither of them, because it is bipartite. -/
theorem Q4_not_iso : IsEmpty (Q 4 ≃g Y2) ∧ IsEmpty (Q 4 ≃g Y4) :=
  ⟨⟨fun f => Y2_not_colorable (cube_colorable.of_hom f.symm.toHom)⟩,
    ⟨fun f => Y4_not_colorable (cube_colorable.of_hom f.symm.toHom)⟩⟩

/-! ## The graph `Q_k^+` without two matchings -/

variable {k : ℕ}

/-- `Q_k^+` without the edges of `M_(i,0)` and `M_(j,0)`. -/
def Qm (i j : Fin k) : SimpleGraph (Cube k) :=
  (Qp k).deleteEdges ((cubeM k i false ∪ cubeM k j false : Finset (Sym2 (Cube k))) : Set _)

instance (i j : Fin k) : DecidableRel (Qm i j).Adj := fun x y =>
  decidable_of_iff ((Qp k).Adj x y ∧ s(x, y) ∉ cubeM k i false ∪ cubeM k j false)
    (by simp [Qm, SimpleGraph.deleteEdges_adj])

/-- The indices of the matchings of `Q_k^+` other than `M_(i,0)` and `M_(j,0)`. -/
abbrev QmIdx (i j : Fin k) : Type :=
  {c : Option (Fin k) × Bool // c ≠ (some i, false) ∧ c ≠ (some j, false)}

/-- The matchings of `Q_k^+` other than `M_(i,0)` and `M_(j,0)`. -/
def QmM (i j : Fin k) (c : QmIdx i j) : Finset (Sym2 (Cube k)) :=
  match c.1.1 with
  | none => antiM k c.1.2
  | some a => cubeM k a c.1.2

/-- For `i ≠ j` there are `2 k` of them. -/
theorem QmIdx_card {i j : Fin k} (hij : i ≠ j) : Fintype.card (QmIdx i j) = 2 * k := by
  have h : Fintype.card (QmIdx i j) =
      ((univ.erase (some i, false)).erase (some j, false) :
        Finset (Option (Fin k) × Bool)).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext c
    simp [and_comm]
  rw [h, Finset.card_erase_of_mem (by simp [hij.symm]), Finset.card_erase_of_mem (by simp)]
  simp
  omega

/-- **Proposition 35.13, partition.** For even `k ≥ 2` the remaining matchings are induced
matchings of `Qm i j` partitioning its edges. -/
theorem Qm_isList (hk : 2 ≤ k) (he : Even k) (i j : Fin k) :
    IsInducedList (Qm i j) (QmM i j) := by
  have H := cubePlus_isList hk he
  have hedge : ∀ e, e ∈ (Qm i j).edgeSet ↔
      e ∈ (Qp k).edgeSet ∧ e ∉ cubeM k i false ∧ e ∉ cubeM k j false := by
    intro e
    simp [Qm, SimpleGraph.edgeSet_deleteEdges]
  refine ⟨fun c e hc => ?_, fun c => H.matching c.1, fun c u w h => ?_, fun e he' => ?_⟩
  · have hE := H.sub c.1 e hc
    obtain ⟨c0, -, hu⟩ := H.part e hE
    refine (hedge e).mpr ⟨hE, fun h => c.2.1 ?_, fun h => c.2.2 ?_⟩
    · exact (hu c.1 hc).trans (hu (some i, false) h).symm
    · exact (hu c.1 hc).trans (hu (some j, false) h).symm
  · exact H.induced c.1 u w ((SimpleGraph.deleteEdges_le _) h)
  · obtain ⟨hE, h1, h2⟩ := (hedge e).mp he'
    obtain ⟨c0, hc0, hu⟩ := H.part e hE
    refine ⟨⟨c0, ?_, ?_⟩, hc0, fun c hc => Subtype.ext (hu c.1 hc)⟩
    · rintro rfl; exact h1 hc0
    · rintro rfl; exact h2 hc0

/-- Each of these matchings has `2^k / 4` edges. -/
theorem Qm_class_card (hk : 2 ≤ k) (he : Even k) (i j : Fin k) (c : QmIdx i j) :
    4 * (QmM i j c).card = 2 ^ k := cubePlus_card hk he c.1

/-! ## The case `k = 4` -/

/-- The graph `Q_4^-` of Proposition 35.13. -/
abbrev Q4m : SimpleGraph (Cube 4) := Qm 0 1

/-- The map printed in the proof of Theorem 35.14(c): the images of `h_0, …, h_3`, of
`l_0, …, l_3`, of `u_0^0, …, u_3^0` and of `u_0^1, …, u_3^1`. -/
def Y4map : Fin 16 → Cube 4 :=
  let o := false
  let i := true
  ![![o, o, o, i], ![o, o, i, o], ![i, i, o, o], ![i, i, i, i],
    ![i, i, o, i], ![i, i, i, o], ![o, o, o, o], ![o, o, i, i],
    ![i, o, o, i], ![i, o, i, o], ![o, i, o, o], ![o, i, i, i],
    ![o, i, o, i], ![o, i, i, o], ![i, o, o, o], ![i, o, i, i]]

open Y4V in
/-- `Y4map` is the map described in words in the paper: `l_i` goes to `h_i + 1100`, and `u_i^0`,
`u_i^1` go to the two vectors `h_i + 1000`, `h_i + 0100`, with `x_1 + x_3 + x_4` even for `u_i^0`
and odd for `u_i^1`. -/
theorem Y4map_spec (i : Fin 4) :
    Y4map (l i) = flp (flp (Y4map (h i)) 0) 1 ∧
    ({Y4map (u 0 i), Y4map (u 1 i)} : Finset (Cube 4))
      = {flp (Y4map (h i)) 0, flp (Y4map (h i)) 1} ∧
    (∀ s, xor (xor (Y4map (u s i) 0) (Y4map (u s i) 2)) (Y4map (u s i) 3) = decide (s = 1)) := by
  revert i; decide +kernel

lemma Y4map_bijective : Function.Bijective Y4map := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by simp⟩

lemma Y4map_adj : ∀ p q, Q4m.Adj (Y4map p) (Y4map q) ↔ Y4.Adj p q := by decide +kernel

/-- **`Y₄` is isomorphic to `Q_4^-`**, by `Y4map`. -/
noncomputable def Y4iso : Y4 ≃g Q4m where
  toEquiv := Equiv.ofBijective Y4map Y4map_bijective
  map_rel_iff' := Y4map_adj _ _

theorem Y4iso_apply (p : Fin 16) : Y4iso p = Y4map p := rfl

theorem Q4m_card_edges : Q4m.edgeFinset.card = 32 := by
  rw [← Y4iso.card_edgeFinset_eq, Y4_card_edges]

/-- `Q_4^-` has `4`, `8`, `4` vertices of degrees `3`, `4`, `5`. -/
theorem Q4m_degree_counts : (univ.filter (fun x => Q4m.degree x = 3)).card = 4 ∧
    (univ.filter (fun x => Q4m.degree x = 4)).card = 8 ∧
    (univ.filter (fun x => Q4m.degree x = 5)).card = 4 := by
  have h : ∀ d, (univ.filter (fun x => Q4m.degree x = d)).card
      = (univ.filter (fun p => Y4.degree p = d)).card := by
    intro d
    refine (Finset.card_equiv Y4iso.toEquiv (fun p => ?_)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show Y4iso.toEquiv p = Y4iso p from rfl, Y4iso.degree_eq]
  rw [h, h, h]
  exact Y4_degree_counts

/-- `Q_4^-` contains the 5-cycle `0010, 1010, 1000, 1100, 1101`. -/
theorem Q4m_five_cycle :
    let a : Cube 4 := ![false, false, true, false]
    let b : Cube 4 := ![true, false, true, false]
    let c : Cube 4 := ![true, false, false, false]
    let d : Cube 4 := ![true, true, false, false]
    let e : Cube 4 := ![true, true, false, true]
    Q4m.Adj a b ∧ Q4m.Adj b c ∧ Q4m.Adj c d ∧ Q4m.Adj d e ∧ Q4m.Adj e a ∧
      [a, b, c, d, e].Nodup := by decide +kernel

theorem Q4m_not_colorable : ¬ Q4m.Colorable 2 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := Q4m_five_cycle
  exact not_colorable_of_five h1 h2 h3 h4 h5

/-- A vertex of `Y₄` adjacent to `p` and closer to `h_0`, for `p ≠ h_0`. -/
def Y4parent : Fin 16 → Fin 16 := ![0, 6, 5, 5, 1, 0, 0, 0, 0, 12, 12, 12, 0, 8, 8, 8]

theorem Y4_connected : Y4.Connected := by
  have h1 : ∀ p, Y4parent p = p ∨ Y4.Adj p (Y4parent p) := by decide +kernel
  have h2 : ∀ p, Y4parent (Y4parent (Y4parent p)) = 0 := by decide +kernel
  have h3 : ∀ p, Y4.Reachable p (Y4parent p) := by
    intro p
    rcases h1 p with h | h
    · rw [h]
    · exact h.reachable
  have h4 : ∀ p, Y4.Reachable p 0 := by
    intro p
    have := ((h3 p).trans (h3 _)).trans (h3 _)
    rwa [h2] at this
  exact ⟨fun p q => (h4 p).trans (h4 q).symm⟩

theorem Q4m_connected : Q4m.Connected := Y4iso.connected_iff.mp Y4_connected

/-- The `8` remaining matchings partition the edges of `Q_4^-` and are induced. -/
theorem Q4m_isList : IsInducedList Q4m (QmM 0 1) := Qm_isList (by norm_num) (by decide) 0 1

theorem Q4m_index_card : Fintype.card (QmIdx (0 : Fin 4) 1) = 8 := QmIdx_card (by decide)

theorem Q4m_class_card (c : QmIdx (0 : Fin 4) 1) : (QmM 0 1 c).card = 4 := by
  have := Qm_class_card (k := 4) (by norm_num) (by decide) 0 1 c
  omega

end InducedMatchingCovers

#print axioms InducedMatchingCovers.Y2_card_edges
#print axioms InducedMatchingCovers.Y2_degree_counts
#print axioms InducedMatchingCovers.Y2_not_colorable
#print axioms InducedMatchingCovers.Y2_isList
#print axioms InducedMatchingCovers.Y2_class_card
#print axioms InducedMatchingCovers.Y4_card_edges
#print axioms InducedMatchingCovers.Y4_degree_counts
#print axioms InducedMatchingCovers.Y4_not_colorable
#print axioms InducedMatchingCovers.Y4_isList
#print axioms InducedMatchingCovers.Y4_class_card
#print axioms InducedMatchingCovers.Y2_not_iso_Y4
#print axioms InducedMatchingCovers.Q4_not_iso
#print axioms InducedMatchingCovers.Qm_isList
#print axioms InducedMatchingCovers.Qm_class_card
#print axioms InducedMatchingCovers.Y4iso
#print axioms InducedMatchingCovers.Q4m_card_edges
#print axioms InducedMatchingCovers.Q4m_degree_counts
#print axioms InducedMatchingCovers.Q4m_not_colorable
#print axioms InducedMatchingCovers.Q4m_connected
#print axioms InducedMatchingCovers.Q4m_isList
#print axioms InducedMatchingCovers.Q4m_class_card

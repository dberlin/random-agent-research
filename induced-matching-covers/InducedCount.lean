import Mathlib

/-!
# Two counting bounds for induced matchings of a simple graph (Section 12.6)

A single induced matching of a simple graph `G` is a set `M : Finset (Sym2 V)` with the three
hypotheses used in `Headline.lean` for the classes of a partition: `M ⊆ G.edgeFinset`; two edges
of `M` sharing a vertex are equal; an edge of `G` between two vertices covered by `M` is in `M`.

* Lemma 35.11. `triangle_conflict`: no induced matching contains two different edges that each
  contain a vertex of a triangle `x y z`. `card_triangleE`: there are `d_x + d_y + d_z - 3` such
  edges. `triangle_cover_bound`: a list of `r` induced matchings covering every edge at least `ℓ`
  times satisfies `(d_x + d_y + d_z - 3) ℓ ≤ r`; `regular_triangle_bound` and
  `regular_no_triangle` are the consequences for regular graphs.
* The count behind inequality (16.14). `card_meetE`: an edge `u w` meets `d_u + d_w - 1` edges,
  itself included; `meetE_disjoint`: for two edges of an induced matching these sets are disjoint;
  `regular_matching_bound`: `(2 k - 1) |M| ≤ m` in a `k`-regular graph; `quartic_matching_bound`:
  `7 |M| ≤ 2 v` in a `4`-regular graph.
* `quartic_order_ne_thirteen`: the case `v = 13` of Proposition 35.12.
* Degree six. `sextic_matching_bound`: `11 |M| ≤ 3 v` in a `6`-regular graph;
  `sextic_order_of_fifteen`: so `v ≥ 55` if `|M| ≥ 15`. `label_multiplicities`: the solution of the
  two relations in the proof of Lemma 35.27.
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ## Triangles -/

/-- If an induced matching contains two edges `e`, `f` with `p ∈ e`, `q ∈ f` and `p`, `q` are
equal or adjacent, then `e = f`. -/
lemma induced_conflict {M : Finset (Sym2 V)}
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M)
    {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) {p q : V} (hp : p ∈ e) (hq : q ∈ f)
    (hpq : p = q ∨ G.Adj p q) : e = f := by
  rcases hpq with rfl | hadj
  · exact hmatch e he f hf p hp hq
  · have h := hind p q hadj ⟨e, he, hp⟩ ⟨f, hf, hq⟩
    exact (hmatch e he _ h p hp (Sym2.mem_mk_left _ _)).trans
      (hmatch _ h f hf q (Sym2.mem_mk_right _ _) hq)

/-- **Lemma 35.11, first statement.** No induced matching contains two different edges that each
contain a vertex of the triangle `x y z`. -/
theorem triangle_conflict {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    {M : Finset (Sym2 V)}
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M)
    {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M)
    (hte : x ∈ e ∨ y ∈ e ∨ z ∈ e) (htf : x ∈ f ∨ y ∈ f ∨ z ∈ f) : e = f := by
  rcases hte with h | h | h <;> rcases htf with h' | h' | h' <;>
    refine induced_conflict hmatch hind he hf h h' ?_
  · exact Or.inl rfl
  · exact Or.inr hxy
  · exact Or.inr hxz
  · exact Or.inr hxy.symm
  · exact Or.inl rfl
  · exact Or.inr hyz
  · exact Or.inr hxz.symm
  · exact Or.inr hyz.symm
  · exact Or.inl rfl

variable (G) in
/-- The edges containing at least one of `x`, `y`, `z`. -/
def triangleE (x y z : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => x ∈ e ∨ y ∈ e ∨ z ∈ e)

lemma incidenceFinset_eq_filter (x : V) :
    G.incidenceFinset x = G.edgeFinset.filter (fun e => x ∈ e) := by
  ext e
  simp [SimpleGraph.incidenceSet]

lemma edges_through_two {u w : V} (h : G.Adj u w) :
    G.edgeFinset.filter (fun e => u ∈ e) ∩ G.edgeFinset.filter (fun e => w ∈ e) = {s(u, w)} := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨-, hu⟩, -, hw⟩
    exact (Sym2.mem_and_mem_iff h.ne).mp ⟨hu, hw⟩
  · rintro rfl
    have := SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)
    exact ⟨⟨this, Sym2.mem_mk_left _ _⟩, this, Sym2.mem_mk_right _ _⟩

lemma card_through (x : V) : (G.edgeFinset.filter (fun e => x ∈ e)).card = G.degree x := by
  rw [← incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]

/-- The number of edges meeting a triangle is `d_x + d_y + d_z - 3`. -/
theorem card_triangleE {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    (triangleE G x y z).card + 3 = G.degree x + G.degree y + G.degree z := by
  set A := G.edgeFinset.filter (fun e => x ∈ e)
  set B := G.edgeFinset.filter (fun e => y ∈ e)
  set C := G.edgeFinset.filter (fun e => z ∈ e)
  have hT : triangleE G x y z = (A ∪ B) ∪ C := by
    unfold triangleE
    rw [Finset.filter_or, Finset.filter_or, Finset.union_assoc]
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : (A ∪ B) ∩ C = {s(x, z), s(y, z)} := by
    rw [Finset.union_inter_distrib_right, edges_through_two hxz, edges_through_two hyz]
    rfl
  have h4 : ({s(x, z), s(y, z)} : Finset (Sym2 V)).card = 2 := by
    apply Finset.card_pair
    intro h
    exact hxy.ne (Sym2.congr_left.mp h)
  rw [h3, h4] at h1
  rw [edges_through_two hxy, Finset.card_singleton] at h2
  have hA : A.card = G.degree x := card_through x
  have hB : B.card = G.degree y := card_through y
  have hC : C.card = G.degree z := card_through z
  rw [hT]
  omega

/-- **Lemma 35.11, second statement.** If every edge lies in at least `ℓ` of `r` induced
matchings, then `(d_x + d_y + d_z - 3) ℓ ≤ r` for every triangle `x y z`. -/
theorem triangle_cover_bound {r ℓ : ℕ} (M : Fin r → Finset (Sym2 V))
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, ℓ ≤ (univ.filter (fun c => e ∈ M c)).card)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    (G.degree x + G.degree y + G.degree z - 3) * ℓ ≤ r := by
  have hT : (triangleE G x y z).card = G.degree x + G.degree y + G.degree z - 3 := by
    have := card_triangleE hxy hyz hxz
    omega
  rw [← hT, ← smul_eq_mul]
  calc (triangleE G x y z).card • ℓ
      ≤ ∑ e ∈ triangleE G x y z, (univ.filter (fun c => e ∈ M c)).card :=
        Finset.card_nsmul_le_sum _ _ _ (fun e he => hcov e (Finset.mem_filter.mp he).1)
    _ = ((triangleE G x y z).biUnion (fun e => univ.filter (fun c => e ∈ M c))).card := by
        refine (Finset.card_biUnion ?_).symm
        intro e he f hf hef
        rw [Function.onFun, Finset.disjoint_left]
        intro c hc hc'
        exact hef (triangle_conflict hxy hyz hxz (hmatch c) (hind c) (Finset.mem_filter.mp hc).2
          (Finset.mem_filter.mp hc').2 (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2)
    _ ≤ (univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = r := by simp

/-- In a `k`-regular graph with a triangle, `(3 k - 3) ℓ ≤ r`. -/
theorem regular_triangle_bound {k r ℓ : ℕ} (hreg : G.IsRegularOfDegree k)
    (M : Fin r → Finset (Sym2 V))
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, ℓ ≤ (univ.filter (fun c => e ∈ M c)).card)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    (3 * k - 3) * ℓ ≤ r := by
  have h := triangle_cover_bound M hmatch hind hcov hxy hyz hxz
  rw [hreg x, hreg y, hreg z] at h
  rwa [show 3 * k - 3 = k + k + k - 3 by omega]

/-- For `k ≥ 4` and `ℓ ≥ 1`, a `k`-regular graph with an `ℓ`-fold cover by `2 k ℓ` induced
matchings contains no triangle. -/
theorem regular_no_triangle {k ℓ : ℕ} (hk : 4 ≤ k) (hℓ : 0 < ℓ) (hreg : G.IsRegularOfDegree k)
    (M : Fin (2 * k * ℓ) → Finset (Sym2 V))
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, ℓ ≤ (univ.filter (fun c => e ∈ M c)).card)
    (x y z : V) : ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) := by
  rintro ⟨hxy, hyz, hxz⟩
  have h := regular_triangle_bound hreg M hmatch hind hcov hxy hyz hxz
  have := Nat.le_of_mul_le_mul_right h hℓ
  omega

/-! ## The size of an induced matching -/

variable (G) in
/-- The edges of `G` sharing a vertex with `e` (`e` itself included if it is an edge). -/
def meetE (e : Sym2 V) : Finset (Sym2 V) := G.edgeFinset.filter (fun f => ∃ x, x ∈ e ∧ x ∈ f)

/-- An edge `u w` meets `d_u + d_w - 1` edges, itself included. -/
theorem card_meetE {u w : V} (h : G.Adj u w) :
    (meetE G s(u, w)).card + 1 = G.degree u + G.degree w := by
  have hU : meetE G s(u, w) =
      G.edgeFinset.filter (fun e => u ∈ e) ∪ G.edgeFinset.filter (fun e => w ∈ e) := by
    unfold meetE
    rw [← Finset.filter_or]
    refine Finset.filter_congr (fun f _ => ?_)
    simp [Sym2.mem_iff, or_and_right, exists_or]
  have h1 := Finset.card_union_add_card_inter (G.edgeFinset.filter (fun e => u ∈ e))
    (G.edgeFinset.filter (fun e => w ∈ e))
  rw [edges_through_two h, Finset.card_singleton, card_through, card_through] at h1
  rw [hU, h1]

/-- In a `k`-regular graph every edge meets exactly `2 k - 1` edges, itself included. -/
theorem card_meetE_regular {k : ℕ} (hreg : G.IsRegularOfDegree k) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) : (meetE G e).card = 2 * k - 1 := by
  induction e using Sym2.ind with
  | _ u w =>
    have h := card_meetE (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he))
    rw [hreg u, hreg w] at h
    omega

/-- For two different edges of an induced matching no edge of `G` meets both. -/
theorem meetE_disjoint {M : Finset (Sym2 V)}
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M)
    {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) (hef : e ≠ f) :
    Disjoint (meetE G e) (meetE G f) := by
  rw [Finset.disjoint_left]
  intro g hg hg'
  obtain ⟨hgE, p, hp, hpg⟩ := Finset.mem_filter.mp hg
  obtain ⟨-, q, hq, hqg⟩ := Finset.mem_filter.mp hg'
  refine hef (induced_conflict hmatch hind he hf hp hq ?_)
  by_cases hpq : p = q
  · exact Or.inl hpq
  · rw [(Sym2.mem_and_mem_iff hpq).mp ⟨hpg, hqg⟩] at hgE
    exact Or.inr (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hgE))

/-- An induced matching `M` of a `k`-regular graph with `m` edges has `(2 k - 1) |M| ≤ m`. -/
theorem regular_matching_bound {k : ℕ} (hreg : G.IsRegularOfDegree k) {M : Finset (Sym2 V)}
    (hsub : M ⊆ G.edgeFinset)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M) :
    (2 * k - 1) * M.card ≤ G.edgeFinset.card := by
  have h1 : (M.biUnion (meetE G)).card = ∑ e ∈ M, (meetE G e).card :=
    Finset.card_biUnion (fun e he f hf hef => meetE_disjoint hmatch hind he hf hef)
  rw [Finset.sum_congr rfl (fun e he => card_meetE_regular hreg (hsub he)), Finset.sum_const,
    smul_eq_mul, mul_comm] at h1
  rw [← h1]
  exact Finset.card_le_card
    (Finset.biUnion_subset.mpr (fun e _ => Finset.filter_subset _ _))

/-- A `4`-regular graph with `v` vertices has `2 v` edges. -/
lemma quartic_card_edges (hreg : G.IsRegularOfDegree 4) :
    G.edgeFinset.card = 2 * Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun x _ => hreg x), Finset.sum_const, smul_eq_mul,
    Finset.card_univ] at h
  omega

/-- **Inequality (16.14).** An induced matching `M` of a `4`-regular graph with `v` vertices has
`7 |M| ≤ 2 v`. -/
theorem quartic_matching_bound (hreg : G.IsRegularOfDegree 4) {M : Finset (Sym2 V)}
    (hsub : M ⊆ G.edgeFinset)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M) :
    7 * M.card ≤ 2 * Fintype.card V := by
  rw [← quartic_card_edges hreg]
  exact regular_matching_bound hreg hsub hmatch hind

/-- The sizes of the entries of an `ℓ`-fold cover have the sum `m ℓ`. -/
lemma sum_card_cover {r ℓ : ℕ} (M : Fin r → Finset (Sym2 V)) (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ) :
    ∑ c, (M c).card = G.edgeFinset.card * ℓ := by
  have h : ∀ c, (M c).card = ∑ e ∈ G.edgeFinset, if e ∈ M c then 1 else 0 := by
    intro c
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub c)]
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.card_filter, hcov e he]

/-- **Proposition 35.12, order 13.** A `4`-regular graph with an `ℓ`-fold cover, `ℓ ≥ 1`, by
`8 ℓ` induced matchings does not have `13` vertices. -/
theorem quartic_order_ne_thirteen (hreg : G.IsRegularOfDegree 4) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (M : Fin (8 * ℓ) → Finset (Sym2 V)) (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ) :
    Fintype.card V ≠ 13 := by
  intro hv
  have h1 := sum_card_cover M hsub hcov
  rw [quartic_card_edges hreg, hv] at h1
  have h2 : ∑ c, (M c).card ≤ ∑ _c : Fin (8 * ℓ), 3 := by
    refine Finset.sum_le_sum (fun c _ => ?_)
    have := quartic_matching_bound hreg (hsub c) (hmatch c) (hind c)
    rw [hv] at this
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- An induced matching of a `6`-regular graph with `v` vertices has at most `3 v / 11` edges. -/
theorem sextic_matching_bound (hreg : G.IsRegularOfDegree 6) {M : Finset (Sym2 V)}
    (hsub : M ⊆ G.edgeFinset)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M) :
    11 * M.card ≤ 3 * Fintype.card V := by
  have hE : G.edgeFinset.card = 3 * Fintype.card V := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl (fun x _ => hreg x), Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h
    omega
  rw [← hE]
  exact regular_matching_bound hreg hsub hmatch hind

/-- A `6`-regular graph with an induced matching of at least `15` edges has at least `55`
vertices. -/
theorem sextic_order_of_fifteen (hreg : G.IsRegularOfDegree 6) {M : Finset (Sym2 V)}
    (hsub : M ⊆ G.edgeFinset)
    (hmatch : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ u w, G.Adj u w → (∃ e ∈ M, u ∈ e) → (∃ f ∈ M, w ∈ f) → s(u, w) ∈ M)
    (hM : 15 ≤ M.card) : 55 ≤ Fintype.card V := by
  have := sextic_matching_bound hreg hsub hmatch hind
  omega

/-- The two relations between the multiplicities of the labels in the proof of Lemma 35.27. -/
theorem label_multiplicities {a b c : ℕ} (h1 : a + 5 * b + 10 * c = 15)
    (h2 : 7 * a + 21 * b + 35 * c ≤ 58) : a = 0 ∧ b = 1 ∧ c = 1 := by
  omega

/-- The trace equation in the proof of Proposition 35.12 for order `11` has no solution in
integers. -/
theorem trace_order_eleven (p q : ℤ) (hpq : p + q = 10) :
    (4 : ℝ) + p * (-1 + √3) + q * (-1 - √3) ≠ 0 := by
  intro h
  have hs : Irrational (√3) := Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  have hsum : (p : ℝ) + q = 10 := by exact_mod_cast hpq
  have h1 : ((p - q : ℤ) : ℝ) * √3 = 6 := by push_cast; linarith
  have hne : p - q ≠ 0 := by
    intro h0
    rw [h0] at h1
    norm_num at h1
  refine (hs.intCast_mul hne) ⟨6, ?_⟩
  rw [h1]; norm_num

end InducedMatchingCovers

#print axioms InducedMatchingCovers.triangle_conflict
#print axioms InducedMatchingCovers.triangle_cover_bound
#print axioms InducedMatchingCovers.regular_no_triangle
#print axioms InducedMatchingCovers.regular_matching_bound
#print axioms InducedMatchingCovers.quartic_matching_bound
#print axioms InducedMatchingCovers.quartic_order_ne_thirteen
#print axioms InducedMatchingCovers.trace_order_eleven
#print axioms InducedMatchingCovers.sextic_matching_bound
#print axioms InducedMatchingCovers.sextic_order_of_fifteen
#print axioms InducedMatchingCovers.label_multiplicities

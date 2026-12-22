import Mathlib
import Basic
import DoubleCover
import Exact
import Headline
import Cover
import CoverHeadline
import Hypercube

/-!
# Corollary 2 and bipartite simple graphs

* `bipartite_graph_exact`, `bipartite_graph_cover_exact`: Theorem 1(a) and Theorem 3(a) (integral
  `T`) for a simple graph with a proper 2-colouring (`G.Colorable 2`), deduced from the versions
  for edge sets `E ⊆ α × β` by taking the two colour classes as the sides.
* `cor2_general`, `cor2_bipartite`: an `(r, t)`-RS-type partition (every matching has at least
  `n / 4` edges) of a graph on `n ≥ 1` vertices has `t ≤ 2 log₂ n + 2`, and `t ≤ 2 log₂ n` if the
  graph is bipartite.
* `cor2_bipartite_max`, `cor2_general_max`: equality cases of Corollary 2. For `n = 2^k`, `k ≥ 2`,
  the largest `t` for which a bipartite `(n/4, t)`-RS graph on `n` vertices exists is `2k`
  (`= 2 log₂ n`), attained by the hypercube; for even `k ≥ 2` (`n` a power of `4`), the largest
  `t` for which an `(n/4, t)`-RS graph on `n` vertices exists is `2k + 2` (`= 2 log₂ n + 2`),
  attained by the hypercube with the antipodal matchings. Both are stated with `IsGreatest` over
  graphs on the vertex type `Cube k`; the upper bounds hold on any vertex type (`cor2_general`,
  `cor2_bipartite`).
* `Qp_not_colorable`: for even `k ≥ 2` the graph `Qp k` is not bipartite (from Theorem 1(a)).
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Bipartite simple graphs -/

section Bip

variable (C : V → Bool)

/-- Edges of a simple graph from colour class `true` to colour class `false`. -/
def bipE (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ({x : V // C x = true} × {x : V // C x = false}) :=
  univ.filter (fun p => G.Adj p.1.1 p.2.1)

/-- A class of edges, oriented from colour class `true` to colour class `false`. -/
def bipM {ι : Type*} (M : ι → Finset (Sym2 V)) (c : ι) :
    Finset ({x : V // C x = true} × {x : V // C x = false}) :=
  univ.filter (fun p => s(p.1.1, p.2.1) ∈ M c)

lemma card_sides :
    Fintype.card {x : V // C x = true} + Fintype.card {x : V // C x = false} =
      Fintype.card V := by
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => C x = true)
  rw [← this]
  congr 2

variable (G : SimpleGraph V) [DecidableRel G.Adj] (hC : ∀ u w, G.Adj u w → C u ≠ C w)
include hC

lemma card_bipE : (bipE C G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    unfold bipE at hp
    rw [Finset.mem_filter] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
  · intro p _ q _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · have a := p.1.2; have b := q.2.2
      rw [h1] at a; rw [a] at b; exact absurd b (by simp)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hxy := hC x y he
      by_cases hx : C x = true
      · have hy : C y = false := by cases h : C y <;> simp_all
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), by unfold bipE; simp [he], rfl⟩
      · have hx' : C x = false := by simpa using hx
        have hy : C y = true := by cases h : C y <;> simp_all
        exact ⟨(⟨y, hy⟩, ⟨x, hx'⟩), by unfold bipE; simp [he.symm], Sym2.eq_swap⟩

omit hC in
lemma bipM_props {ι : Type*} (M : ι → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c) :
    (∀ c, bipM C M c ⊆ bipE C G) ∧
    (∀ c, ∀ e ∈ bipM C M c, ∀ f ∈ bipM C M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f) ∧
    (∀ c, ∀ e ∈ bipM C M c, ∀ f ∈ bipM C M c, (e.1, f.2) ∈ bipE C G → (e.1, f.2) ∈ bipM C M c) := by
  refine ⟨fun c p hp => ?_, fun c p hp q hq h => ?_, fun c p hp q hq hE => ?_⟩
  · unfold bipM at hp; unfold bipE
    rw [Finset.mem_filter] at hp ⊢
    have := hsub c hp.2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
    exact ⟨Finset.mem_univ _, this⟩
  · unfold bipM at hp hq
    rw [Finset.mem_filter] at hp hq
    rcases h with h | h
    · have := hmatch c _ hp.2 _ hq.2 p.1.1 (Sym2.mem_mk_left _ _)
        (by rw [h]; exact Sym2.mem_mk_left _ _)
      rw [h, Sym2.congr_right] at this
      exact Prod.ext h (Subtype.ext this)
    · have := hmatch c _ hp.2 _ hq.2 p.2.1 (Sym2.mem_mk_right _ _)
        (by rw [h]; exact Sym2.mem_mk_right _ _)
      rw [h, Sym2.congr_left] at this
      exact Prod.ext (Subtype.ext this) h
  · unfold bipM at hp hq ⊢; unfold bipE at hE
    rw [Finset.mem_filter] at hp hq hE ⊢
    exact ⟨Finset.mem_univ _, hind c p.1.1 q.2.1 hE.2 ⟨_, hp.2, Sym2.mem_mk_left _ _⟩
      ⟨_, hq.2, Sym2.mem_mk_right _ _⟩⟩

omit hC in
lemma mem_bipM_iff {ι : Type*} (M : ι → Finset (Sym2 V))
    (p : {x : V // C x = true} × {x : V // C x = false}) (c : ι) :
    p ∈ bipM C M c ↔ s(p.1.1, p.2.1) ∈ M c := by
  unfold bipM; simp

end Bip

/-- A proper 2-colouring with values in `Bool`. -/
lemma exists_bool_coloring {G : SimpleGraph V} (h : G.Colorable 2) :
    ∃ C : V → Bool, ∀ u w, G.Adj u w → C u ≠ C w := by
  obtain ⟨C⟩ := h
  refine ⟨fun x => decide (C x = 0), fun u w huw => ?_⟩
  have hne := C.valid huw
  have key : ∀ a b : Fin 2, a ≠ b → decide (a = 0) ≠ decide (b = 0) := by decide
  exact key _ _ hne

/-- **Theorem 1(a) for simple graphs.** A bipartite simple graph (`G.Colorable 2`) with `v`
vertices and `m > 0` edges, partitioned into `t` induced matchings with `t v ≤ 4 m`, has
`t ≤ 2 log₂ v`. -/
theorem bipartite_graph_exact (G : SimpleGraph V) [DecidableRel G.Adj] (hcol : G.Colorable 2)
    (t : ℕ) (M : Fin t → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hpart : ∀ e ∈ G.edgeFinset, ∃! c, e ∈ M c)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : t * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card V) := by
  obtain ⟨C, hC⟩ := exists_bool_coloring hcol
  obtain ⟨h1, h2, h3⟩ := bipM_props C G M hsub hmatch hind
  have hP : IsInducedPartition (bipE C G) (bipM C M) := by
    refine ⟨h1, h2, h3, fun p hp => ?_⟩
    have he : s(p.1.1, p.2.1) ∈ G.edgeFinset := by
      unfold bipE at hp; rw [Finset.mem_filter] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
    obtain ⟨c, hc, hu⟩ := hpart _ he
    exact ⟨c, (mem_bipM_iff C M p c).mpr hc,
      fun c' hc' => hu c' ((mem_bipM_iff C M p c').mp hc')⟩
  have hcard := card_bipE C G hC
  have hs := card_sides C
  have h := bipartite_exact hP (by rw [hcard]; exact hpos) (by rw [hcard, hs]; exact hsize)
  rwa [← Nat.cast_add, hs] at h

/-- **Theorem 3(a) for bipartite simple graphs, integral `T`.** -/
theorem bipartite_graph_cover_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcol : G.Colorable 2) (r ℓ T : ℕ) (M : Fin r → Finset (Sym2 V))
    (hsub : ∀ c, M c ⊆ G.edgeFinset)
    (hmatch : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, ∀ x, x ∈ e → x ∈ f → e = f)
    (hind : ∀ c u w, G.Adj u w → (∃ e ∈ M c, u ∈ e) → (∃ f ∈ M c, w ∈ f) → s(u, w) ∈ M c)
    (hcov : ∀ e ∈ G.edgeFinset, (univ.filter (fun c => e ∈ M c)).card = ℓ)
    (hℓ : 0 < ℓ) (hr : r = T * ℓ)
    (hpos : 0 < G.edgeFinset.card)
    (hsize : T * Fintype.card V ≤ 4 * G.edgeFinset.card) :
    (T : ℝ) ≤ 2 * logb 2 (Fintype.card V) := by
  obtain ⟨C, hC⟩ := exists_bool_coloring hcol
  obtain ⟨h1, h2, h3⟩ := bipM_props C G M hsub hmatch hind
  have hP : IsInducedCover (bipE C G) ℓ (bipM C M) := by
    refine ⟨h1, h2, h3, fun p hp => ?_⟩
    have he : s(p.1.1, p.2.1) ∈ G.edgeFinset := by
      unfold bipE at hp; rw [Finset.mem_filter] at hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hp.2
    rw [← hcov _ he]
    congr 1
    exact Finset.filter_congr (fun c _ => mem_bipM_iff C M p c)
  have hcard := card_bipE C G hC
  have hs := card_sides C
  have h := bipartite_cover_exact hP hℓ hr (by rw [hcard]; exact hpos)
    (by rw [hcard, hs]; exact hsize)
  rwa [← Nat.cast_add, hs] at h

/-! ## Corollary 2 -/

lemma card_edgeFinset_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (hM : IsInducedList G M) :
    G.edgeFinset.card = ∑ c, (M c).card := by
  have hU : G.edgeFinset = univ.biUnion M := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨c, hc, -⟩ := hM.part e he
      exact ⟨c, Finset.mem_univ _, hc⟩
    · rintro ⟨c, -, hc⟩
      exact hM.sub c e hc
  rw [hU, Finset.card_biUnion]
  intro c _ c' _ hcc'
  rw [Function.onFun, Finset.disjoint_left]
  intro e he he'
  obtain ⟨c0, -, hu⟩ := hM.part e (hM.sub c e he)
  exact hcc' ((hu c he).trans (hu c' he').symm)

lemma list_hyps (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (hM : IsInducedList G M) :
    (∀ c, M c ⊆ G.edgeFinset) ∧ (∀ e ∈ G.edgeFinset, ∃! c, e ∈ M c) := by
  refine ⟨fun c e he => ?_, fun e he => hM.part e (SimpleGraph.mem_edgeFinset.mp he)⟩
  rw [SimpleGraph.mem_edgeFinset]; exact hM.sub c e he

lemma size_hyps (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    {M : Fin t → Finset (Sym2 V)} (hM : IsInducedList G M) (ht : 0 < t)
    (hV : 0 < Fintype.card V) (hsize : ∀ c, Fintype.card V ≤ 4 * (M c).card) :
    0 < G.edgeFinset.card ∧ t * Fintype.card V ≤ 4 * G.edgeFinset.card := by
  rw [card_edgeFinset_eq_sum G hM]
  refine ⟨?_, ?_⟩
  · have h0 := hsize ⟨0, ht⟩
    have : 0 < (M ⟨0, ht⟩).card := by omega
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun c => (M c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · rw [Finset.mul_sum]
    have := Finset.sum_le_sum (s := (univ : Finset (Fin t))) (fun c _ => hsize c)
    simpa [mul_comm] using this

/-- **Corollary 2, general bound.** If the edges of a graph on `n ≥ 1` vertices are partitioned
into `t` induced matchings, each with at least `n / 4` edges (for instance an `(n/4, t)`-RS
graph), then `t ≤ 2 log₂ n + 2`. -/
theorem cor2_general (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (M : Fin t → Finset (Sym2 V)) (hM : IsInducedList G M) (hV : 0 < Fintype.card V)
    (hsize : ∀ c, Fintype.card V ≤ 4 * (M c).card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card V) + 2 := by
  have hl : 0 ≤ logb 2 (Fintype.card V : ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast hV)
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp only [Nat.cast_zero]; linarith
  obtain ⟨hs, hp⟩ := list_hyps G hM
  obtain ⟨hpos, hsz⟩ := size_hyps G hM ht hV hsize
  have h := headline_general_exact G t M hs hM.matching hM.induced hp hpos hsz
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  rw [logb_mul (by norm_num) hn, logb_self_eq_one (by norm_num)] at h
  linarith

/-- **Corollary 2, bipartite bound.** If the edges of a bipartite graph on `n ≥ 1` vertices are
partitioned into `t` induced matchings, each with at least `n / 4` edges, then `t ≤ 2 log₂ n`. -/
theorem cor2_bipartite (G : SimpleGraph V) [DecidableRel G.Adj] (hcol : G.Colorable 2) (t : ℕ)
    (M : Fin t → Finset (Sym2 V)) (hM : IsInducedList G M) (hV : 0 < Fintype.card V)
    (hsize : ∀ c, Fintype.card V ≤ 4 * (M c).card) :
    (t : ℝ) ≤ 2 * logb 2 (Fintype.card V) := by
  have hl : 0 ≤ logb 2 (Fintype.card V : ℝ) :=
    logb_nonneg (by norm_num) (by exact_mod_cast hV)
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp only [Nat.cast_zero]; linarith
  obtain ⟨hs, hp⟩ := list_hyps G hM
  obtain ⟨hpos, hsz⟩ := size_hyps G hM ht hV hsize
  exact bipartite_graph_exact G hcol t M hs hM.matching hM.induced hp hpos hsz

/-- The numbers `t` for which there is a bipartite `(|V|/4, t)`-RS graph on the vertex set `V`:
a bipartite simple graph on `V` whose edges are partitioned into `t` induced matchings of size
exactly `|V| / 4`. -/
def bipRSNumbers (V : Type*) [Fintype V] : Set ℕ :=
  {t | ∃ (G : SimpleGraph V) (M : Fin t → Finset (Sym2 V)),
    G.Colorable 2 ∧ IsInducedList G M ∧ ∀ c, 4 * (M c).card = Fintype.card V}

/-- The numbers `t` for which there is an `(|V|/4, t)`-RS graph on the vertex set `V`. -/
def rsNumbers (V : Type*) [Fintype V] : Set ℕ :=
  {t | ∃ (G : SimpleGraph V) (M : Fin t → Finset (Sym2 V)),
    IsInducedList G M ∧ ∀ c, 4 * (M c).card = Fintype.card V}

lemma logb_two_pow (k : ℕ) : logb 2 ((2 : ℝ) ^ k) = k := by
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]

lemma card_cube_type (k : ℕ) : Fintype.card (Cube k) = 2 ^ k := by simp

/-- **Corollary 2, equality for bipartite graphs.** For `n = 2^k ≥ 4`, the largest `t` for which a
bipartite `(n/4, t)`-RS graph on `n` vertices exists is `2k = 2 log₂ n`; it is attained by the
hypercube with the `2k` matchings `M_(i,p)`. -/
theorem cor2_bipartite_max {k : ℕ} (hk : 2 ≤ k) : IsGreatest (bipRSNumbers (Cube k)) (2 * k) := by
  constructor
  · have hc : Fintype.card (Fin (2 * k)) = Fintype.card (Fin k × Bool) := by
      simp [mul_comm]
    refine ⟨Q k, (fun c : Fin k × Bool => cubeM k c.1 c.2) ∘ Fintype.equivOfCardEq hc,
      cube_colorable, cube_isList.comp _, fun c => ?_⟩
    rw [card_cube_type]; exact cube_card hk _ _
  · rintro t ⟨G, M, hcol, hM, hsize⟩
    classical
    have h := cor2_bipartite G hcol t M hM (by rw [card_cube_type]; positivity)
      (fun c => (hsize c).ge)
    rw [card_cube_type, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow] at h
    exact_mod_cast h

/-- **Corollary 2, equality in general.** For `n = 2^k` with `k ≥ 2` even (`n` a power of `4`),
the largest `t` for which an `(n/4, t)`-RS graph on `n` vertices exists is
`2k + 2 = 2 log₂ n + 2`; it is attained by the hypercube with the two antipodal matchings added. -/
theorem cor2_general_max {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    IsGreatest (rsNumbers (Cube k)) (2 * k + 2) := by
  constructor
  · have hc : Fintype.card (Fin (2 * k + 2)) = Fintype.card (Option (Fin k) × Bool) := by
      simp; ring
    refine ⟨Qp k, (fun c : Option (Fin k) × Bool =>
      match c.1 with
      | none => antiM k c.2
      | some i => cubeM k i c.2) ∘ Fintype.equivOfCardEq hc,
      (cubePlus_isList hk he).comp _, fun c => ?_⟩
    rw [card_cube_type]; exact cubePlus_card hk he _
  · rintro t ⟨G, M, hM, hsize⟩
    classical
    have h := cor2_general G t M hM (by rw [card_cube_type]; positivity)
      (fun c => (hsize c).ge)
    rw [card_cube_type, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow] at h
    exact_mod_cast h

/-- For even `k ≥ 2`, the graph `Qp k` (the hypercube with the antipodal edges) is not
bipartite. This follows from Theorem 1(a): its `2k + 2` matchings would contradict
`t ≤ 2 log₂ 2^k = 2k`. -/
theorem Qp_not_colorable {k : ℕ} (hk : 2 ≤ k) (he : Even k) : ¬ (Qp k).Colorable 2 := by
  intro hcol
  have hc : Fintype.card (Fin (2 * k + 2)) = Fintype.card (Option (Fin k) × Bool) := by
    simp; ring
  have h := cor2_bipartite (Qp k) hcol (2 * k + 2) _ ((cubePlus_isList hk he).comp
    (Fintype.equivOfCardEq hc)) (by rw [card_cube_type]; positivity)
    (fun c => by rw [card_cube_type]; exact (cubePlus_card hk he _).ge)
  rw [card_cube_type, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow] at h
  have : ((2 * k + 2 : ℕ) : ℝ) ≤ 2 * k := h
  have : 2 * k + 2 ≤ 2 * k := by exact_mod_cast this
  omega

end InducedMatchingCovers

#print axioms InducedMatchingCovers.bipartite_graph_exact
#print axioms InducedMatchingCovers.bipartite_graph_cover_exact
#print axioms InducedMatchingCovers.cor2_general
#print axioms InducedMatchingCovers.cor2_bipartite
#print axioms InducedMatchingCovers.cor2_bipartite_max
#print axioms InducedMatchingCovers.cor2_general_max
#print axioms InducedMatchingCovers.Qp_not_colorable

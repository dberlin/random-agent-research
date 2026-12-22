import Mathlib
import DegreeFour

/-!
# Four 4-regular graphs that are not bipartite (Proposition 35.46)

For `v = 20, 21, 22, 23` the eight printed matchings are given as a list of lists of pairs of
vertices. For each of the four graphs: `2 v` edges, all degrees `4`, a closed walk of length five, so
that the graph is not bipartite, and the statement that the eight matchings are induced and partition
the edges. The connectedness is not checked. The finite statements are checked by `decide +kernel`.
-/

namespace InducedMatchingCovers

open Finset

/-- The matching with the index `c` of a list of lists of pairs. -/
def pairsM {n : ℕ} (L : List (List (Fin n × Fin n))) (c : Fin 8) : Finset (Sym2 (Fin n)) :=
  ((L.getD c []).map fun p => s(p.1, p.2)).toFinset

/-- The set of all edges of the eight matchings. -/
def pairsE {n : ℕ} (L : List (List (Fin n × Fin n))) : Finset (Sym2 (Fin n)) :=
  univ.biUnion (pairsM L)

/-- The graph with these edges. -/
abbrev pairsG {n : ℕ} (L : List (List (Fin n × Fin n))) : SimpleGraph (Fin n) :=
  ofEdges (pairsE L)

/-- The vertices covered by the matching `c`, as a list. -/
def coveredL {n : ℕ} (L : List (List (Fin n × Fin n))) (c : Fin 8) : List (Fin n) :=
  (L.getD c []).flatMap fun p => [p.1, p.2]

lemma mem_pairsM {n : ℕ} {L : List (List (Fin n × Fin n))} {c : Fin 8} {e : Sym2 (Fin n)} :
    e ∈ pairsM L c ↔ ∃ p ∈ L.getD c [], s(p.1, p.2) = e := by
  simp only [pairsM, List.mem_toFinset, List.mem_map]

lemma mem_coveredL {n : ℕ} {L : List (List (Fin n × Fin n))} {c : Fin 8} {e : Sym2 (Fin n)}
    {x : Fin n} (he : e ∈ pairsM L c) (hx : x ∈ e) : x ∈ coveredL L c := by
  obtain ⟨p, hp, rfl⟩ := mem_pairsM.mp he
  rw [coveredL, List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

/-- In a list of pairs without repeated entries, two pairs with a common entry are equal. -/
lemma pair_unique {α : Type*} : ∀ (l : List (α × α)), (l.flatMap fun p => [p.1, p.2]).Nodup →
    ∀ p ∈ l, ∀ q ∈ l, ∀ x, x ∈ [p.1, p.2] → x ∈ [q.1, q.2] → p = q
  | [], _, _, hp, _, _, _, _, _ => absurd hp List.not_mem_nil
  | a :: l, h, p, hp, q, hq, x, hxp, hxq => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.mp hp with hp1 | hp1 <;> rcases List.mem_cons.mp hq with hq1 | hq1
    · rw [hp1, hq1]
    · subst hp1
      exact absurd rfl (h3 x hxp x (List.mem_flatMap.mpr ⟨q, hq1, hxq⟩))
    · subst hq1
      exact absurd rfl (h3 x hxq x (List.mem_flatMap.mpr ⟨p, hp1, hxp⟩))
    · exact pair_unique l h2 p hp1 q hq1 x hxp hxq

/-- Two finite conditions: no matching covers a vertex twice, and the matching `c'` is the only one
that covers both ends of one of its edges. They imply that the matchings are induced and partition
the edges. -/
theorem isInducedList_pairs {n : ℕ} (L : List (List (Fin n × Fin n)))
    (h1 : ∀ c, (coveredL L c).Nodup)
    (h2 : ∀ c', ∀ p ∈ L.getD (c' : Fin 8) [], ∀ c, p.1 ∈ coveredL L c → p.2 ∈ coveredL L c →
      c = c')
    (hd : ∀ e ∈ pairsE L, ¬ e.IsDiag) : IsInducedList (pairsG L) (pairsM L) := by
  have key : ∀ c c' u w, s(u, w) ∈ pairsM L c' → u ∈ coveredL L c → w ∈ coveredL L c → c = c' := by
    intro c c' u w h hu hw
    obtain ⟨p, hp, he⟩ := mem_pairsM.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 c' p hp c hu hw
    · exact h2 c' p hp c hw hu
  refine isInducedList_ofEdges hd ?_ ?_ ?_ ?_
  · intro c e he
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, he⟩
  · intro c e he f hf x hxe hxf
    obtain ⟨p, hp, rfl⟩ := mem_pairsM.mp he
    obtain ⟨q, hq, rfl⟩ := mem_pairsM.mp hf
    rw [pair_unique _ (h1 c) p hp q hq x (by simpa using hxe) (by simpa using hxf)]
  · rintro c u w h ⟨e, he, hu⟩ ⟨f, hf, hw⟩
    obtain ⟨c', _, h'⟩ := Finset.mem_biUnion.mp h
    rw [key c c' u w h' (mem_coveredL he hu) (mem_coveredL hf hw)]
    exact h'
  · intro e he
    obtain ⟨c', _, h'⟩ := Finset.mem_biUnion.mp he
    refine Finset.card_eq_one.mpr ⟨c', ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hc => ?_, fun hc => hc ▸ h'⟩
    induction e with
    | _ u w =>
      exact key c c' u w h' (mem_coveredL hc (Sym2.mem_mk_left u w))
        (mem_coveredL hc (Sym2.mem_mk_right u w))

/-! ## Order 20 -/

/-- The eight matchings of the graph with `20` vertices. -/
def quartic20 : List (List (Fin 20 × Fin 20)) :=
  [[(0, 9), (1, 5), (2, 6), (3, 7), (4, 8)],
   [(0, 15), (1, 12), (2, 14), (3, 10), (11, 13)],
   [(0, 18), (4, 17), (5, 11), (6, 10), (12, 16)],
   [(0, 19), (1, 17), (2, 16), (7, 11), (8, 10)],
   [(3, 18), (4, 15), (5, 14), (6, 13), (9, 12)],
   [(1, 18), (4, 19), (7, 14), (9, 10), (13, 16)],
   [(2, 18), (5, 19), (7, 15), (8, 12), (13, 17)],
   [(3, 17), (6, 19), (8, 14), (9, 11), (15, 16)]]

lemma quartic20_not_diag : ∀ e ∈ pairsE quartic20, ¬ e.IsDiag := by decide +kernel

theorem quartic20_card_edges : (pairsE quartic20).card = 40 := by decide +kernel

theorem quartic20_degree (p : Fin 20) : (pairsG quartic20).degree p = 4 := by
  revert p; decide +kernel

theorem quartic20_not_colorable : ¬ (pairsG quartic20).Colorable 2 :=
  not_colorable_of_five (a := 0) (b := 9) (c := 10) (d := 3) (e := 18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The eight matchings are induced and partition the edges. -/
theorem quartic20_isList : IsInducedList (pairsG quartic20) (pairsM quartic20) :=
  isInducedList_pairs _ (by decide +kernel) (by decide +kernel) quartic20_not_diag

/-! ## Order 21 -/

/-- The eight matchings of the graph with `21` vertices. -/
def quartic21 : List (List (Fin 21 × Fin 21)) :=
  [[(0, 9), (1, 7), (2, 8), (3, 5), (4, 6)],
   [(0, 14), (1, 13), (2, 11), (3, 10), (4, 12)],
   [(0, 19), (1, 17), (5, 16), (10, 18), (11, 15)],
   [(0, 20), (6, 10), (7, 16), (8, 15), (12, 17)],
   [(2, 20), (3, 17), (4, 18), (9, 15), (13, 16)],
   [(2, 19), (5, 12), (6, 13), (7, 18), (14, 15)],
   [(1, 20), (3, 19), (6, 11), (8, 18), (9, 12), (14, 16)],
   [(4, 19), (5, 20), (7, 11), (8, 13), (9, 10), (14, 17)]]

lemma quartic21_not_diag : ∀ e ∈ pairsE quartic21, ¬ e.IsDiag := by decide +kernel

theorem quartic21_card_edges : (pairsE quartic21).card = 42 := by decide +kernel

theorem quartic21_degree (p : Fin 21) : (pairsG quartic21).degree p = 4 := by
  revert p; decide +kernel

theorem quartic21_not_colorable : ¬ (pairsG quartic21).Colorable 2 :=
  not_colorable_of_five (a := 0) (b := 9) (c := 10) (d := 3) (e := 19)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The eight matchings are induced and partition the edges. -/
theorem quartic21_isList : IsInducedList (pairsG quartic21) (pairsM quartic21) :=
  isInducedList_pairs _ (by decide +kernel) (by decide +kernel) quartic21_not_diag

/-! ## Order 22 -/

/-- The eight matchings of the graph with `22` vertices. -/
def quartic22 : List (List (Fin 22 × Fin 22)) :=
  [[(0, 9), (1, 8), (2, 7), (3, 6), (4, 5)],
   [(0, 14), (1, 13), (2, 12), (3, 11), (4, 10)],
   [(0, 19), (1, 18), (10, 17), (11, 16), (12, 15)],
   [(0, 21), (1, 20), (5, 17), (6, 16), (7, 15)],
   [(2, 18), (5, 14), (6, 13), (8, 15), (10, 21), (11, 20)],
   [(2, 19), (3, 21), (4, 20), (9, 15), (13, 17), (14, 16)],
   [(3, 18), (5, 19), (7, 13), (8, 16), (9, 10), (12, 20)],
   [(4, 18), (6, 19), (7, 14), (8, 17), (9, 11), (12, 21)]]

lemma quartic22_not_diag : ∀ e ∈ pairsE quartic22, ¬ e.IsDiag := by decide +kernel

theorem quartic22_card_edges : (pairsE quartic22).card = 44 := by decide +kernel

theorem quartic22_degree (p : Fin 22) : (pairsG quartic22).degree p = 4 := by
  revert p; decide +kernel

theorem quartic22_not_colorable : ¬ (pairsG quartic22).Colorable 2 :=
  not_colorable_of_five (a := 0) (b := 9) (c := 11) (d := 3) (e := 21)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The eight matchings are induced and partition the edges. -/
theorem quartic22_isList : IsInducedList (pairsG quartic22) (pairsM quartic22) :=
  isInducedList_pairs _ (by decide +kernel) (by decide +kernel) quartic22_not_diag

/-! ## Order 23 -/

/-- The eight matchings of the graph with `23` vertices. -/
def quartic23 : List (List (Fin 23 × Fin 23)) :=
  [[(0, 9), (1, 6), (2, 5), (3, 8), (4, 7)],
   [(0, 15), (1, 16), (2, 12), (10, 14), (11, 13)],
   [(0, 21), (3, 11), (4, 20), (5, 19), (6, 17), (10, 18)],
   [(0, 22), (1, 20), (3, 14), (7, 17), (12, 19), (13, 18)],
   [(4, 22), (5, 15), (8, 10), (9, 12), (13, 21), (16, 17)],
   [(1, 21), (2, 17), (4, 14), (8, 19), (9, 11), (15, 18)],
   [(5, 14), (6, 12), (7, 21), (8, 20), (11, 22), (16, 18)],
   [(2, 22), (3, 15), (6, 13), (7, 10), (9, 20), (16, 19)]]

lemma quartic23_not_diag : ∀ e ∈ pairsE quartic23, ¬ e.IsDiag := by decide +kernel

theorem quartic23_card_edges : (pairsE quartic23).card = 46 := by decide +kernel

theorem quartic23_degree (p : Fin 23) : (pairsG quartic23).degree p = 4 := by
  revert p; decide +kernel

theorem quartic23_not_colorable : ¬ (pairsG quartic23).Colorable 2 :=
  not_colorable_of_five (a := 0) (b := 9) (c := 11) (d := 3) (e := 15)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The eight matchings are induced and partition the edges. -/
theorem quartic23_isList : IsInducedList (pairsG quartic23) (pairsM quartic23) :=
  isInducedList_pairs _ (by decide +kernel) (by decide +kernel) quartic23_not_diag

end InducedMatchingCovers

#print axioms InducedMatchingCovers.quartic20_card_edges
#print axioms InducedMatchingCovers.quartic20_degree
#print axioms InducedMatchingCovers.quartic20_not_colorable
#print axioms InducedMatchingCovers.quartic20_isList
#print axioms InducedMatchingCovers.quartic21_card_edges
#print axioms InducedMatchingCovers.quartic21_degree
#print axioms InducedMatchingCovers.quartic21_not_colorable
#print axioms InducedMatchingCovers.quartic21_isList
#print axioms InducedMatchingCovers.quartic22_card_edges
#print axioms InducedMatchingCovers.quartic22_degree
#print axioms InducedMatchingCovers.quartic22_not_colorable
#print axioms InducedMatchingCovers.quartic22_isList
#print axioms InducedMatchingCovers.quartic23_card_edges
#print axioms InducedMatchingCovers.quartic23_degree
#print axioms InducedMatchingCovers.quartic23_not_colorable
#print axioms InducedMatchingCovers.quartic23_isList

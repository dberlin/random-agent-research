import Mathlib

/-!
# Definitions and the combinatorial core

A bipartite graph with sides `α` and `β` is a finite set `E : Finset (α × β)` of edges. A family
`M : Fin t → Finset (α × β)` is an *induced matching partition* of `E` (`IsInducedPartition`) if
every `M c` is a set of edges of `E` that is a matching and is induced (an edge of `E` between two
vertices covered by `M c` belongs to `M c`), and every edge of `E` lies in exactly one `M c`.
Empty classes are allowed.

The vertices are `α ⊕ β`. The code of a vertex has one bit per class `c`: for a left vertex the
bit is `1` iff the vertex is covered by `M c`; for a right vertex it is `1` iff the vertex is
*not* covered by `M c`. `K y` is the number of ones in the code of `y`, and for an edge
`e = (u, w)` we put `xe e = K u - K w`.

* `card_ten`: an edge has exactly one coordinate where its codes read `(1, 0)`, its own class.
* `nsplit_eq`: the number of coordinates where the codes of the endpoints differ is `2 - xe e`;
  in particular `xe e ≤ 1` (`xe_le_one`). This is where inducedness is used.
* `sum_xe_nonneg`: if `t · v ≤ 4 |E|` then `∑ₑ xe e ≥ 0` (Cauchy–Schwarz on the degrees).
-/

namespace InducedMatchingCovers

open Finset

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `M` partitions the edge set `E` of a bipartite graph into `t` induced matchings. -/
structure IsInducedPartition (E : Finset (α × β)) {t : ℕ} (M : Fin t → Finset (α × β)) :
    Prop where
  /-- every class consists of edges of the graph -/
  sub : ∀ c, M c ⊆ E
  /-- two edges of one class sharing a vertex are equal -/
  matching : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f
  /-- an edge between two vertices covered by a class belongs to that class -/
  induced : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c
  /-- every edge lies in exactly one class -/
  part : ∀ e ∈ E, ∃! c, e ∈ M c

open Classical in
/-- Code bits: `bit M y c`. -/
noncomputable def bit {t : ℕ} (M : Fin t → Finset (α × β)) : α ⊕ β → Fin t → Bool
  | .inl u, c => decide (∃ e ∈ M c, e.1 = u)
  | .inr w, c => !decide (∃ e ∈ M c, e.2 = w)

/-- Number of ones in the code. -/
noncomputable def K {t : ℕ} (M : Fin t → Finset (α × β)) (y : α ⊕ β) : ℕ :=
  (univ.filter (fun c => bit M y c = true)).card

/-- `xe e = K (left end) - K (right end)`. -/
noncomputable def xe {t : ℕ} (M : Fin t → Finset (α × β)) (e : α × β) : ℤ :=
  (K M (.inl e.1) : ℤ) - K M (.inr e.2)

/-- Number of coordinates where the codes of the endpoints of `e` differ. -/
noncomputable def nsplit {t : ℕ} (M : Fin t → Finset (α × β)) (e : α × β) : ℕ :=
  (univ.filter (fun c => bit M (.inl e.1) c ≠ bit M (.inr e.2) c)).card

variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

lemma bit_inl_true {u : α} {c : Fin t} : bit M (.inl u) c = true ↔ ∃ e ∈ M c, e.1 = u := by
  classical
  simp [bit]

lemma bit_inr_false {w : β} {c : Fin t} : bit M (.inr w) c = false ↔ ∃ e ∈ M c, e.2 = w := by
  classical
  simp [bit]

/-- The codes of an edge read `(1, 0)` exactly at its own class. -/
lemma ten_iff (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) (c : Fin t) :
    (bit M (.inl e.1) c = true ∧ bit M (.inr e.2) c = false) ↔ e ∈ M c := by
  rw [bit_inl_true, bit_inr_false]
  constructor
  · rintro ⟨⟨e', he', h1⟩, ⟨f', hf', h2⟩⟩
    have := hP.induced c e' he' f' hf' (by rw [h1, h2]; exact he)
    rwa [h1, h2] at this
  · intro h
    exact ⟨⟨e, h, rfl⟩, ⟨e, h, rfl⟩⟩

lemma card_ten (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) :
    (univ.filter (fun c => bit M (.inl e.1) c = true ∧ bit M (.inr e.2) c = false)).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨c, hc, huniq⟩ := hP.part e he
  refine ⟨c, ?_⟩
  ext c'
  rw [Finset.mem_filter, ten_iff hP he, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩; exact huniq c' h
  · rintro rfl; exact ⟨Finset.mem_univ _, hc⟩

/-- Counting identity for two bit vectors. -/
lemma count_identity (p q : Fin t → Bool) :
    ((univ.filter (fun c => p c ≠ q c)).card : ℤ) + (univ.filter (fun c => p c = true)).card
      - (univ.filter (fun c => q c = true)).card
      = 2 * (univ.filter (fun c => p c = true ∧ q c = false)).card := by
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  cases p c <;> cases q c <;> simp

/-- The number of differing coordinates of an edge is `2 - xe e`. -/
theorem nsplit_eq (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) :
    (nsplit M e : ℤ) = 2 - xe M e := by
  have h := count_identity (bit M (.inl e.1)) (bit M (.inr e.2))
  rw [card_ten hP he] at h
  simp only [Nat.cast_one] at h
  unfold nsplit xe K
  linarith

theorem xe_le_one (hP : IsInducedPartition E M) {e : α × β} (he : e ∈ E) : xe M e ≤ 1 := by
  have h1 := nsplit_eq hP he
  have h2 : 1 ≤ nsplit M e := by
    rw [← card_ten hP he]
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    rw [hc.2.1, hc.2.2]; simp
  have : (1 : ℤ) ≤ nsplit M e := by exact_mod_cast h2
  linarith

/-! ## Degrees -/

open Classical in
/-- Number of classes covering a left vertex. -/
noncomputable def dL (M : Fin t → Finset (α × β)) (u : α) : ℕ :=
  (univ.filter (fun c => ∃ e ∈ M c, e.1 = u)).card

open Classical in
/-- Number of classes covering a right vertex. -/
noncomputable def dR (M : Fin t → Finset (α × β)) (w : β) : ℕ :=
  (univ.filter (fun c => ∃ e ∈ M c, e.2 = w)).card

lemma K_inl (u : α) : K M (.inl u) = dL M u := by
  classical
  unfold K dL
  congr 1

lemma K_inr (w : β) : (K M (.inr w) : ℤ) = t - dR M w := by
  classical
  unfold K dR
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    (fun c => ∃ e ∈ M c, e.2 = w)
  have h2 : (univ.filter (fun c => bit M (.inr w) c = true)) =
      univ.filter (fun c => ¬ ∃ e ∈ M c, e.2 = w) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← bit_inr_false]
    simp
  rw [h2]
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

lemma xe_eq (e : α × β) : xe M e = (dL M e.1 : ℤ) + dR M e.2 - t := by
  unfold xe
  rw [K_inl, K_inr]
  ring

lemma mem_class_unique (hP : IsInducedPartition E M) {e : α × β} {c c' : Fin t}
    (h : e ∈ M c) (h' : e ∈ M c') : c = c' := by
  obtain ⟨c0, -, hu⟩ := hP.part e (hP.sub c h)
  rw [hu c h, hu c' h']

/-- The degree of a left vertex equals the number of classes covering it. -/
lemma deg_left (hP : IsInducedPartition E M) (u : α) :
    (E.filter (fun e => e.1 = u)).card = dL M u := by
  classical
  have hE : E.filter (fun e => e.1 = u) = univ.biUnion (fun c => (M c).filter (fun e => e.1 = u)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨c, hc, -⟩ := hP.part e he
      exact ⟨c, hc, h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨hP.sub c hc, h⟩
  rw [hE, Finset.card_biUnion]
  · unfold dL
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs with h
    · obtain ⟨e, he, heu⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hfu⟩
        exact hP.matching c f hf e he (Or.inl (hfu.trans heu.symm))
      · rintro rfl; exact ⟨he, heu⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he heu
      exact h ⟨e, he, heu⟩
  · intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter] at he he'
    exact hcc' (mem_class_unique hP he.1 he'.1)

/-- The degree of a right vertex equals the number of classes covering it. -/
lemma deg_right (hP : IsInducedPartition E M) (w : β) :
    (E.filter (fun e => e.2 = w)).card = dR M w := by
  classical
  have hE : E.filter (fun e => e.2 = w) = univ.biUnion (fun c => (M c).filter (fun e => e.2 = w)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨c, hc, -⟩ := hP.part e he
      exact ⟨c, hc, h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨hP.sub c hc, h⟩
  rw [hE, Finset.card_biUnion]
  · unfold dR
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs with h
    · obtain ⟨e, he, hew⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hfw⟩
        exact hP.matching c f hf e he (Or.inr (hfw.trans hew.symm))
      · rintro rfl; exact ⟨he, hew⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hew
      exact h ⟨e, he, hew⟩
  · intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter] at he he'
    exact hcc' (mem_class_unique hP he.1 he'.1)

/-- `∑ₑ dL (left end) = ∑ᵤ dL u ^ 2`. -/
lemma sum_dL_edges (hP : IsInducedPartition E M) :
    ∑ e ∈ E, (dL M e.1 : ℝ) = ∑ u : α, (dL M u : ℝ) ^ 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := univ) (g := fun e => e.1)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.sum_const, deg_left hP u, nsmul_eq_mul]
  ring

lemma sum_dR_edges (hP : IsInducedPartition E M) :
    ∑ e ∈ E, (dR M e.2 : ℝ) = ∑ w : β, (dR M w : ℝ) ^ 2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := univ) (g := fun e => e.2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.sum_const, deg_right hP w, nsmul_eq_mul]
  ring

lemma sum_dL (hP : IsInducedPartition E M) : ∑ u : α, (dL M u : ℝ) = E.card := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun e => e.1)
    (fun _ _ => Finset.mem_univ _)
  rw [this]
  push_cast
  exact Finset.sum_congr rfl (fun u _ => by rw [deg_left hP u])

lemma sum_dR (hP : IsInducedPartition E M) : ∑ w : β, (dR M w : ℝ) = E.card := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun e => e.2)
    (fun _ _ => Finset.mem_univ _)
  rw [this]
  push_cast
  exact Finset.sum_congr rfl (fun w _ => by rw [deg_right hP w])

/-- If `t · v ≤ 4 |E|`, then `∑ₑ xe e ≥ 0`. -/
theorem sum_xe_nonneg (hP : IsInducedPartition E M)
    (hsize : t * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    0 ≤ ∑ e ∈ E, (xe M e : ℝ) := by
  set D : α ⊕ β → ℝ := fun y => Sum.elim (fun u => (dL M u : ℝ)) (fun w => (dR M w : ℝ)) y
  have hsumD : ∑ y, D y = 2 * E.card := by
    rw [Fintype.sum_sum_type]
    simp only [D, Sum.elim_inl, Sum.elim_inr]
    rw [sum_dL hP, sum_dR hP]; ring
  have hsumD2 : ∑ y, D y ^ 2 = ∑ e ∈ E, ((dL M e.1 : ℝ) + dR M e.2) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib, sum_dL_edges hP, sum_dR_edges hP]
    simp only [D, Sum.elim_inl, Sum.elim_inr]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (α ⊕ β))) (f := D)
  rw [hsumD, hsumD2, Finset.card_univ, Fintype.card_sum] at hcs
  have hx : ∑ e ∈ E, (xe M e : ℝ) = ∑ e ∈ E, ((dL M e.1 : ℝ) + dR M e.2) - E.card * t := by
    have : ∀ e ∈ E, (xe M e : ℝ) = ((dL M e.1 : ℝ) + dR M e.2) - t := fun e _ => by
      rw [xe_eq e]; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hx]
  set v : ℝ := ((Fintype.card α + Fintype.card β : ℕ) : ℝ)
  set m : ℝ := (E.card : ℝ)
  set Q := ∑ e ∈ E, ((dL M e.1 : ℝ) + dR M e.2)
  have hs : (t : ℝ) * v ≤ 4 * m := by
    simp only [v, m]; exact_mod_cast hsize
  have hm : 0 ≤ m := by positivity
  have hv : 0 ≤ v := by positivity
  rcases hv.lt_or_eq with hvpos | hv0
  · -- v Q ≥ 4 m² ≥ v m t
    have h1 : (2 * m) ^ 2 ≤ v * Q := by simpa [v] using hcs
    have h2 : v * (m * t) ≤ v * Q := by nlinarith
    have : m * t ≤ Q := le_of_mul_le_mul_left h2 hvpos
    linarith
  · -- no vertices, so no edges
    have hα : Fintype.card α = 0 := by
      have : ((Fintype.card α + Fintype.card β : ℕ) : ℝ) = 0 := hv0.symm
      have : Fintype.card α + Fintype.card β = 0 := by exact_mod_cast this
      omega
    have hE : E = ∅ := by
      rw [Fintype.card_eq_zero_iff] at hα
      exact Finset.eq_empty_of_forall_notMem (fun e _ => hα.false e.1)
    simp [Q, m, hE]

end InducedMatchingCovers

import Mathlib
import Basic
import Induction
import Swap
import Exact
import Cover

/-!
# Regular covers: local structure and small degrees (Sections 9 and 10)

`E` is the edge set of a bipartite graph with sides `α`, `β`, and `M` is a list of `2 k ℓ`
induced matchings covering every edge exactly `ℓ` times. `cov M y` is the set of indices whose
matching covers the vertex `y`, and `cls M e` the set of indices whose matching contains `e`.

* `card_cov`: `|cov y| = ℓ · deg y`; `cov_inter_cov`, `card_cls`: the two ends of an edge `e` are
  covered together exactly at the `ℓ` indices of `cls e`; `card_missed`: if both ends have degree
  `k`, exactly `ℓ` indices cover neither end; `cls_disjoint`: the sets `cls` of two edges sharing
  a vertex are disjoint.
* `codeg_left`, `codeg_right`: in a `k`-regular graph two vertices of one side have at most two
  common neighbours; `square_cls`: in a four-cycle, the indices containing an edge are the indices
  missing both ends of the opposite edge.
* `subset_bound`: `2 |F(U)| ≤ |U| log₂ |U|` for every vertex set `U` of a `k`-regular graph;
  `min_degree_order`: a nonempty `U` in which every vertex has at least `d` neighbours has at least
  `2^d` elements.
* `no_five_rows`: no five vertices of one side have each at least three neighbours among the same
  five vertices of the other side.
* `regular_second_order`: for `2 ≤ k ≤ 4`, a `k`-regular graph with such a list has exactly `2^k`
  or at least `3 · 2^(k-1)` vertices.
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

open Classical in
/-- The indices whose matching covers the vertex. -/
noncomputable def cov {r : ℕ} (M : Fin r → Finset (α × β)) : α ⊕ β → Finset (Fin r)
  | .inl u => univ.filter (fun c => ∃ e ∈ M c, e.1 = u)
  | .inr w => univ.filter (fun c => ∃ e ∈ M c, e.2 = w)

/-- The indices whose matching contains the edge. -/
def cls {r : ℕ} (M : Fin r → Finset (α × β)) (e : α × β) : Finset (Fin r) :=
  univ.filter (fun c => e ∈ M c)

variable {E : Finset (α × β)} {r ℓ k : ℕ} {M : Fin r → Finset (α × β)}

lemma mem_cov_inl {u : α} {c : Fin r} : c ∈ cov M (.inl u) ↔ ∃ e ∈ M c, e.1 = u := by
  simp [cov]

lemma mem_cov_inr {w : β} {c : Fin r} : c ∈ cov M (.inr w) ↔ ∃ e ∈ M c, e.2 = w := by
  simp [cov]

lemma mem_cls {e : α × β} {c : Fin r} : c ∈ cls M e ↔ e ∈ M c := by simp [cls]

/-- Every vertex is covered at `ℓ · deg` indices. -/
theorem card_cov (hC : IsInducedCover E ℓ M) (y : α ⊕ β) :
    (cov M y).card = ℓ * hdeg E y := by
  rcases y with u | w
  · exact dL_cov hC u
  · exact dR_cov hC w

theorem card_cls (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) : (cls M e).card = ℓ :=
  hC.cover e he

/-- The two ends of an edge are covered together exactly by the matchings containing it. -/
theorem cov_inter_cov (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) :
    cov M (.inl e.1) ∩ cov M (.inr e.2) = cls M e := by
  ext c
  rw [Finset.mem_inter, mem_cov_inl, mem_cov_inr, mem_cls]
  constructor
  · rintro ⟨⟨f, hf, h1⟩, ⟨g, hg, h2⟩⟩
    have := hC.induced c f hf g hg (by rw [h1, h2]; exact he)
    rwa [h1, h2] at this
  · intro h
    exact ⟨⟨e, h, rfl⟩, ⟨e, h, rfl⟩⟩

/-- If both ends of an edge have degree `k` and `r = 2 k ℓ`, exactly `ℓ` indices cover neither. -/
theorem card_missed (hC : IsInducedCover E ℓ M) (hr : r = 2 * k * ℓ) {e : α × β} (he : e ∈ E)
    (h1 : hdeg E (.inl e.1) = k) (h2 : hdeg E (.inr e.2) = k) :
    ((cov M (.inl e.1) ∪ cov M (.inr e.2))ᶜ).card = ℓ := by
  have hi := Finset.card_union_add_card_inter (cov M (.inl e.1)) (cov M (.inr e.2))
  rw [cov_inter_cov hC he, card_cls hC he, card_cov hC, card_cov hC, h1, h2] at hi
  rw [Finset.card_compl, Fintype.card_fin]
  have : r = ℓ * k + ℓ * k := by rw [hr]; ring
  omega

/-- The index sets of two different edges sharing a vertex are disjoint. -/
theorem cls_disjoint (hC : IsInducedCover E ℓ M) {e f : α × β} (hne : e ≠ f)
    (h : e.1 = f.1 ∨ e.2 = f.2) : Disjoint (cls M e) (cls M f) := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  exact hne (hC.matching c e (mem_cls.mp hc) f (mem_cls.mp hc') h)

/-! ## Exchanging the sides -/

/-- The graph with its sides exchanged. -/
def swE (E : Finset (α × β)) : Finset (β × α) := E.image Prod.swap

lemma mem_swE {E : Finset (α × β)} {p : β × α} : p ∈ swE E ↔ (p.2, p.1) ∈ E := by
  unfold swE
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact hq
  · intro h; exact ⟨_, h, rfl⟩

lemma IsInducedCover.swap (hC : IsInducedCover E ℓ M) :
    IsInducedCover (swE E) ℓ (fun c => swE (M c)) where
  sub c p hp := mem_swE.mpr (hC.sub c (mem_swE.mp hp))
  matching c p hp q hq h := by
    have := hC.matching c _ (mem_swE.mp hp) _ (mem_swE.mp hq) h.symm
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
  induced c p hp q hq h :=
    mem_swE.mpr (hC.induced c _ (mem_swE.mp hq) _ (mem_swE.mp hp) (mem_swE.mp h))
  cover p hp := by
    rw [← hC.cover _ (mem_swE.mp hp)]
    congr 1
    ext c
    simp [mem_swE]

lemma hdeg_swE_inl (E : Finset (α × β)) (b : β) : hdeg (swE E) (.inl b) = hdeg E (.inr b) := by
  rw [hdeg_inl, hdeg_inr]
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_swE.mp hp.1, hp.2⟩
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_swE.mpr hp.1, hp.2⟩
  · intro p _; rfl
  · intro p _; rfl

lemma hdeg_swE_inr (E : Finset (α × β)) (a : α) : hdeg (swE E) (.inr a) = hdeg E (.inl a) := by
  rw [hdeg_inl, hdeg_inr]
  refine Finset.card_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_swE.mp hp.1, hp.2⟩
  · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨mem_swE.mpr hp.1, hp.2⟩
  · intro p _; rfl
  · intro p _; rfl

/-! ## Common neighbours and four-cycles -/

/-- An index containing `(u, w)` does not cover another neighbour of `w`. -/
lemma notMem_cov_of_cls (hC : IsInducedCover E ℓ M) {u u' : α} {w : β} (hne : u ≠ u')
    (h' : (u', w) ∈ E) {c : Fin r} (hc : c ∈ cls M (u, w)) : c ∉ cov M (.inl u') := by
  intro hcu
  have hw : c ∈ cov M (.inr w) := mem_cov_inr.mpr ⟨_, mem_cls.mp hc, rfl⟩
  have : c ∈ cls M (u', w) := by
    rw [← cov_inter_cov hC h']; exact Finset.mem_inter.mpr ⟨hcu, hw⟩
  exact Finset.disjoint_left.mp
    (cls_disjoint hC (e := (u, w)) (f := (u', w)) (fun h => hne (congrArg Prod.fst h))
      (Or.inr rfl)) hc this

/-- **Common neighbours.** If all degrees are `k` and `r = 2 k ℓ`, `ℓ ≥ 1`, two vertices of the
left side have at most two common neighbours. -/
theorem codeg_left (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) {u u' : α} (hne : u ≠ u') :
    (univ.filter (fun w => (u, w) ∈ E ∧ (u', w) ∈ E)).card ≤ 2 := by
  set S := univ.filter (fun w => (u, w) ∈ E ∧ (u', w) ∈ E) with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · rw [h0]; simp
  have hw' := (Finset.mem_filter.mp hw).2
  -- lower bound for `|cov u \ cov u'|`
  have hlow : S.card * ℓ ≤ (cov M (.inl u) \ cov M (.inl u')).card := by
    have hdisj : (S : Set β).PairwiseDisjoint (fun w => cls M (u, w)) := by
      intro a _ b _ hab
      exact cls_disjoint hC (fun h => hab (congrArg Prod.snd h)) (Or.inl rfl)
    rw [← Finset.sum_const_nat (s := S) (m := ℓ) (f := fun w => (cls M (u, w)).card)
      (fun x hx => card_cls hC (Finset.mem_filter.mp hx).2.1), ← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_sdiff.mpr ⟨mem_cov_inl.mpr ⟨_, mem_cls.mp hcx, rfl⟩,
      notMem_cov_of_cls hC hne (Finset.mem_filter.mp hx).2.2 hcx⟩
  -- upper bound through the common neighbour `w`
  have hup : (cov M (.inl u) \ cov M (.inl u')).card ≤ 2 * ℓ := by
    have h1 : cov M (.inl u) \ cov M (.inl u') ⊆
        cls M (u, w) ∪ (cov M (.inl u') ∪ cov M (.inr w))ᶜ := by
      intro c hc
      obtain ⟨hcu, hcu'⟩ := Finset.mem_sdiff.mp hc
      by_cases hcw : c ∈ cov M (.inr w)
      · refine Finset.mem_union_left _ ?_
        rw [← cov_inter_cov hC hw'.1]; exact Finset.mem_inter.mpr ⟨hcu, hcw⟩
      · refine Finset.mem_union_right _ ?_
        rw [Finset.mem_compl, Finset.mem_union]; tauto
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := card_missed hC hr hw'.2 (hreg _) (hreg _)
    simp only at h3
    rw [card_cls hC hw'.1, h3] at h2
    omega
  have := hlow.trans hup
  exact Nat.le_of_mul_le_mul_right this hℓ

/-- The same for the right side. -/
theorem codeg_right (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) {w w' : β} (hne : w ≠ w') :
    (univ.filter (fun u => (u, w) ∈ E ∧ (u, w') ∈ E)).card ≤ 2 := by
  have h := codeg_left hC.swap hℓ hr (fun y => by
    rcases y with b | a
    · rw [hdeg_swE_inl]; exact hreg _
    · rw [hdeg_swE_inr]; exact hreg _) hne
  simpa only [mem_swE] using h

/-- **Four-cycles.** In a four-cycle `u w u' w'` the matchings containing the edge `u w` are those
covering neither end of the opposite edge `u' w'`. -/
theorem square_cls (hC : IsInducedCover E ℓ M) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) {u u' : α} {w w' : β} (hu : u ≠ u') (hw : w ≠ w')
    (h1 : (u, w) ∈ E) (h2 : (u', w) ∈ E) (h3 : (u, w') ∈ E) (h4 : (u', w') ∈ E) :
    cls M (u, w) = (cov M (.inl u') ∪ cov M (.inr w'))ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rw [Finset.mem_compl, Finset.mem_union]
    rintro (h | h)
    · exact notMem_cov_of_cls hC hu h2 hc h
    · have hcu : c ∈ cov M (.inl u) := mem_cov_inl.mpr ⟨_, mem_cls.mp hc, rfl⟩
      have : c ∈ cls M (u, w') := by
        rw [← cov_inter_cov hC h3]; exact Finset.mem_inter.mpr ⟨hcu, h⟩
      exact Finset.disjoint_left.mp
        (cls_disjoint hC (e := (u, w)) (f := (u, w')) (fun h => hw (congrArg Prod.snd h))
          (Or.inl rfl)) hc this
  · rw [card_cls hC h1]
    exact (card_missed hC hr h4 (hreg _) (hreg _)).le

/-! ## The subset bound -/

/-- **The subset bound for regular graphs**: `2 |F(U)| ≤ |U| log₂ |U|`. -/
theorem subset_bound (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) (U : Finset (α ⊕ β)) :
    2 * ((restrict U E).card : ℝ) ≤ U.card * logb 2 (U.card : ℝ) := by
  have h := RT_le hC hℓ hr U
  have hx : ∀ e, xT E (2 * k) e = 0 := by
    intro e; unfold xT; rw [hreg, hreg]; push_cast; ring
  have hp : ∀ y, ppT E (2 * k) y = 0 := by
    intro y; unfold ppT; rw [hreg]; push_cast; simp
  unfold RT at h
  simp only [hx, hp, Int.cast_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    sub_zero] at h
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have : restrict (∅ : Finset (α ⊕ β)) E = ∅ := by
      unfold restrict; simp
    rw [this]; simp
  have hK0 : 0 < nCodes M U := by
    obtain ⟨y, hy⟩ := hU
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
  have hK : nCodes M U ≤ U.card := Finset.card_image_le
  have hlog : logb 2 (nCodes M U : ℝ) ≤ logb 2 (U.card : ℝ) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK0) (by exact_mod_cast hK)
  have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 3 * U.card by positivity)
  linarith

lemma sum_hdeg_univ (F : Finset (α × β)) : ∑ y : α ⊕ β, (hdeg F y : ℝ) = 2 * F.card := by
  rw [Fintype.sum_sum_type, sum_hdeg_inl, sum_hdeg_inr]; ring

/-- **Order of a set of minimum degree `d`.** If `U` is not empty and every vertex of `U` has at
least `d` neighbours in `U`, then `|U| ≥ 2^d`. -/
theorem min_degree_order (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) {U : Finset (α ⊕ β)} (hU : U.Nonempty) {d : ℕ}
    (hd : ∀ y ∈ U, d ≤ hdeg (restrict U E) y) : 2 ^ d ≤ U.card := by
  have h1 := subset_bound hC hℓ hr hreg U
  have h2 : (U.card : ℝ) * d ≤ 2 * (restrict U E).card := by
    rw [← sum_hdeg_univ]
    calc (U.card : ℝ) * d = ∑ _y ∈ U, (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ U, (hdeg (restrict U E) y : ℝ) :=
          Finset.sum_le_sum (fun y hy => by exact_mod_cast hd y hy)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
  have hpos : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr hU
  have h3 : (d : ℝ) ≤ logb 2 (U.card : ℝ) := le_of_mul_le_mul_left (h2.trans h1) hpos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast] at h3
  exact_mod_cast h3

/-! ## The second order for `2 ≤ k ≤ 4` -/

/-- The two sides of a regular graph of positive degree have the same size. -/
lemma card_sides_eq (hk : 0 < k) (hreg : ∀ y, hdeg E y = k) :
    Fintype.card α * k = E.card ∧ Fintype.card β = Fintype.card α := by
  have h1 := sum_hdeg_inl E
  have h2 := sum_hdeg_inr E
  simp only [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
  have h1' : Fintype.card α * k = E.card := by exact_mod_cast h1
  have h2' : Fintype.card β * k = E.card := by exact_mod_cast h2
  exact ⟨h1', Nat.eq_of_mul_eq_mul_right hk (h2'.trans h1'.symm)⟩

/-- Some matching has at least `|α| / 2` edges. -/
lemma exists_large (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hk : 0 < k) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) : ∃ c, Fintype.card α ≤ 2 * (M c).card := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ c, (M c).card = E.card * ℓ := by
    have : ∀ c, (M c).card = ∑ e ∈ E, if e ∈ M c then 1 else 0 := by
      intro c
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hC.sub c)]
    rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun e he => show (∑ c, if e ∈ M c then 1 else 0) = ℓ by
      rw [← hC.cover e he, Finset.card_filter])]
    simp
  have hrpos : 0 < r := by rw [hr]; positivity
  have hlt : ∑ c, 2 * (M c).card < ∑ _c : Fin r, Fintype.card α :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hrpos⟩, Finset.mem_univ _⟩ (fun c _ => hcon c)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← (card_sides_eq hk hreg).1, hr] at hlt
  have : 2 * (Fintype.card α * k * ℓ) = 2 * k * ℓ * Fintype.card α := by ring
  omega

/-- A vertex of the left side covered by a matching has at least `k - 1` neighbours among the
vertices of the right side that the matching does not cover. -/
lemma uncovered_neighbours (hC : IsInducedCover E ℓ M) (hreg : ∀ y, hdeg E y = k) (c : Fin r)
    {u : α} (hu : u ∈ (M c).image Prod.fst) :
    k - 1 ≤ ((((M c).image Prod.snd)ᶜ).filter (fun w => (u, w) ∈ E)).card := by
  set B := (M c).image Prod.snd with hB
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
  have hdeg : (univ.filter (fun w => (e.1, w) ∈ E)).card = k := by
    rw [← hreg (.inl e.1), hdeg_inl]
    refine Finset.card_bij (fun w _ => (e.1, w)) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.2, rfl⟩
    · intro a _ b _ h; exact congrArg Prod.snd h
    · intro f hf
      rw [Finset.mem_filter] at hf
      exact ⟨f.2, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hf.2]; exact hf.1⟩,
        by rw [← hf.2]⟩
  have hsub : (univ.filter (fun w => (e.1, w) ∈ E)) ⊆
      insert e.2 (Bᶜ.filter (fun w => (e.1, w) ∈ E)) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_cases hwB : w ∈ B
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hwB
      have h1 := hC.induced c e he f hf hw.2
      have h2 := hC.matching c _ h1 e he (Or.inl rfl)
      have h3 : f.2 = e.2 := by have := congrArg Prod.snd h2; exact this
      exact Finset.mem_insert.mpr (Or.inl h3)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hwB, hw.2⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

lemma card_covered_left (hC : IsInducedCover E ℓ M) (c : Fin r) :
    ((M c).image Prod.fst).card = (M c).card := Finset.card_image_of_injOn
  (fun e he f hf h => hC.matching c e he f hf (Or.inl h))

lemma card_covered_right (hC : IsInducedCover E ℓ M) (c : Fin r) :
    ((M c).image Prod.snd).card = (M c).card := Finset.card_image_of_injOn
  (fun e he f hf h => hC.matching c e he f hf (Or.inr h))

/-- In a cubic graph with such a list the sides do not have five vertices. -/
lemma cubic_ne_five (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * 3 * ℓ)
    (hreg : ∀ y, hdeg E y = 3) : Fintype.card α ≠ 5 := by
  intro h5
  obtain ⟨c, hc⟩ := exists_large hC hℓ (by norm_num) hr hreg
  have hb := (card_sides_eq (by norm_num) hreg).2
  have hAc := card_covered_left hC c
  have hBc := card_covered_right hC c
  have hrow := fun u hu => uncovered_neighbours hC hreg c (u := u) hu
  set A := (M c).image Prod.fst with hA
  set B := (M c).image Prod.snd with hB
  have hBcompl : Bᶜ.card = 5 - (M c).card := by rw [Finset.card_compl, hBc, hb, h5]
  have hApos : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u0, hu0⟩ := hApos
  have h2 := (hrow u0 hu0).trans (Finset.card_filter_le _ _)
  have hm : (M c).card = 3 := by omega
  have hB2 : Bᶜ.card = 2 := by omega
  obtain ⟨w, w', hne, hww⟩ := Finset.card_eq_two.mp hB2
  have hall : ∀ u ∈ A, (u, w) ∈ E ∧ (u, w') ∈ E := by
    intro u hu
    have h3 : Bᶜ.filter (fun w => (u, w) ∈ E) = Bᶜ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hB2]; exact hrow u hu)
    have hw : w ∈ Bᶜ := by rw [hww]; simp
    have hw' : w' ∈ Bᶜ := by rw [hww]; simp
    rw [← h3] at hw hw'
    exact ⟨(Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hw').2⟩
  have hcod := codeg_right hC hℓ hr hreg hne
  have hle : A.card ≤ (univ.filter (fun u => (u, w) ∈ E ∧ (u, w') ∈ E)).card :=
    Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall u hu⟩)
  omega

/-! ### Five vertices of degree three towards five vertices -/

/-- Constraints at one index on the four vertices of a four-cycle `u w u' w'`: `x`, `x'` say
whether `u`, `u'` are covered and `y`, `y'` whether `w`, `w'` are covered. -/
def sqB (x x' y y' : Bool) : Bool :=
  ((x && y) == (!x' && !y')) && ((x && y') == (!x' && !y)) &&
  ((x' && y) == (!x && !y')) && ((x' && y') == (!x && !y))

lemma sqB_true (hC : IsInducedCover E ℓ M) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) {u u' : α} {w w' : β} (hu : u ≠ u') (hw : w ≠ w')
    (h1 : (u, w) ∈ E) (h2 : (u', w) ∈ E) (h3 : (u, w') ∈ E) (h4 : (u', w') ∈ E) (c : Fin r) :
    sqB (decide (c ∈ cov M (.inl u))) (decide (c ∈ cov M (.inl u')))
      (decide (c ∈ cov M (.inr w))) (decide (c ∈ cov M (.inr w'))) = true := by
  have key : ∀ {u u' : α} {w w' : β}, u ≠ u' → w ≠ w' → (u, w) ∈ E → (u', w) ∈ E → (u, w') ∈ E →
      (u', w') ∈ E → ((c ∈ cov M (.inl u) ∧ c ∈ cov M (.inr w)) ↔
        (c ∉ cov M (.inl u') ∧ c ∉ cov M (.inr w'))) := by
    intro u u' w w' hu hw h1 h2 h3 h4
    have h := square_cls hC hr hreg hu hw h1 h2 h3 h4
    rw [← cov_inter_cov hC h1] at h
    have := Finset.ext_iff.mp h c
    simpa only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, not_or] using this
  have k1 := key hu hw h1 h2 h3 h4
  have k2 := key hu hw.symm h3 h4 h1 h2
  have k3 := key hu.symm hw h2 h1 h4 h3
  have k4 := key hu.symm hw.symm h4 h3 h2 h1
  unfold sqB
  by_cases a1 : c ∈ cov M (.inl u) <;> by_cases a2 : c ∈ cov M (.inl u') <;>
    by_cases a3 : c ∈ cov M (.inr w) <;> by_cases a4 : c ∈ cov M (.inr w') <;>
    simp_all

/-- The first pattern: the five rows miss the pairs of a five-cycle `a b c d e`. -/
lemma pattern_one : ∀ rab rbc rcd rde rea a b c d e : Bool,
    sqB rab rbc d e = true → sqB rbc rcd e a = true → sqB rcd rde a b = true →
    sqB rde rea b c = true → sqB rea rab c d = true → (rab && d) = false := by decide

/-- The second pattern: they miss the pairs `ab, bc, cd, da, ae`. -/
lemma pattern_two : ∀ rab rbc rcd rda rae a b c d e : Bool,
    sqB rab rbc d e = true → sqB rbc rcd e a = true → sqB rcd rda e b = true →
    sqB rda rab e c = true → sqB rae rab c d = true → sqB rae rda b c = true →
    (rbc && e) = false := by decide

/-- The ten pairs of columns. -/
def prs : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The number of the pair `{a, b}`. -/
def pcode : Fin 5 → Fin 5 → Fin 10 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 5, 6], ![1, 4, 0, 7, 8], ![2, 5, 7, 0, 9], ![3, 6, 8, 9, 0]]

lemma prs_pcode : ∀ a b : Fin 5, a ≠ b → ∀ j, j ≠ a → j ≠ b →
    (prs (pcode a b)).1 ≠ j ∧ (prs (pcode a b)).2 ≠ j := by decide

lemma row_pair : ∀ f : Fin 5 → Bool, 3 ≤ (univ.filter (fun j => f j = true)).card →
    ∃ p : Fin 10, ∀ j, (prs p).1 ≠ j → (prs p).2 ≠ j → f j = true := by decide

/-- A set of five pairs (as a function `Fin 10 → Bool`) contains a triangle, a five-cycle or a
four-cycle with a pendant edge. -/
def patCheck (s : Fin 10 → Bool) : Bool :=
  let L : List (Fin 5) := [0, 1, 2, 3, 4]
  let h := fun a b => s (pcode a b)
  (L.any fun a => L.any fun b => L.any fun c =>
    decide (a < b) && decide (b < c) && h a b && h b c && h a c) ||
  (L.any fun a => L.any fun b => decide (a ≠ b) && h a b &&
    L.any fun c => decide (c ≠ a) && decide (c ≠ b) && h b c &&
    L.any fun d => decide (d ≠ a) && decide (d ≠ b) && decide (d ≠ c) && h c d &&
    L.any fun e => decide (e ≠ a) && decide (e ≠ b) && decide (e ≠ c) && decide (e ≠ d) &&
      ((h d e && h e a) || (h d a && h a e)))

lemma patCheck_true : ∀ s : Fin 10 → Bool, 5 ≤ (univ.filter (fun p => s p = true)).card →
    patCheck s = true := by
  have key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      5 ≤ b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat +
        b8.toNat + b9.toNat → patCheck ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true := by
    decide
  intro s hs
  have hse : s = ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9] := by
    ext p; fin_cases p <;> rfl
  rw [hse]
  apply key
  rw [Finset.card_filter] at hs
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hs
  have hb : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by decide
  simp only [hb] at hs
  change 5 ≤ (s 0).toNat + ((s 1).toNat + ((s 2).toNat + ((s 3).toNat + ((s 4).toNat +
    ((s 5).toNat + ((s 6).toNat + ((s 7).toNat + ((s 8).toNat + ((s 9).toNat + 0))))))))) at hs
  omega

/-- **Five rows on five columns.** In a regular cover there are no five vertices on the left and
five on the right such that each of the five on the left has at least three neighbours among the
five on the right. -/
theorem no_five_rows (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) (ρ : Fin 5 → α) (κ : Fin 5 → β) (hρ : Function.Injective ρ)
    (hκ : Function.Injective κ)
    (h3 : ∀ i, 3 ≤ (univ.filter (fun j => (ρ i, κ j) ∈ E)).card) : False := by
  have hm : ∀ i, ∃ p : Fin 10, ∀ j, (prs p).1 ≠ j → (prs p).2 ≠ j → (ρ i, κ j) ∈ E := by
    intro i
    obtain ⟨p, hp⟩ := row_pair (fun j => decide ((ρ i, κ j) ∈ E)) (by simpa using h3 i)
    exact ⟨p, fun j h1 h2 => by simpa using hp j h1 h2⟩
  choose m hm using hm
  have htri : ∀ p : Fin 10, 3 ≤ (univ.filter (fun j => (prs p).1 ≠ j ∧ (prs p).2 ≠ j)).card := by
    decide
  have hinj : Function.Injective m := by
    intro i i' hii
    by_contra hne
    have hc := codeg_left hC hℓ hr hreg (fun h => hne (hρ h) : ρ i ≠ ρ i')
    have h1 : ((univ.filter (fun j => (prs (m i)).1 ≠ j ∧ (prs (m i)).2 ≠ j)).image κ).card ≤
        (univ.filter (fun w => (ρ i, w) ∈ E ∧ (ρ i', w) ∈ E)).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hj := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm i j hj.1 hj.2,
        hm i' j (hii ▸ hj.1) (hii ▸ hj.2)⟩
    rw [Finset.card_image_of_injective _ hκ] at h1
    have := htri (m i)
    omega
  have hcount : 5 ≤ (univ.filter (fun p => decide (∃ i, m i = p) = true)).card := by
    have : (univ.image m) ⊆ univ.filter (fun p => decide (∃ i, m i = p) = true) := by
      intro p hp
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      simp
    have h := Finset.card_le_card this
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h
  have hchk := patCheck_true _ hcount
  -- the row missing the pair `{a, b}`
  have row : ∀ a b : Fin 5, a ≠ b → decide (∃ i, m i = pcode a b) = true →
      ∃ i, m i = pcode a b ∧ ∀ j, j ≠ a → j ≠ b → (ρ i, κ j) ∈ E := by
    intro a b hab h
    obtain ⟨i, hi⟩ := of_decide_eq_true h
    refine ⟨i, hi, fun j h1 h2 => ?_⟩
    have := prs_pcode a b hab j h1 h2
    exact hm i j (hi ▸ this.1) (hi ▸ this.2)
  have hdiff : ∀ {i i' : Fin 5} {p p' : Fin 10}, m i = p → m i' = p' → p ≠ p' → ρ i ≠ ρ i' := by
    intro i i' p p' h1 h2 hp h
    exact hp (by rw [← h1, ← h2, hρ h])
  have pne : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → pcode a b ≠ pcode b c := by decide
  have psym : ∀ a b : Fin 5, pcode a b = pcode b a := by decide
  have idx : ∀ e ∈ E, ∃ c, c ∈ cov M (.inl e.1) ∧ c ∈ cov M (.inr e.2) := by
    intro e he
    have h0 : 0 < (cls M e).card := by rw [card_cls hC he]; exact hℓ
    obtain ⟨c, hc⟩ := Finset.card_pos.mp h0
    rw [← cov_inter_cov hC he] at hc
    exact ⟨c, (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
  have sq : ∀ {i i' j j' : Fin 5} {p p' : Fin 10}, m i = p → m i' = p' → p ≠ p' → j ≠ j' →
      (ρ i, κ j) ∈ E → (ρ i', κ j) ∈ E → (ρ i, κ j') ∈ E → (ρ i', κ j') ∈ E → ∀ c,
      sqB (decide (c ∈ cov M (.inl (ρ i)))) (decide (c ∈ cov M (.inl (ρ i'))))
        (decide (c ∈ cov M (.inr (κ j)))) (decide (c ∈ cov M (.inr (κ j')))) = true :=
    fun h1 h2 hp hj a1 a2 a3 a4 c =>
      sqB_true hC hr hreg (hdiff h1 h2 hp) (fun h => hj (hκ h)) a1 a2 a3 a4 c
  simp only [patCheck, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨a, -, b, -, c, -, ⟨⟨⟨hab, hbc⟩, h1⟩, h2⟩, h3'⟩ |
      ⟨a, -, b, -, ⟨hab, h1⟩, c, -, ⟨⟨hca, hcb⟩, h2⟩, d, -, ⟨⟨⟨hda, hdb⟩, hdc⟩, h4⟩, e, -,
        ⟨⟨⟨hea, heb⟩, hec⟩, hed⟩, h5⟩
  · -- three rows adjacent to the two columns outside a triangle
    have hac : a ≠ c := (hab.trans hbc).ne
    obtain ⟨i1, m1, a1⟩ := row a b hab.ne (by simpa using h1)
    obtain ⟨i2, m2, a2⟩ := row b c hbc.ne (by simpa using h2)
    obtain ⟨i3, m3, a3⟩ := row a c hac (by simpa using h3')
    have hex : ∀ a b c : Fin 5, ∃ d e, d ≠ e ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by
      decide
    obtain ⟨d, e, hde, da, db, dc, ea, eb, ec⟩ := hex a b c
    have n12 : ρ i1 ≠ ρ i2 := hdiff m1 m2 (pne a b c hab.ne hbc.ne hac)
    have n23 : ρ i2 ≠ ρ i3 := hdiff m2 (m3.trans (psym a c)) (pne b c a hbc.ne hac.symm hab.ne')
    have n13 : ρ i1 ≠ ρ i3 := hdiff (m1.trans (psym a b)) m3 (pne b a c hab.ne' hac hbc.ne)
    have hcod := codeg_right hC hℓ hr hreg (fun h => hde (hκ h) : κ d ≠ κ e)
    have hsub : ({ρ i1, ρ i2, ρ i3} : Finset α) ⊆
        univ.filter (fun u => (u, κ d) ∈ E ∧ (u, κ e) ∈ E) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, a1 d da db, a1 e ea eb⟩
      · exact ⟨Finset.mem_univ _, a2 d db dc, a2 e eb ec⟩
      · exact ⟨Finset.mem_univ _, a3 d da dc, a3 e ea ec⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨_, _, _, n12, n13, n23, rfl⟩] at this
    omega
  · obtain ⟨i1, m1, a1⟩ := row a b hab (by simpa using h1)
    obtain ⟨i2, m2, a2⟩ := row b c hcb.symm (by simpa using h2)
    obtain ⟨i3, m3, a3⟩ := row c d hdc.symm (by simpa using h4)
    have p12 := pne a b c hab hcb.symm hca.symm
    have p23 := pne b c d hcb.symm hdc.symm hdb.symm
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · obtain ⟨i4, m4, a4⟩ := row d e hed.symm (by simpa using h5)
      obtain ⟨i5, m5, a5⟩ := row e a hea (by simpa using h6)
      have p34 := pne c d e hdc.symm hed.symm hec.symm
      have p45 := pne d e a hed.symm hea hda
      have p51 := pne e a b hea hab heb
      obtain ⟨x, hx1, hx2⟩ := idx _ (a1 d hda hdb)
      have := pattern_one _ _ _ _ _ _ _ _ _ _
        (sq m1 m2 p12 hed.symm (a1 d hda hdb) (a2 d hdb hdc) (a1 e hea heb) (a2 e heb hec) x)
        (sq m2 m3 p23 hea (a2 e heb hec) (a3 e hec hed) (a2 a hab hca.symm)
          (a3 a hca.symm hda.symm) x)
        (sq m3 m4 p34 hab (a3 a hca.symm hda.symm) (a4 a hda.symm hea.symm)
          (a3 b hcb.symm hdb.symm) (a4 b hdb.symm heb.symm) x)
        (sq m4 m5 p45 hcb.symm (a4 b hdb.symm heb.symm) (a5 b heb.symm hab.symm)
          (a4 c hdc.symm hec.symm) (a5 c hec.symm hca) x)
        (sq m5 m1 p51 hdc.symm (a5 c hec.symm hca) (a1 c hca hcb) (a5 d hed.symm hda)
          (a1 d hda hdb) x)
      simp only at hx1 hx2
      simp [hx1, hx2] at this
    · obtain ⟨i4, m4, a4⟩ := row d a hda (by simpa using h5)
      obtain ⟨i5, m5, a5⟩ := row a e hea.symm (by simpa using h6)
      have p34 := pne c d a hdc.symm hda hca
      have p41 := pne d a b hda hab hdb
      have p51 : pcode a e ≠ pcode a b := by
        rw [psym a e]; exact pne e a b hea hab heb
      have p54 : pcode a e ≠ pcode d a := by
        rw [psym a e, psym d a]; exact pne e a d hea hda.symm hed
      obtain ⟨x, hx1, hx2⟩ := idx _ (a2 e heb hec)
      have := pattern_two _ _ _ _ _ _ _ _ _ _
        (sq m1 m2 p12 hed.symm (a1 d hda hdb) (a2 d hdb hdc) (a1 e hea heb) (a2 e heb hec) x)
        (sq m2 m3 p23 hea (a2 e heb hec) (a3 e hec hed) (a2 a hab hca.symm)
          (a3 a hca.symm hda.symm) x)
        (sq m3 m4 p34 heb (a3 e hec hed) (a4 e hed hea) (a3 b hcb.symm hdb.symm)
          (a4 b hdb.symm hab.symm) x)
        (sq m4 m1 p41 hec (a4 e hed hea) (a1 e hea heb) (a4 c hdc.symm hca) (a1 c hca hcb) x)
        (sq m5 m1 p51 hdc.symm (a5 c hca hec.symm) (a1 c hca hcb) (a5 d hda hed.symm)
          (a1 d hda hdb) x)
        (sq m5 m4 p54 hcb.symm (a5 b hab.symm heb.symm) (a4 b hdb.symm hab.symm)
          (a5 c hca hec.symm) (a4 c hdc.symm hca) x)
      simp only at hx1 hx2
      simp [hx1, hx2] at this

/-- In a 4-regular graph with such a list the sides do not have 9, 10 or 11 vertices. -/
lemma quartic_gap (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * 4 * ℓ)
    (hreg : ∀ y, hdeg E y = 4) (h9 : 9 ≤ Fintype.card α) (h11 : Fintype.card α ≤ 11) : False := by
  obtain ⟨c, hc⟩ := exists_large hC hℓ (by norm_num) hr hreg
  have hb := (card_sides_eq (by norm_num) hreg).2
  have hAc := card_covered_left hC c
  have hBc := card_covered_right hC c
  have hrow := fun u hu => uncovered_neighbours hC hreg c (u := u) hu
  set A := (M c).image Prod.fst with hA
  set B := (M c).image Prod.snd with hB
  have hBcompl : Bᶜ.card = Fintype.card α - (M c).card := by rw [Finset.card_compl, hBc, hb]
  obtain ⟨A', hA', hA5⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  obtain ⟨B', hB', -, hB5⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Bᶜ)
    (show Bᶜ.card ≤ 5 by omega) (show 5 ≤ (univ : Finset β).card by rw [Finset.card_univ]; omega)
  let eA := A'.equivFinOfCardEq hA5
  let eB := B'.equivFinOfCardEq hB5
  refine no_five_rows hC hℓ hr hreg (fun i => (eA.symm i).1) (fun j => (eB.symm j).1)
    (fun a b h => eA.symm.injective (Subtype.ext h))
    (fun a b h => eB.symm.injective (Subtype.ext h)) (fun i => ?_)
  refine (hrow _ (hA' (eA.symm i).2)).trans ?_
  refine Finset.card_le_card_of_injOn (fun w => if h : w ∈ B' then eB ⟨w, h⟩ else 0) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    have hwB := hB' hw.1
    simp only [hwB, dite_true, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.symm_apply_apply]
    exact hw.2
  · intro w hw w' hw' h
    rw [Finset.mem_coe, Finset.mem_filter] at hw hw'
    have h1 := hB' hw.1
    have h2 := hB' hw'.1
    simp only [h1, h2, dite_true] at h
    exact congrArg Subtype.val (eB.injective h)

/-- **Second order for `2 ≤ k ≤ 4`.** A `k`-regular bipartite graph with at least one vertex and
a list of `2 k ℓ` induced matchings covering every edge exactly `ℓ ≥ 1` times has `2^k` or at
least `3 · 2^(k-1)` vertices, if `2 ≤ k ≤ 4`. -/
theorem regular_second_order (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = 2 * k * ℓ)
    (hreg : ∀ y, hdeg E y = k) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hne : 0 < Fintype.card α) :
    Fintype.card α + Fintype.card β = 2 ^ k ∨
      3 * 2 ^ (k - 1) ≤ Fintype.card α + Fintype.card β := by
  have hb := (card_sides_eq (by omega) hreg).2
  have hord : 2 ^ k ≤ Fintype.card α + Fintype.card β := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hne
    have h := min_degree_order hC hℓ hr hreg (U := univ) ⟨.inl a, Finset.mem_univ _⟩ (d := k)
      (fun y _ => by
        have : restrict (univ : Finset (α ⊕ β)) E = E := by
          unfold restrict
          exact Finset.filter_true_of_mem (fun e _ => ⟨mem_univ _, mem_univ _⟩)
        rw [this, hreg])
    rwa [Finset.card_univ, Fintype.card_sum] at h
  obtain rfl | rfl | rfl : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · omega
  · have := cubic_ne_five hC hℓ hr hreg
    omega
  · by_contra hcon
    push Not at hcon
    exact quartic_gap hC hℓ hr hreg (by omega) (by omega)

end InducedMatchingCovers

#print axioms InducedMatchingCovers.card_missed
#print axioms InducedMatchingCovers.codeg_left
#print axioms InducedMatchingCovers.square_cls
#print axioms InducedMatchingCovers.subset_bound
#print axioms InducedMatchingCovers.min_degree_order
#print axioms InducedMatchingCovers.no_five_rows
#print axioms InducedMatchingCovers.regular_second_order

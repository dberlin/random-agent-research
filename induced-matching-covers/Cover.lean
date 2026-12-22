import Mathlib
import Basic
import Numeric
import Split
import Induction
import Swap
import Exact

/-!
# Multicovers with an integral number of matchings per unit of coverage

A list `M : Fin r → Finset (α × β)` of induced matchings of a bipartite graph `E` is an
`ℓ`-fold cover (`IsInducedCover E ℓ M`) if every edge of `E` lies in exactly `ℓ` entries of the
list. Codes, `K`, `xe`, `nsplit`, the modified codes `W` and the number of codes `nCodes` are
defined for any list (in `Basic.lean`, `Swap.lean` and `Exact.lean`) and are reused here.

Put `T = r / ℓ`. This file treats integral `T`, that is `r = T ℓ` with `T : ℕ`, and proves the
statements of Section 4 of the paper (Lemmas 6, 7, 10 and Proposition 11 for covers):

* `card_ten_cov`, `nsplit_eq_cov`: the codes of an edge read `(1, 0)` exactly at the `ℓ` entries
  containing it, and differ in `2 ℓ - xe e` coordinates; `xe_eq_xT`: `xe e = ℓ · xT e`, where
  `xT e = d_u + d_w - T` is the paper's `x_e` (`d` the degree in the graph); `xT_le_one`.
* `card_W_true_cov`, `card_W_ne_cov`: Lemma 7 for covers; the modified codes across an edge `e`
  of `F` differ in `ℓ (D_e - x_e)` coordinates.
* `exists_good_col_cov`: Lemma 10 for covers.
* `RT_le`: Proposition 11 for covers, `RT(U) ≤ 3 |U| log₂ K(U)` with
  `RT(U) = ∑_{e ∈ F(U)} (6 + 2 x_e) - ∑_{y ∈ U} (2 d_y - T)⁺`.
* `RT_univ_ge`, `bipartite_cover_exact`: the end of the proof, `T ≤ 2 log₂ v`.

For `ℓ = 1` a partition is a `1`-fold cover (`IsInducedPartition.isInducedCover`).
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `M` is a list of `r` induced matchings of the bipartite graph `E` covering every edge exactly
`ℓ` times. -/
structure IsInducedCover (E : Finset (α × β)) (ℓ : ℕ) {r : ℕ} (M : Fin r → Finset (α × β)) :
    Prop where
  /-- every entry consists of edges of the graph -/
  sub : ∀ c, M c ⊆ E
  /-- two edges of one entry sharing a vertex are equal -/
  matching : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1 = f.1 ∨ e.2 = f.2) → e = f
  /-- an edge between two vertices covered by an entry belongs to that entry -/
  induced : ∀ c, ∀ e ∈ M c, ∀ f ∈ M c, (e.1, f.2) ∈ E → (e.1, f.2) ∈ M c
  /-- every edge lies in exactly `ℓ` entries -/
  cover : ∀ e ∈ E, (univ.filter (fun c => e ∈ M c)).card = ℓ

variable {E : Finset (α × β)} {r ℓ T : ℕ} {M : Fin r → Finset (α × β)}

/-- A partition into induced matchings is a `1`-fold cover. -/
theorem IsInducedPartition.isInducedCover (hP : IsInducedPartition E M) :
    IsInducedCover E 1 M where
  sub := hP.sub
  matching := hP.matching
  induced := hP.induced
  cover e he := by
    obtain ⟨c, hc, hu⟩ := hP.part e he
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu c', fun h => h ▸ hc⟩

/-! ## Lemma 6 for covers -/

lemma ten_iff_cov (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) (c : Fin r) :
    (bit M (.inl e.1) c = true ∧ bit M (.inr e.2) c = false) ↔ e ∈ M c := by
  rw [bit_inl_true, bit_inr_false]
  constructor
  · rintro ⟨⟨e', he', h1⟩, ⟨f', hf', h2⟩⟩
    have := hC.induced c e' he' f' hf' (by rw [h1, h2]; exact he)
    rwa [h1, h2] at this
  · intro h
    exact ⟨⟨e, h, rfl⟩, ⟨e, h, rfl⟩⟩

lemma card_ten_cov (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) :
    (univ.filter (fun c => bit M (.inl e.1) c = true ∧ bit M (.inr e.2) c = false)).card = ℓ := by
  rw [← hC.cover e he]
  congr 1
  exact Finset.filter_congr (fun c _ => ten_iff_cov hC he c)

/-- The codes of the endpoints of an edge differ in exactly `2 ℓ - xe e` coordinates. -/
theorem nsplit_eq_cov (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) :
    (nsplit M e : ℤ) = 2 * ℓ - xe M e := by
  have h := count_identity (bit M (.inl e.1)) (bit M (.inr e.2))
  rw [card_ten_cov hC he] at h
  unfold nsplit xe K
  linarith

theorem xe_le_cov (hC : IsInducedCover E ℓ M) {e : α × β} (he : e ∈ E) : xe M e ≤ ℓ := by
  have h1 := nsplit_eq_cov hC he
  have h2 : ℓ ≤ nsplit M e := by
    rw [← card_ten_cov hC he]
    apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨hc.1, ?_⟩
    rw [hc.2.1, hc.2.2]; simp
  have : (ℓ : ℤ) ≤ nsplit M e := by exact_mod_cast h2
  linarith

/-! ## Degrees -/

lemma card_cls_inl_cov (hC : IsInducedCover E ℓ M) (F : Finset (α × β)) (c : Fin r) (a : α) :
    ((F.filter (fun e => e ∈ M c)).filter (fun e => e.1 = a)).card =
      if fl M F c (.inl a) = true then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e, he, hec, hea⟩ := fl_inl.mp h
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hfc⟩, hfa⟩
      exact hC.matching c f hfc e hec (Or.inl (hfa.trans hea.symm))
    · rintro rfl; exact ⟨⟨he, hec⟩, hea⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hea
    rw [Finset.mem_filter] at he
    exact h (fl_inl.mpr ⟨e, he.1, he.2, hea⟩)

lemma card_cls_inr_cov (hC : IsInducedCover E ℓ M) (F : Finset (α × β)) (c : Fin r) (b : β) :
    ((F.filter (fun e => e ∈ M c)).filter (fun e => e.2 = b)).card =
      if fl M F c (.inr b) = true then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e, he, hec, heb⟩ := fl_inr.mp h
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hfc⟩, hfb⟩
      exact hC.matching c f hfc e hec (Or.inr (hfb.trans heb.symm))
    · rintro rfl; exact ⟨⟨he, hec⟩, heb⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he heb
    rw [Finset.mem_filter] at he
    exact h (fl_inr.mpr ⟨e, he.1, he.2, heb⟩)

/-- Counting incidences: the number of entries with an edge of `F` at a vertex is `ℓ` times its
degree in `F`. -/
lemma card_fl_eq_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (hFE : F ⊆ E)
    (p : α × β → Prop) [DecidablePred p]
    (hcls : ∀ c, ((F.filter (fun e => e ∈ M c)).filter p).card ≤ 1) :
    (univ.filter (fun c => ((F.filter (fun e => e ∈ M c)).filter p).Nonempty)).card =
      ℓ * (F.filter p).card := by
  have h1 : (univ.filter (fun c => ((F.filter (fun e => e ∈ M c)).filter p).Nonempty)).card =
      ∑ c, ((F.filter (fun e => e ∈ M c)).filter p).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have := hcls c
    split_ifs with h
    · have := h.card_pos; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h]; rfl
  rw [h1]
  have h2 : ∀ c, ((F.filter (fun e => e ∈ M c)).filter p).card =
      ∑ e ∈ F.filter p, if e ∈ M c then 1 else 0 := by
    intro c
    rw [Finset.sum_boole, Finset.filter_filter, Finset.filter_filter]
    simp only [Nat.cast_id]
    congr 1
    exact Finset.filter_congr (fun e _ => and_comm)
  rw [Finset.sum_congr rfl (fun c _ => h2 c), Finset.sum_comm, Finset.card_eq_sum_ones (F.filter p),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Finset.sum_boole, hC.cover e (hFE (Finset.mem_filter.mp he).1)]
  simp

lemma hdeg_inl_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (hFE : F ⊆ E) (a : α) :
    (univ.filter (fun c => fl M F c (.inl a) = true)).card = ℓ * hdeg F (.inl a) := by
  rw [hdeg_inl, ← card_fl_eq_cov hC hFE (fun e => e.1 = a)
    (fun c => by rw [card_cls_inl_cov hC F c a]; split_ifs <;> omega)]
  congr 1
  refine Finset.filter_congr (fun c _ => ?_)
  rw [← Finset.card_pos, card_cls_inl_cov hC F c a]
  split_ifs <;> simp_all

lemma hdeg_inr_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (hFE : F ⊆ E) (b : β) :
    (univ.filter (fun c => fl M F c (.inr b) = true)).card = ℓ * hdeg F (.inr b) := by
  rw [hdeg_inr, ← card_fl_eq_cov hC hFE (fun e => e.2 = b)
    (fun c => by rw [card_cls_inr_cov hC F c b]; split_ifs <;> omega)]
  congr 1
  refine Finset.filter_congr (fun c _ => ?_)
  rw [← Finset.card_pos, card_cls_inr_cov hC F c b]
  split_ifs <;> simp_all

lemma dL_cov (hC : IsInducedCover E ℓ M) (a : α) : dL M a = ℓ * hdeg E (.inl a) := by
  rw [← hdeg_inl_cov hC (subset_refl E) a]
  unfold dL
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fl_inl]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨e, hC.sub c he, he, h⟩
  · rintro ⟨e, -, he, h⟩; exact ⟨e, he, h⟩

lemma dR_cov (hC : IsInducedCover E ℓ M) (b : β) : dR M b = ℓ * hdeg E (.inr b) := by
  rw [← hdeg_inr_cov hC (subset_refl E) b]
  unfold dR
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fl_inr]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨e, hC.sub c he, he, h⟩
  · rintro ⟨e, -, he, h⟩; exact ⟨e, he, h⟩

/-- The paper's `x_e = d_u + d_w - T`, with `d` the degree in the graph. -/
def xT (E : Finset (α × β)) (T : ℕ) (e : α × β) : ℤ :=
  (hdeg E (.inl e.1) : ℤ) + hdeg E (.inr e.2) - T

lemma xe_eq_xT (hC : IsInducedCover E ℓ M) (hr : r = T * ℓ) (e : α × β) :
    xe M e = ℓ * xT E T e := by
  rw [xe_eq, dL_cov hC, dR_cov hC, xT, hr]
  push_cast
  ring

theorem xT_le_one (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = T * ℓ) {e : α × β}
    (he : e ∈ E) : xT E T e ≤ 1 := by
  have h := xe_le_cov hC he
  rw [xe_eq_xT hC hr] at h
  have hl : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  by_contra hcon
  push Not at hcon
  nlinarith

/-! ## Lemma 7 for covers -/

lemma W_sub_bit_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (c : Fin r) (y : α ⊕ β) :
    ((if W M F c y = true then 1 else 0 : ℤ) - if bit M y c = true then 1 else 0) =
      (((F.filter (fun e => e ∈ M c)).filter (fun e => Sum.inr e.2 = y)).card : ℤ) -
        ((F.filter (fun e => e ∈ M c)).filter (fun e => Sum.inl e.1 = y)).card := by
  cases y with
  | inl a =>
    have h1 : (F.filter (fun e => e ∈ M c)).filter
        (fun e : α × β => Sum.inr e.2 = Sum.inl a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; simp
    have h2 : (F.filter (fun e => e ∈ M c)).filter
        (fun e : α × β => (Sum.inl e.1 : α ⊕ β) = Sum.inl a) =
        (F.filter (fun e => e ∈ M c)).filter (fun e => e.1 = a) := by
      ext f; simp
    rw [h1, h2, card_cls_inl_cov hC F c a]
    have hb : fl M F c (.inl a) = true → bit M (.inl a) c = true := by
      intro h
      obtain ⟨e, -, hec, hea⟩ := fl_inl.mp h
      exact bit_inl_true.mpr ⟨e, hec, hea⟩
    unfold W
    cases hf : fl M F c (.inl a) <;> cases hbit : bit M (.inl a) c <;> simp_all
  | inr b =>
    have h1 : (F.filter (fun e => e ∈ M c)).filter
        (fun e : α × β => Sum.inl e.1 = Sum.inr b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; simp
    have h2 : (F.filter (fun e => e ∈ M c)).filter
        (fun e : α × β => (Sum.inr e.2 : α ⊕ β) = Sum.inr b) =
        (F.filter (fun e => e ∈ M c)).filter (fun e => e.2 = b) := by
      ext f; simp
    rw [h1, h2, card_cls_inr_cov hC F c b]
    have hb : fl M F c (.inr b) = true → bit M (.inr b) c = false := by
      intro h
      obtain ⟨e, -, hec, heb⟩ := fl_inr.mp h
      exact bit_inr_false.mpr ⟨e, hec, heb⟩
    unfold W
    cases hf : fl M F c (.inr b) <;> cases hbit : bit M (.inr b) c <;> simp_all

/-- Lemma 7(a) for covers: the flip preserves the number of ones of every column on `U`. -/
theorem card_W_true_cov (hC : IsInducedCover E ℓ M) {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hin : Inside U F) (c : Fin r) :
    (U.filter (fun y => W M F c y = true)).card = (U.filter (fun y => bit M y c = true)).card := by
  have key : (∑ y ∈ U, ((if W M F c y = true then 1 else 0 : ℤ) -
      if bit M y c = true then 1 else 0)) = 0 := by
    rw [Finset.sum_congr rfl (fun y _ => W_sub_bit_cov hC (F := F) c y), Finset.sum_sub_distrib]
    have hR := Finset.card_eq_sum_card_fiberwise (s := F.filter (fun e => e ∈ M c)) (t := U)
      (f := fun e => (Sum.inr e.2 : α ⊕ β))
      (fun e he => (hin e (Finset.mem_filter.mp he).1).2)
    have hL := Finset.card_eq_sum_card_fiberwise (s := F.filter (fun e => e ∈ M c)) (t := U)
      (f := fun e => (Sum.inl e.1 : α ⊕ β))
      (fun e he => (hin e (Finset.mem_filter.mp he).1).1)
    have hR' : (∑ y ∈ U, (((F.filter (fun e => e ∈ M c)).filter
        (fun e => Sum.inr e.2 = y)).card : ℤ)) = (F.filter (fun e => e ∈ M c)).card := by
      exact_mod_cast hR.symm
    have hL' : (∑ y ∈ U, (((F.filter (fun e => e ∈ M c)).filter
        (fun e => Sum.inl e.1 = y)).card : ℤ)) = (F.filter (fun e => e ∈ M c)).card := by
      exact_mod_cast hL.symm
    rw [hR', hL', sub_self]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at key
  simp only [Finset.sum_boole] at key
  exact_mod_cast key

/-- Lemma 7(b) for covers: for an edge `e` of `F`, the modified codes of its endpoints differ in
exactly `ℓ (hdeg u + hdeg w) - xe e` coordinates. -/
theorem card_W_ne_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (hFE : F ⊆ E)
    {e : α × β} (he : e ∈ F) :
    ((univ.filter (fun c => W M F c (.inl e.1) ≠ W M F c (.inr e.2))).card : ℤ) =
      ℓ * ((hdeg F (.inl e.1) : ℤ) + hdeg F (.inr e.2)) - xe M e := by
  have hpt : ∀ c, (if W M F c (.inl e.1) ≠ W M F c (.inr e.2) then (1 : ℤ) else 0) =
      (if bit M (.inl e.1) c ≠ bit M (.inr e.2) c then 1 else 0) +
      (if fl M F c (.inl e.1) = true then 1 else 0) +
      (if fl M F c (.inr e.2) = true then 1 else 0) - 2 * (if e ∈ M c then 1 else 0) := by
    intro c
    unfold W
    refine bool_identity _ _ _ _ _ ?_ ?_ ?_ ?_
    · intro h
      obtain ⟨f, -, hfc, hfa⟩ := fl_inl.mp h
      exact bit_inl_true.mpr ⟨f, hfc, hfa⟩
    · intro h
      obtain ⟨f, -, hfc, hfb⟩ := fl_inr.mp h
      exact bit_inr_false.mpr ⟨f, hfc, hfb⟩
    · intro hp hq
      exact (ten_iff_cov hC (hFE he) c).mp ⟨hp, hq⟩
    · intro hz
      exact ⟨fl_inl.mpr ⟨e, he, hz, rfl⟩, fl_inr.mpr ⟨e, he, hz, rfl⟩⟩
  have hsum := Finset.sum_congr rfl (fun c (_ : c ∈ (univ : Finset (Fin r))) => hpt c)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hsum
  rw [hC.cover e (hFE he)] at hsum
  have h1 : ((univ.filter (fun c => fl M F c (.inl e.1) = true)).card : ℤ) =
      ℓ * hdeg F (.inl e.1) := by exact_mod_cast hdeg_inl_cov hC hFE e.1
  have h2 : ((univ.filter (fun c => fl M F c (.inr e.2) = true)).card : ℤ) =
      ℓ * hdeg F (.inr e.2) := by exact_mod_cast hdeg_inr_cov hC hFE e.2
  have hn := nsplit_eq_cov hC (hFE he)
  unfold nsplit at hn
  rw [hsum, h1, h2, hn]
  ring

/-! ## Lemma 10 for covers -/

lemma sum_wv_dev_cov (hC : IsInducedCover E ℓ M) {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hin : Inside U F) (hU : 0 < U.card) (c : Fin r) :
    ∑ y ∈ U, (wv M F c y - (cntBit M U c true : ℝ) / U.card) ^ 2 =
      (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
  have hN : (0 : ℝ) < U.card := by exact_mod_cast hU
  set N : ℝ := (U.card : ℝ)
  set A : ℝ := (cntBit M U c true : ℝ)
  have hsum : ∑ y ∈ U, wv M F c y = A := by
    unfold wv
    rw [Finset.sum_boole]
    simp only [A, cntBit]
    exact_mod_cast card_W_true_cov hC hin c
  have hpt : ∀ y ∈ U, (wv M F c y - A / N) ^ 2 =
      wv M F c y * (1 - 2 * (A / N)) + (A / N) ^ 2 := by
    intro y _
    unfold wv
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    Finset.sum_const, nsmul_eq_mul]
  have hB : (cntBit M U c false : ℝ) = N - A := by
    have := cntBit_add (M := M) U c
    simp only [N, A]
    rw [← this]; push_cast; ring
  rw [hB]
  field_simp
  ring

lemma sum_split_cov (hC : IsInducedCover E ℓ M) {F : Finset (α × β)} (hFE : F ⊆ E)
    (P : α × β → ℝ) :
    ∑ c, ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), P e
      = ∑ e ∈ F, P e * (2 * ℓ - (xe M e : ℝ)) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h := nsplit_eq_cov hC (hFE he)
  unfold nsplit at h
  have : ((univ.filter (fun c => bit M (.inl e.1) c ≠ bit M (.inr e.2) c)).card : ℝ)
      = 2 * ℓ - (xe M e : ℝ) := by exact_mod_cast h
  rw [this]; ring

lemma exists_mem_cov (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) {e : α × β} (he : e ∈ E) :
    ∃ c, e ∈ M c := by
  have h := hC.cover e he
  rw [← h] at hℓ
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hℓ
  exact ⟨c, (Finset.mem_filter.mp hc).2⟩

/-- Lemma 10 for covers with integral `T = r / ℓ`. -/
theorem exists_good_col_cov (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = T * ℓ)
    {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hFE : F ⊆ E) (hin : Inside U F) (hne : F.Nonempty)
    (hD : ∀ e ∈ F, 3 ≤ hdeg F (.inl e.1) + hdeg F (.inr e.2)) :
    ∃ c, 0 < cntBit M U c true ∧ 0 < cntBit M U c false ∧
      (U.card : ℝ) * ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c),
        (6 + 2 * (xT E T e : ℝ)) ≤ 12 * cntBit M U c true * cntBit M U c false := by
  obtain ⟨e0, he0⟩ := hne
  have hU : 0 < U.card := Finset.card_pos.mpr ⟨_, (hin e0 he0).1⟩
  have hN : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set Dv : α × β → ℝ := fun e => (hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2)
  have hxe : ∀ e, (xe M e : ℝ) = ℓ * (xT E T e : ℝ) := by
    intro e; exact_mod_cast xe_eq_xT hC hr e
  -- Step 1: the edge costs against the modified distances
  have hdist : ∀ e ∈ F, (ℓ : ℝ) * (Dv e - xT E T e) =
      ∑ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 := by
    intro e he
    have h := card_W_ne_cov hC hFE he
    have hpt : ∀ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 =
        if W M F c (.inl e.1) ≠ W M F c (.inr e.2) then 1 else 0 := by
      intro c
      unfold wv
      cases W M F c (.inl e.1) <;> cases W M F c (.inr e.2) <;> simp
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_boole]
    simp only [Dv]
    have : (((univ.filter (fun c => W M F c (.inl e.1) ≠ W M F c (.inr e.2))).card : ℤ) : ℝ) =
        (((ℓ : ℤ) * ((hdeg F (.inl e.1) : ℤ) + hdeg F (.inr e.2)) - xe M e : ℤ) : ℝ) := by
      rw [h]
    push_cast at this
    rw [hxe e] at this
    linarith
  have hstep1 : (ℓ : ℝ) * ∑ e ∈ F, (2 - (xT E T e : ℝ)) * (6 + 2 * xT E T e) ≤
      12 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
    calc (ℓ : ℝ) * ∑ e ∈ F, (2 - (xT E T e : ℝ)) * (6 + 2 * xT E T e)
        = ∑ e ∈ F, (ℓ : ℝ) * ((2 - (xT E T e : ℝ)) * (6 + 2 * xT E T e)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ F, 12 * ((ℓ : ℝ) * (Dv e - xT E T e) / Dv e) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have h3 : (3 : ℝ) ≤ Dv e := by simp only [Dv]; exact_mod_cast hD e he
          have := cost_le (xT E T e) (Dv e) (xT_le_one hC hℓ hr (hFE he)) h3
          have h' := mul_le_mul_of_nonneg_left this hl.le
          have e1 : (ℓ : ℝ) * (12 * (Dv e - xT E T e) / Dv e) =
              12 * ((ℓ : ℝ) * (Dv e - xT E T e) / Dv e) := by ring
          linarith
      _ = 12 * ∑ c, ∑ e ∈ F, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 / Dv e := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [hdist e he, Finset.sum_div]
      _ ≤ 12 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => ?_)) (by norm_num)
          rw [← sum_wv_dev_cov hC hin hU c]
          exact laplace hin (wv M F c) _
  -- Step 2: summing the split costs over the columns
  have hSp := sum_split_cov hC hFE (fun e => 6 + 2 * (xT E T e : ℝ))
  set Sp : Fin r → ℝ := fun c =>
    ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), (6 + 2 * (xT E T e : ℝ))
  set Q : Fin r → ℝ := fun c => 12 * (cntBit M U c true : ℝ) * cntBit M U c false
  have htot : ∑ c, (U.card : ℝ) * Sp c ≤ ∑ c, Q c := by
    rw [← Finset.mul_sum]
    have e1 : ∑ c, Sp c = (ℓ : ℝ) * ∑ e ∈ F, (2 - (xT E T e : ℝ)) * (6 + 2 * xT E T e) := by
      simp only [Sp]; rw [hSp, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => by rw [hxe e]; ring)
    rw [e1]
    have e2 : ∑ c, Q c = (U.card : ℝ) *
        (12 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card) := by
      simp only [Q]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left hstep1 hN.le
  -- Step 3: some column is good
  by_contra hcon
  push Not at hcon
  have hall : ∀ c, Q c ≤ (U.card : ℝ) * Sp c := by
    intro c
    by_cases hA : 0 < cntBit M U c true
    · by_cases hB : 0 < cntBit M U c false
      · exact (hcon c hA hB).le
      · have hB0 : cntBit M U c false = 0 := by omega
        have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he
          have h0 : ∀ y ∈ U, bit M y c = true := by
            intro y hy
            by_contra hy'
            have : 0 < cntBit M U c false := by
              unfold cntBit
              exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
            omega
          rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
        simp only [Q, Sp, hempty, hB0, Finset.sum_empty, Nat.cast_zero, mul_zero, le_refl]
    · have hA0 : cntBit M U c true = 0 := by omega
      have hempty : F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have h0 : ∀ y ∈ U, bit M y c = false := by
          intro y hy
          by_contra hy'
          have : 0 < cntBit M U c true := by
            unfold cntBit
            exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by simpa using hy'⟩⟩
          omega
        rw [h0 _ (hin e he).1, h0 _ (hin e he).2]; simp
      simp only [Q, Sp, hempty, hA0, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul,
        le_refl]
  obtain ⟨c0, hc0⟩ := exists_mem_cov hC hℓ (hFE he0)
  have hten := (ten_iff_cov hC (hFE he0) c0).mpr hc0
  have hA0 : 0 < cntBit M U c0 true := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).1, hten.1⟩⟩
  have hB0 : 0 < cntBit M U c0 false := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).2, hten.2⟩⟩
  have hlt : ∑ c, Q c < ∑ c, (U.card : ℝ) * Sp c :=
    Finset.sum_lt_sum (fun c _ => hall c) ⟨c0, Finset.mem_univ _, hcon c0 hA0 hB0⟩
  linarith

/-! ## Proposition 11 for covers -/

/-- `(2 d_y - T)⁺`, with `d_y` the degree of `y` in the graph. -/
def ppT (E : Finset (α × β)) (T : ℕ) (y : α ⊕ β) : ℤ :=
  max (2 * (hdeg E y : ℤ) - T) 0

/-- `RT(U) = ∑_{e ∈ F(U)} (6 + 2 x_e) - ∑_{y ∈ U} (2 d_y - T)⁺`. -/
noncomputable def RT (E : Finset (α × β)) (T : ℕ) (U : Finset (α ⊕ β)) : ℝ :=
  ∑ e ∈ restrict U E, (6 + 2 * (xT E T e : ℝ)) - ∑ y ∈ U, (ppT E T y : ℝ)

lemma RT_decomp {U S : Finset (α ⊕ β)} (hS : S ⊆ U) :
    RT E T U = RT E T S + RT E T (U \ S) +
      ∑ e ∈ crossing S (restrict U E), (6 + 2 * (xT E T e : ℝ)) := by
  unfold RT
  have h := sum_decomp S (inside_restrict U E) (fun e => 6 + 2 * (xT E T e : ℝ))
  rw [restrict_restrict hS, restrict_restrict (Finset.sdiff_subset (s := U) (t := S))] at h
  have hv := Finset.sum_sdiff (s₁ := S) (s₂ := U) (f := fun y => (ppT E T y : ℝ)) hS
  rw [h, ← hv]
  ring

lemma ppT_ge (y : α ⊕ β) : 2 * (hdeg E y : ℝ) - T ≤ ppT E T y := by
  unfold ppT
  have := le_max_left (2 * (hdeg E y : ℤ) - T) 0
  exact_mod_cast this

lemma ppT_nonneg (y : α ⊕ β) : (0 : ℝ) ≤ ppT E T y := by
  unfold ppT
  have := le_max_right (2 * (hdeg E y : ℤ) - T) 0
  exact_mod_cast this

/-- The pair of endpoints of an edge. -/
lemma pair_boundT (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) {e : α × β} (he : e ∈ E) :
    RT E T {Sum.inl e.1, Sum.inr e.2} ≤
      3 * (({Sum.inl e.1, Sum.inr e.2} : Finset (α ⊕ β)).card : ℝ) *
        logb 2 (nCodes M {Sum.inl e.1, Sum.inr e.2} : ℝ) := by
  have hne : (Sum.inl e.1 : α ⊕ β) ≠ Sum.inr e.2 := Sum.inl_ne_inr
  have hcard : ({Sum.inl e.1, Sum.inr e.2} : Finset (α ⊕ β)).card = 2 :=
    Finset.card_pair hne
  have hcodes : nCodes M {Sum.inl e.1, Sum.inr e.2} = 2 := by
    unfold nCodes
    rw [Finset.image_insert, Finset.image_singleton]
    apply Finset.card_pair
    intro h
    obtain ⟨c, hc⟩ := exists_mem_cov hC hℓ he
    have := (ten_iff_cov hC he c).mpr hc
    rw [h] at this
    rw [this.2] at this
    exact Bool.false_ne_true this.1
  have hres : restrict {Sum.inl e.1, Sum.inr e.2} E = {e} := by
    ext f
    simp only [restrict, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or]
    constructor
    · rintro ⟨-, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨he, rfl, rfl⟩
  rw [hcard, hcodes]
  unfold RT
  rw [hres, Finset.sum_singleton, Finset.sum_pair hne]
  have h1 := ppT_ge (E := E) (T := T) (Sum.inl e.1)
  have h2 := ppT_ge (E := E) (T := T) (Sum.inr e.2)
  have hx : (xT E T e : ℝ) = (hdeg E (.inl e.1) : ℝ) + hdeg E (.inr e.2) - T := by
    unfold xT; push_cast; ring
  rw [Nat.cast_ofNat, logb_self_eq_one (by norm_num)]
  linarith

/-- **Proposition 11 for covers with integral `T`**: `RT(U) ≤ 3 |U| log₂ K(U)`. -/
theorem RT_le (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = T * ℓ) :
    ∀ U : Finset (α ⊕ β), RT E T U ≤ 3 * (U.card : ℝ) * logb 2 (nCodes M U : ℝ) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    set F := restrict U E with hFdef
    have hFE : F ⊆ E := restrict_subset U E
    have hin : Inside U F := inside_restrict U E
    rcases F.eq_empty_or_nonempty with hF | hF
    · unfold RT
      rw [← hFdef, hF, Finset.sum_empty, zero_sub]
      have h1 : 0 ≤ ∑ y ∈ U, (ppT E T y : ℝ) := Finset.sum_nonneg (fun y _ => ppT_nonneg y)
      have h2 : 0 ≤ 3 * (U.card : ℝ) * logb 2 (nCodes M U : ℝ) :=
        mul_nonneg (by positivity) (logb_nat_nonneg _)
      linarith
    by_cases hD : ∀ e ∈ F, 3 ≤ hdeg F (.inl e.1) + hdeg F (.inr e.2)
    · obtain ⟨c, hA, hB, hc⟩ := exists_good_col_cov hC hℓ hr hFE hin hF hD
      set S := U.filter (fun y => bit M y c = true) with hSdef
      have hSU : S ⊆ U := Finset.filter_subset _ _
      have hsd : U \ S = U.filter (fun y => bit M y c = false) := by
        rw [hSdef, ← Finset.filter_not]
        exact Finset.filter_congr (fun y _ => by simp)
      have hcr : crossing S F =
          F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) := by
        unfold crossing
        refine Finset.filter_congr (fun e he => ?_)
        have h := hin e he
        simp only [hSdef, Finset.mem_filter, h.1, h.2, true_and]
        cases bit M (.inl e.1) c <;> cases bit M (.inr e.2) c <;> simp
      have hss1 : S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset hSU]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
        rw [Finset.mem_filter] at hy
        exact ⟨y, hy.1, fun h => by
          rw [(Finset.mem_filter.mp h).2] at hy; exact Bool.noConfusion hy.2⟩
      have hss2 : U \ S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
        exact ⟨y, (Finset.mem_filter.mp hy).1, fun h => (Finset.mem_sdiff.mp h).2 hy⟩
      have i1 := ih S hss1
      have i2 := ih (U \ S) hss2
      have hcodes : nCodes M U = nCodes M S + nCodes M (U \ S) := by
        unfold nCodes
        have hU : U = S ∪ (U \ S) := (Finset.union_sdiff_of_subset hSU).symm
        conv_lhs => rw [hU]
        rw [Finset.image_union, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hw'
        rw [hsd, Finset.mem_filter] at hz
        have hy' := (Finset.mem_filter.mp hy).2
        have := congrFun hyz c
        rw [hz.2, hy'] at this
        exact Bool.noConfusion this
      have hNS : S.card = cntBit M U c true := rfl
      have hNS' : (U \ S).card = cntBit M U c false := by rw [hsd]; rfl
      have hK1 : 0 < nCodes M S := by
        unfold nCodes
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hA
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
      have hK0 : 0 < nCodes M (U \ S) := by
        unfold nCodes
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hB
        rw [← hsd] at hy
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hy⟩
      have hlog := split_log (U \ S).card S.card (nCodes M (U \ S)) (nCodes M S)
        (by rw [hNS']; exact hB) (by rw [hNS]; exact hA) hK0 hK1
      have hcardU : (U.card : ℝ) = (U \ S).card + S.card := by
        have := Finset.card_sdiff_add_card_eq_card hSU
        exact_mod_cast this.symm
      rw [RT_decomp hSU, hcr]
      rw [← hNS, ← hNS'] at hc
      rw [hcodes, hcardU]
      rw [hcardU] at hc
      push_cast
      have hNpos : (0 : ℝ) < (U \ S).card + S.card := by
        have : (0 : ℝ) < S.card := by exact_mod_cast hNS ▸ hA
        positivity
      set Sp := ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c),
        (6 + 2 * (xT E T e : ℝ))
      set a : ℝ := ((U \ S).card : ℝ)
      set b : ℝ := (S.card : ℝ)
      set L : ℝ := logb 2 ((nCodes M (U \ S) : ℝ) + nCodes M S)
      set L0 : ℝ := logb 2 (nCodes M (U \ S) : ℝ)
      set L1 : ℝ := logb 2 (nCodes M S : ℝ)
      have key : (a + b) * (Sp + 3 * b * L1 + 3 * a * L0) ≤ (a + b) * (3 * (a + b) * L) := by
        nlinarith
      have key' := le_of_mul_le_mul_left key hNpos
      have hsum : (nCodes M S : ℝ) + nCodes M (U \ S) = nCodes M (U \ S) + nCodes M S := by ring
      rw [hsum]
      linarith
    · push Not at hD
      obtain ⟨e, he, hDe⟩ := hD
      have ha1 := hdeg_pos_inl (F := F) he
      have hb1 := hdeg_pos_inr (F := F) he
      have ha : hdeg F (.inl e.1) = 1 := by omega
      have hb : hdeg F (.inr e.2) = 1 := by omega
      set S : Finset (α ⊕ β) := {Sum.inl e.1, Sum.inr e.2} with hSdef
      have hSU : S ⊆ U := by
        intro y hy
        rw [hSdef, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (hin e he).1
        · exact (hin e he).2
      have honly1 : ∀ f ∈ F, f.1 = e.1 → f = e := by
        intro f hf hf1
        rw [hdeg_inl, Finset.card_eq_one] at ha
        obtain ⟨g, hg⟩ := ha
        have h1 : f ∈ F.filter (fun x => x.1 = e.1) := Finset.mem_filter.mpr ⟨hf, hf1⟩
        have h2 : e ∈ F.filter (fun x => x.1 = e.1) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [hg, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      have honly2 : ∀ f ∈ F, f.2 = e.2 → f = e := by
        intro f hf hf2
        rw [hdeg_inr, Finset.card_eq_one] at hb
        obtain ⟨g, hg⟩ := hb
        have h1 : f ∈ F.filter (fun x => x.2 = e.2) := Finset.mem_filter.mpr ⟨hf, hf2⟩
        have h2 : e ∈ F.filter (fun x => x.2 = e.2) := Finset.mem_filter.mpr ⟨he, rfl⟩
        rw [hg, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      have hcr : crossing S F = ∅ := by
        unfold crossing
        rw [Finset.filter_eq_empty_iff]
        intro f hf
        simp only [hSdef, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, or_false, false_or, not_not]
        constructor
        · intro h1; rw [honly1 f hf h1]
        · intro h2; rw [honly2 f hf h2]
      have hss : U \ S ⊂ U := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨_, (hin e he).1, fun h => (Finset.mem_sdiff.mp h).2
          (by rw [hSdef]; exact Finset.mem_insert_self _ _)⟩
      have i2 := ih (U \ S) hss
      have hpair := pair_boundT (T := T) hC hℓ (hFE he)
      rw [← hSdef] at hpair
      rw [RT_decomp hSU, hcr, Finset.sum_empty, add_zero]
      have := rhs_superadd (M := M) hSU
      linarith

/-! ## The whole vertex set -/

lemma sum_hdeg_inl_edges (E : Finset (α × β)) :
    ∑ e ∈ E, (hdeg E (.inl e.1) : ℝ) = ∑ a : α, (hdeg E (.inl a) : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := univ) (g := fun e => e.1)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.sum_const, ← hdeg_inl, nsmul_eq_mul]
  ring

lemma sum_hdeg_inr_edges (E : Finset (α × β)) :
    ∑ e ∈ E, (hdeg E (.inr e.2) : ℝ) = ∑ b : β, (hdeg E (.inr b) : ℝ) ^ 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := E) (t := univ) (g := fun e => e.2)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.mp he).2]),
    Finset.sum_const, ← hdeg_inr, nsmul_eq_mul]
  ring

lemma sum_hdeg_inl (E : Finset (α × β)) : ∑ a : α, (hdeg E (.inl a) : ℝ) = E.card := by
  have := Finset.card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun e => e.1)
    (fun _ _ => Finset.mem_univ _)
  rw [this]
  push_cast
  exact Finset.sum_congr rfl (fun a _ => by rw [hdeg_inl])

lemma sum_hdeg_inr (E : Finset (α × β)) : ∑ b : β, (hdeg E (.inr b) : ℝ) = E.card := by
  have := Finset.card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun e => e.2)
    (fun _ _ => Finset.mem_univ _)
  rw [this]
  push_cast
  exact Finset.sum_congr rfl (fun b _ => by rw [hdeg_inr])

/-- If `T v ≤ 4 |E|`, then `RT(all vertices) ≥ 3 T v / 2` (inequality (4)). This is a statement
about the graph alone. -/
theorem RT_univ_ge (hsize : T * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    3 * (T : ℝ) * (Fintype.card α + Fintype.card β) ≤ 2 * RT E T univ := by
  have hres : restrict (univ : Finset (α ⊕ β)) E = E := by
    unfold restrict; exact Finset.filter_true_of_mem (fun e _ => ⟨mem_univ _, mem_univ _⟩)
  unfold RT
  rw [hres]
  have hpp : ∀ y : α ⊕ β, 2 * (ppT E T y : ℝ) ≤
      (2 * (hdeg E y : ℝ) - T) ^ 2 + (2 * (hdeg E y : ℝ) - T) := by
    intro y
    have hz : 2 * ppT E T y ≤ (2 * (hdeg E y : ℤ) - T) ^ 2 + (2 * (hdeg E y : ℤ) - T) := by
      unfold ppT
      rcases le_total 0 (2 * (hdeg E y : ℤ) - T) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h]; nlinarith
    exact_mod_cast hz
  have hppsum : 2 * ∑ y : α ⊕ β, (ppT E T y : ℝ) ≤
      ∑ y : α ⊕ β, ((2 * (hdeg E y : ℝ) - T) ^ 2 + (2 * (hdeg E y : ℝ) - T)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun y _ => hpp y)
  rw [Fintype.sum_sum_type
    (f := fun y => ((2 * (hdeg E y : ℝ) - T) ^ 2 + (2 * (hdeg E y : ℝ) - T)))] at hppsum
  have hx : ∑ e ∈ E, (6 + 2 * (xT E T e : ℝ)) =
      6 * E.card + 2 * (∑ a : α, (hdeg E (.inl a) : ℝ) ^ 2 +
        ∑ b : β, (hdeg E (.inr b) : ℝ) ^ 2 - E.card * T) := by
    have : ∀ e ∈ E, (6 + 2 * (xT E T e : ℝ)) =
        6 + 2 * ((hdeg E (.inl e.1) : ℝ) + hdeg E (.inr e.2) - T) :=
      fun e _ => by unfold xT; push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_hdeg_inl_edges, sum_hdeg_inr_edges]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hx]
  have e1 := sum_hdeg_inl E
  have e2 := sum_hdeg_inr E
  have expand : ∑ a : α, ((2 * (hdeg E (.inl a) : ℝ) - T) ^ 2 + (2 * (hdeg E (.inl a) : ℝ) - T)) +
      ∑ b : β, ((2 * (hdeg E (.inr b) : ℝ) - T) ^ 2 + (2 * (hdeg E (.inr b) : ℝ) - T)) =
      4 * (∑ a : α, (hdeg E (.inl a) : ℝ) ^ 2 + ∑ b : β, (hdeg E (.inr b) : ℝ) ^ 2) -
        (4 * T - 2) * (∑ a : α, (hdeg E (.inl a) : ℝ) + ∑ b : β, (hdeg E (.inr b) : ℝ)) +
        ((T : ℝ) ^ 2 - T) * (Fintype.card α + Fintype.card β) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_sq]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [expand, e1, e2] at hppsum
  have hs : (T : ℝ) * (Fintype.card α + Fintype.card β) ≤ 4 * E.card := by exact_mod_cast hsize
  have ht : (0 : ℝ) ≤ T := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs ht]

/-- **Theorem 3(a) for bipartite graphs and integral `T`.** If `M` is an `ℓ`-fold cover of `E`
by `r = T ℓ` induced matchings and `T v ≤ 4 |E|`, `|E| > 0`, then `T ≤ 2 log₂ v`. -/
theorem bipartite_cover_exact (hC : IsInducedCover E ℓ M) (hℓ : 0 < ℓ) (hr : r = T * ℓ)
    (hpos : 0 < E.card) (hsize : T * (Fintype.card α + Fintype.card β) ≤ 4 * E.card) :
    (T : ℝ) ≤ 2 * logb 2 (Fintype.card α + Fintype.card β) := by
  have h1 := RT_univ_ge (E := E) hsize
  have h2 := RT_le hC hℓ hr (univ : Finset (α ⊕ β))
  rw [Finset.card_univ, Fintype.card_sum] at h2
  set v : ℕ := Fintype.card α + Fintype.card β with hv
  have hvpos : 0 < v := by
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨e.1⟩
    omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hK : nCodes M (univ : Finset (α ⊕ β)) ≤ v := by
    unfold nCodes
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_sum]
  have hK0 : 0 < nCodes M (univ : Finset (α ⊕ β)) := by
    unfold nCodes
    obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl e.1))⟩
  have hlog : logb 2 (nCodes M (univ : Finset (α ⊕ β)) : ℝ) ≤ logb 2 (v : ℝ) :=
    logb_le_logb_of_le (by norm_num) (by exact_mod_cast hK0) (by exact_mod_cast hK)
  have hcast : ((v : ℕ) : ℝ) = (Fintype.card α : ℝ) + Fintype.card β := by simp [hv]
  rw [← hcast]
  rw [← hcast] at h1
  have h3 : 3 * (T : ℝ) * v ≤ 6 * v * logb 2 (v : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 6 * v by positivity)
    nlinarith
  have h4 : (v : ℝ) * (3 * T) ≤ v * (6 * logb 2 (v : ℝ)) := by linarith
  have := le_of_mul_le_mul_left h4 hvr
  linarith

end InducedMatchingCovers

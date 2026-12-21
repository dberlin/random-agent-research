import Mathlib
import Basic
import Numeric
import Split

/-!
# The swap identity and the good column

Let `U` be a set of vertices and `F` a set of edges of the graph with both endpoints in `U`.
`hdeg F y` is the degree of `y` in `F`. For a class `c`, `fl M F c y` says that `y` is an endpoint
of an edge of `F` in class `c`, and `W M F c y` is the code bit `bit M y c` flipped exactly at
such vertices.

* `card_W_true`: the flip preserves the number of ones of every column on `U` (each edge of `F`
  in class `c` exchanges a `1` on its left end with a `0` on its right end).
* `card_W_ne`: for an edge `e` of `F`, the modified codes of its endpoints differ in exactly
  `hdeg (left end) + hdeg (right end) - xe e` coordinates. This uses inducedness.
* `laplace`: for any real function `g` on the vertices and any `m`,
  `∑_{e ∈ F} (g u - g w)² / (hdeg u + hdeg w) ≤ ∑_{y ∈ U} (g y - m)²` (weighted Cauchy–Schwarz).
* `exists_good_col`: if `F` is nonempty and every edge of `F` has `hdeg u + hdeg w ≥ 3`, some
  column `c` takes both values on `U` and the edges of `F` split at `c` satisfy
  `|U| · ∑ (6 + 2 xe e) ≤ 12 A B`, where `A`, `B` are the numbers of ones and zeros of the column.
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

/-- Degree of a vertex in a set of edges `F`. -/
def hdeg (F : Finset (α × β)) (y : α ⊕ β) : ℕ :=
  (F.filter (fun e => Sum.inl e.1 = y ∨ Sum.inr e.2 = y)).card

lemma hdeg_inl (F : Finset (α × β)) (a : α) :
    hdeg F (.inl a) = (F.filter (fun e => e.1 = a)).card := by
  unfold hdeg
  congr 1
  exact Finset.filter_congr (fun e _ => by simp)

lemma hdeg_inr (F : Finset (α × β)) (b : β) :
    hdeg F (.inr b) = (F.filter (fun e => e.2 = b)).card := by
  unfold hdeg
  congr 1
  exact Finset.filter_congr (fun e _ => by simp)

open Classical in
/-- `fl M F c y`: the vertex `y` is an endpoint of an edge of `F` in class `c`. -/
noncomputable def fl (M : Fin t → Finset (α × β)) (F : Finset (α × β)) (c : Fin t) :
    α ⊕ β → Bool
  | .inl a => decide (∃ e ∈ F, e ∈ M c ∧ e.1 = a)
  | .inr b => decide (∃ e ∈ F, e ∈ M c ∧ e.2 = b)

/-- The modified code: `bit M y c` flipped where `fl M F c y` holds. -/
noncomputable def W (M : Fin t → Finset (α × β)) (F : Finset (α × β)) (c : Fin t)
    (y : α ⊕ β) : Bool :=
  xor (bit M y c) (fl M F c y)

lemma fl_inl {F : Finset (α × β)} {c : Fin t} {a : α} :
    fl M F c (.inl a) = true ↔ ∃ e ∈ F, e ∈ M c ∧ e.1 = a := by
  classical
  simp [fl]

lemma fl_inr {F : Finset (α × β)} {c : Fin t} {b : β} :
    fl M F c (.inr b) = true ↔ ∃ e ∈ F, e ∈ M c ∧ e.2 = b := by
  classical
  simp [fl]

/-- At most one edge of a class meets a left vertex. -/
lemma card_cls_inl (hP : IsInducedPartition E M) (F : Finset (α × β)) (c : Fin t) (a : α) :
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
      exact hP.matching c f hfc e hec (Or.inl (hfa.trans hea.symm))
    · rintro rfl; exact ⟨⟨he, hec⟩, hea⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hea
    rw [Finset.mem_filter] at he
    exact h (fl_inl.mpr ⟨e, he.1, he.2, hea⟩)

/-- At most one edge of a class meets a right vertex. -/
lemma card_cls_inr (hP : IsInducedPartition E M) (F : Finset (α × β)) (c : Fin t) (b : β) :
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
      exact hP.matching c f hfc e hec (Or.inr (hfb.trans heb.symm))
    · rintro rfl; exact ⟨⟨he, hec⟩, heb⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he heb
    rw [Finset.mem_filter] at he
    exact h (fl_inr.mpr ⟨e, he.1, he.2, heb⟩)

/-- The degree of a left vertex in `F` is the number of classes with an edge of `F` at it. -/
lemma hdeg_inl_eq (hP : IsInducedPartition E M) {F : Finset (α × β)} (hFE : F ⊆ E) (a : α) :
    hdeg F (.inl a) = (univ.filter (fun c => fl M F c (.inl a) = true)).card := by
  rw [hdeg_inl]
  have hE : F.filter (fun e => e.1 = a) =
      univ.biUnion (fun c => (F.filter (fun e => e ∈ M c)).filter (fun e => e.1 = a)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨c, hc, -⟩ := hP.part e (hFE he)
      exact ⟨c, ⟨he, hc⟩, h⟩
    · rintro ⟨c, ⟨he, _⟩, h⟩
      exact ⟨he, h⟩
  rw [hE, Finset.card_biUnion]
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun c _ => card_cls_inl hP F c a)
  · intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter, Finset.mem_filter] at he he'
    exact hcc' (mem_class_unique hP he.1.2 he'.1.2)

/-- The degree of a right vertex in `F` is the number of classes with an edge of `F` at it. -/
lemma hdeg_inr_eq (hP : IsInducedPartition E M) {F : Finset (α × β)} (hFE : F ⊆ E) (b : β) :
    hdeg F (.inr b) = (univ.filter (fun c => fl M F c (.inr b) = true)).card := by
  rw [hdeg_inr]
  have hE : F.filter (fun e => e.2 = b) =
      univ.biUnion (fun c => (F.filter (fun e => e ∈ M c)).filter (fun e => e.2 = b)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨c, hc, -⟩ := hP.part e (hFE he)
      exact ⟨c, ⟨he, hc⟩, h⟩
    · rintro ⟨c, ⟨he, _⟩, h⟩
      exact ⟨he, h⟩
  rw [hE, Finset.card_biUnion]
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun c _ => card_cls_inr hP F c b)
  · intro c _ c' _ hcc'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    rw [Finset.mem_filter, Finset.mem_filter] at he he'
    exact hcc' (mem_class_unique hP he.1.2 he'.1.2)

/-! ## Column counts are preserved -/

/-- The change of the indicator of a column bit at `y`, written as a count of edges. -/
lemma W_sub_bit (hP : IsInducedPartition E M) {F : Finset (α × β)} (c : Fin t) (y : α ⊕ β) :
    ((if W M F c y = true then 1 else 0 : ℤ) - if bit M y c = true then 1 else 0) =
      (((F.filter (fun e => e ∈ M c)).filter (fun e => Sum.inr e.2 = y)).card : ℤ) -
        ((F.filter (fun e => e ∈ M c)).filter (fun e => Sum.inl e.1 = y)).card := by
  cases y with
  | inl a =>
    have h1 : (F.filter (fun e => e ∈ M c)).filter (fun e : α × β => Sum.inr e.2 = Sum.inl a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; simp
    have h2 : (F.filter (fun e => e ∈ M c)).filter (fun e : α × β => (Sum.inl e.1 : α ⊕ β) = Sum.inl a) =
        (F.filter (fun e => e ∈ M c)).filter (fun e => e.1 = a) := by
      ext f; simp
    rw [h1, h2, card_cls_inl hP F c a]
    have hb : fl M F c (.inl a) = true → bit M (.inl a) c = true := by
      intro h
      obtain ⟨e, -, hec, hea⟩ := fl_inl.mp h
      exact bit_inl_true.mpr ⟨e, hec, hea⟩
    unfold W
    cases hf : fl M F c (.inl a) <;> cases hbit : bit M (.inl a) c <;> simp_all
  | inr b =>
    have h1 : (F.filter (fun e => e ∈ M c)).filter (fun e : α × β => Sum.inl e.1 = Sum.inr b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro e _; simp
    have h2 : (F.filter (fun e => e ∈ M c)).filter (fun e : α × β => (Sum.inr e.2 : α ⊕ β) = Sum.inr b) =
        (F.filter (fun e => e ∈ M c)).filter (fun e => e.2 = b) := by
      ext f; simp
    rw [h1, h2, card_cls_inr hP F c b]
    have hb : fl M F c (.inr b) = true → bit M (.inr b) c = false := by
      intro h
      obtain ⟨e, -, hec, heb⟩ := fl_inr.mp h
      exact bit_inr_false.mpr ⟨e, hec, heb⟩
    unfold W
    cases hf : fl M F c (.inr b) <;> cases hbit : bit M (.inr b) c <;> simp_all

/-- The flip preserves the number of ones of every column on `U`. -/
theorem card_W_true (hP : IsInducedPartition E M) {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hin : Inside U F) (c : Fin t) :
    (U.filter (fun y => W M F c y = true)).card = (U.filter (fun y => bit M y c = true)).card := by
  have key : (∑ y ∈ U, ((if W M F c y = true then 1 else 0 : ℤ) -
      if bit M y c = true then 1 else 0)) = 0 := by
    rw [Finset.sum_congr rfl (fun y _ => W_sub_bit hP (F := F) c y), Finset.sum_sub_distrib]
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

/-! ## The distance identity -/

lemma bool_identity (p q s r : Bool) (z : Prop) [Decidable z] (h1 : s = true → p = true)
    (h2 : r = true → q = false) (h3 : p = true → q = false → z) (h4 : z → s = true ∧ r = true) :
    (if xor p s ≠ xor q r then (1 : ℤ) else 0) =
      (if p ≠ q then 1 else 0) + (if s = true then 1 else 0) + (if r = true then 1 else 0) -
        2 * (if z then 1 else 0) := by
  by_cases hz : z
  · obtain ⟨hs, hr⟩ := h4 hz
    subst hs; subst hr
    have hp := h1 rfl
    have hq := h2 rfl
    subst hp; subst hq
    simp [hz]
  · have h3' : ¬ (p = true ∧ q = false) := fun h => hz (h3 h.1 h.2)
    simp only [hz, ite_false, mul_zero, sub_zero]
    clear h3 h4
    revert h1 h2 h3'
    cases p <;> cases q <;> cases s <;> cases r <;> decide

/-- For an edge `e` of `F`, the modified codes of its endpoints differ in exactly
`hdeg (left end) + hdeg (right end) - xe e` coordinates. -/
theorem card_W_ne (hP : IsInducedPartition E M) {F : Finset (α × β)} (hFE : F ⊆ E)
    {e : α × β} (he : e ∈ F) :
    ((univ.filter (fun c => W M F c (.inl e.1) ≠ W M F c (.inr e.2))).card : ℤ) =
      hdeg F (.inl e.1) + hdeg F (.inr e.2) - xe M e := by
  obtain ⟨c0, hc0, -⟩ := hP.part e (hFE he)
  have hpt : ∀ c, (if W M F c (.inl e.1) ≠ W M F c (.inr e.2) then (1 : ℤ) else 0) =
      (if bit M (.inl e.1) c ≠ bit M (.inr e.2) c then 1 else 0) +
      (if fl M F c (.inl e.1) = true then 1 else 0) +
      (if fl M F c (.inr e.2) = true then 1 else 0) - 2 * (if c = c0 then 1 else 0) := by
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
      exact mem_class_unique hP ((ten_iff hP (hFE he) c).mp ⟨hp, hq⟩) hc0
    · rintro rfl
      exact ⟨fl_inl.mpr ⟨e, he, hc0, rfl⟩, fl_inr.mpr ⟨e, he, hc0, rfl⟩⟩
  have hsum := Finset.sum_congr rfl (fun c (_ : c ∈ (univ : Finset (Fin t))) => hpt c)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at hsum
  have h1 : (univ.filter (fun x : Fin t => x = c0)).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨c0, by ext; simp⟩
  rw [h1] at hsum
  rw [hsum, hdeg_inl_eq hP hFE, hdeg_inr_eq hP hFE]
  have hn := nsplit_eq hP (hFE he)
  unfold nsplit at hn
  push_cast
  linarith

/-! ## Weighted Cauchy–Schwarz -/

lemma edge_cs (a b h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    (a - b) ^ 2 / (h + k) ≤ a ^ 2 / h + b ^ 2 / k := by
  rw [div_add_div _ _ (ne_of_gt hh) (ne_of_gt hk), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (a * k + b * h), mul_pos hh hk]

lemma hdeg_pos_inl {F : Finset (α × β)} {e : α × β} (he : e ∈ F) : 0 < hdeg F (.inl e.1) := by
  rw [hdeg_inl]
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩

lemma hdeg_pos_inr {F : Finset (α × β)} {e : α × β} (he : e ∈ F) : 0 < hdeg F (.inr e.2) := by
  rw [hdeg_inr]
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩

/-- Weighted Cauchy–Schwarz on the edges of `F`. -/
theorem laplace {U : Finset (α ⊕ β)} {F : Finset (α × β)} (hin : Inside U F)
    (g : α ⊕ β → ℝ) (m : ℝ) :
    ∑ e ∈ F, (g (.inl e.1) - g (.inr e.2)) ^ 2 / ((hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2))
      ≤ ∑ y ∈ U, (g y - m) ^ 2 := by
  set φ : α ⊕ β → ℝ := fun y => (g y - m) ^ 2 / hdeg F y
  have h1 : ∀ e ∈ F, (g (.inl e.1) - g (.inr e.2)) ^ 2 /
      ((hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2)) ≤ φ (.inl e.1) + φ (.inr e.2) := by
    intro e he
    have := edge_cs (g (.inl e.1) - m) (g (.inr e.2) - m) (hdeg F (.inl e.1))
      (hdeg F (.inr e.2)) (by exact_mod_cast hdeg_pos_inl he) (by exact_mod_cast hdeg_pos_inr he)
    simpa [φ] using this
  have h2 : ∀ e ∈ F, φ (.inl e.1) + φ (.inr e.2) =
      ∑ y ∈ U, if (Sum.inl e.1 = y ∨ Sum.inr e.2 = y) then φ y else 0 := by
    intro e he
    have hsplit : ∀ y : α ⊕ β, (if (Sum.inl e.1 = y ∨ Sum.inr e.2 = y) then φ y else 0) =
        (if Sum.inl e.1 = y then φ y else 0) + (if Sum.inr e.2 = y then φ y else 0) := by
      intro y
      by_cases hl : Sum.inl e.1 = y
      · subst hl; simp
      · by_cases hr : Sum.inr e.2 = y
        · subst hr; simp
        · simp [hl, hr]
    rw [Finset.sum_congr rfl (fun y _ => hsplit y), Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [(hin e he).1, (hin e he).2, ite_true]
  calc ∑ e ∈ F, (g (.inl e.1) - g (.inr e.2)) ^ 2 /
        ((hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2))
      ≤ ∑ e ∈ F, (φ (.inl e.1) + φ (.inr e.2)) := Finset.sum_le_sum h1
    _ = ∑ e ∈ F, ∑ y ∈ U, if (Sum.inl e.1 = y ∨ Sum.inr e.2 = y) then φ y else 0 :=
        Finset.sum_congr rfl h2
    _ = ∑ y ∈ U, (hdeg F y : ℝ) * φ y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ ∑ y ∈ U, (g y - m) ^ 2 := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        simp only [φ]
        rcases Nat.eq_zero_or_pos (hdeg F y) with h | h
        · rw [h]; simp only [Nat.cast_zero, zero_mul]; positivity
        · have : (0 : ℝ) < hdeg F y := by exact_mod_cast h
          rw [mul_div_cancel₀ _ (ne_of_gt this)]

/-! ## The good column -/

/-- Indicator of the modified bit, as a real number. -/
noncomputable def wv (M : Fin t → Finset (α × β)) (F : Finset (α × β)) (c : Fin t)
    (y : α ⊕ β) : ℝ :=
  if W M F c y = true then 1 else 0

lemma sum_wv_dev (hP : IsInducedPartition E M) {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hin : Inside U F) (hU : 0 < U.card) (c : Fin t) :
    ∑ y ∈ U, (wv M F c y - (cntBit M U c true : ℝ) / U.card) ^ 2 =
      (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
  have hN : (0 : ℝ) < U.card := by exact_mod_cast hU
  set N : ℝ := (U.card : ℝ)
  set A : ℝ := (cntBit M U c true : ℝ)
  have hsum : ∑ y ∈ U, wv M F c y = A := by
    unfold wv
    rw [Finset.sum_boole]
    simp only [A, cntBit]
    exact_mod_cast card_W_true hP hin c
  have hpt : ∀ y ∈ U, (wv M F c y - A / N) ^ 2 = wv M F c y * (1 - 2 * (A / N)) + (A / N) ^ 2 := by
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

/-- The edge-cost comparison: for an integer `x ≤ 1` and `D ≥ 3`,
`(2 - x)(6 + 2x) ≤ 12 (D - x) / D`. -/
lemma cost_le (x : ℤ) (D : ℝ) (hx : x ≤ 1) (hD : 3 ≤ D) :
    (2 - (x : ℝ)) * (6 + 2 * x) ≤ 12 * (D - x) / D := by
  rw [le_div_iff₀ (by linarith)]
  rcases lt_trichotomy x 0 with h | h | h
  · have h' : (x : ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
    have hx1 : 0 ≤ (x : ℝ) * (1 + x) := by nlinarith
    nlinarith [mul_nonneg hx1 (show (0 : ℝ) ≤ D by linarith)]
  · subst h; simp; nlinarith
  · have : x = 1 := by omega
    subst this; norm_num; nlinarith

/-- The good column. -/
theorem exists_good_col (hP : IsInducedPartition E M) {U : Finset (α ⊕ β)} {F : Finset (α × β)}
    (hFE : F ⊆ E) (hin : Inside U F) (hne : F.Nonempty)
    (hD : ∀ e ∈ F, 3 ≤ hdeg F (.inl e.1) + hdeg F (.inr e.2)) :
    ∃ c, 0 < cntBit M U c true ∧ 0 < cntBit M U c false ∧
      (U.card : ℝ) * ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c),
        (6 + 2 * (xe M e : ℝ)) ≤ 12 * cntBit M U c true * cntBit M U c false := by
  obtain ⟨e0, he0⟩ := hne
  have hU : 0 < U.card := Finset.card_pos.mpr ⟨_, (hin e0 he0).1⟩
  have hN : (0 : ℝ) < U.card := by exact_mod_cast hU
  set Dv : α × β → ℝ := fun e => (hdeg F (.inl e.1) : ℝ) + hdeg F (.inr e.2)
  -- Step 1: the edge costs against the modified distances
  have hdist : ∀ e ∈ F, (Dv e - xe M e) =
      ∑ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 := by
    intro e he
    have h := card_W_ne hP hFE he
    have hpt : ∀ c, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 =
        if W M F c (.inl e.1) ≠ W M F c (.inr e.2) then 1 else 0 := by
      intro c
      unfold wv
      cases W M F c (.inl e.1) <;> cases W M F c (.inr e.2) <;> simp
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_boole]
    simp only [Dv]
    have : (((univ.filter (fun c => W M F c (.inl e.1) ≠ W M F c (.inr e.2))).card : ℤ) : ℝ) =
        (((hdeg F (.inl e.1) + hdeg F (.inr e.2) : ℤ) - xe M e : ℤ) : ℝ) := by
      rw [h]
    push_cast at this
    linarith
  have hstep1 : ∑ e ∈ F, (2 - (xe M e : ℝ)) * (6 + 2 * xe M e) ≤
      12 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
    calc ∑ e ∈ F, (2 - (xe M e : ℝ)) * (6 + 2 * xe M e)
        ≤ ∑ e ∈ F, 12 * ((Dv e - xe M e) / Dv e) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have h3 : (3 : ℝ) ≤ Dv e := by simp only [Dv]; exact_mod_cast hD e he
          have := cost_le (xe M e) (Dv e) (xe_le_one hP (hFE he)) h3
          rw [mul_div_assoc'] ; exact this
      _ = 12 * ∑ c, ∑ e ∈ F, (wv M F c (.inl e.1) - wv M F c (.inr e.2)) ^ 2 / Dv e := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [hdist e he, Finset.sum_div]
      _ ≤ 12 * ∑ c, (cntBit M U c true : ℝ) * cntBit M U c false / U.card := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => ?_)) (by norm_num)
          rw [← sum_wv_dev hP hin hU c]
          exact laplace hin (wv M F c) _
  -- Step 2: summing the split costs over the columns
  have hSp := sum_split hP hFE (fun e => 6 + 2 * (xe M e : ℝ))
  set Sp : Fin t → ℝ := fun c =>
    ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), (6 + 2 * (xe M e : ℝ))
  set Q : Fin t → ℝ := fun c => 12 * (cntBit M U c true : ℝ) * cntBit M U c false
  have htot : ∑ c, (U.card : ℝ) * Sp c ≤ ∑ c, Q c := by
    rw [← Finset.mul_sum]
    have e1 : ∑ c, Sp c = ∑ e ∈ F, (2 - (xe M e : ℝ)) * (6 + 2 * xe M e) := by
      simp only [Sp]; rw [hSp]
      exact Finset.sum_congr rfl (fun e _ => by ring)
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
  obtain ⟨c0, hc0, -⟩ := hP.part e0 (hFE he0)
  have hten := (ten_iff hP (hFE he0) c0).mpr hc0
  have hA0 : 0 < cntBit M U c0 true := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).1, hten.1⟩⟩
  have hB0 : 0 < cntBit M U c0 false := by
    unfold cntBit
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨(hin e0 he0).2, hten.2⟩⟩
  have hlt : ∑ c, Q c < ∑ c, (U.card : ℝ) * Sp c :=
    Finset.sum_lt_sum (fun c _ => hall c) ⟨c0, Finset.mem_univ _, hcon c0 hA0 hB0⟩
  linarith

end InducedMatchingCovers

import Mathlib

/-!
# Promised intersection recovery on layers (Section 7)

We prove the side-information decoding criterion, the prefix dichotomy (including the cost
cap on the list of names), and progress of the light-label step. The estimate in the second
branch is supplied by the bounded-difference lemma in the paper; its construction and the
communication tree are not formalized here.
-/

namespace IntersectionProtocol.Layer

open Finset

/-- A proper colouring of the difference graph distinguishes all points compatible with
one side-information vector. -/
theorem decode_unique {G C : Type*} [AddCommGroup G] (box E : Set G) (colour : G → C)
    (proper : ∀ x ∈ box, ∀ y ∈ box, x ≠ y → (∃ e ∈ E, ∃ f ∈ E, x - y = e - f) →
      colour x ≠ colour y) (a b : G) (ha : a ∈ box) (hd : a - b ∈ E) :
    ∃! x, x ∈ box ∧ x - b ∈ E ∧ colour x = colour a := by
  refine ⟨a, ⟨ha, hd, rfl⟩, ?_⟩
  rintro x ⟨hx, he, hc⟩
  by_contra h
  exact proper x hx a ha h ⟨x - b, he, a - b, hd, by abel⟩ hc

variable {α : Type*} [DecidableEq α]

noncomputable def mass (w : α → ℝ) (U : Finset α) : ℝ := ∑ x ∈ U, w x

noncomputable def score (w : α → ℝ) (X Y : Finset α) : ℝ :=
  mass w X - (1 - mass w Y)

section Prefix

variable [Fintype α]

/-- The correction term is exactly the mass missed by both players. -/
theorem score_eq (w : α → ℝ) (X Y : Finset α) (hw : mass w univ = 1) :
    score w X Y = mass w (X ∩ Y) - mass w (X ∪ Y)ᶜ := by
  have h := sum_add_sum_compl (X ∪ Y) w
  have hu := sum_union_inter (s₁ := X) (s₂ := Y) (f := w)
  unfold score mass at *
  linarith

theorem missing_card (X Y : Finset α) (k g : ℕ) (hx : X.card = k) (hy : Y.card = k)
    (hg : Fintype.card α = 2 * k + g) : (X ∪ Y)ᶜ.card = g + (X ∩ Y).card := by
  rw [card_compl]
  have := card_union_add_card_inter X Y
  omega

/-- Bob's lower estimate of the signed sum, from Alice's integer and his local sum. -/
noncomputable def lower (I : Finset (Finset α)) (w : Finset α → α → ℝ) (X Y : Finset α) : ℝ :=
  (⌊4 * ∑ S ∈ I, mass (w S) X⌋ : ℤ) / (4 : ℝ) - ∑ S ∈ I, (1 - mass (w S) Y)

omit [DecidableEq α] [Fintype α] in
theorem lower_bounds (I : Finset (Finset α)) (w : Finset α → α → ℝ) (X Y : Finset α) :
    lower I w X Y ≤ ∑ S ∈ I, score (w S) X Y ∧
    ∑ S ∈ I, score (w S) X Y < lower I w X Y + 1 / 4 := by
  have lo := Int.floor_le (4 * ∑ S ∈ I, mass (w S) X)
  have hi := Int.lt_floor_add_one (4 * ∑ S ∈ I, mass (w S) X)
  simp only [score, lower, sum_sub_distrib]
  constructor <;> linarith

/-- Bob filters estimates by containment in his *whole* set. -/
noncomputable def names (I : Finset (Finset α)) (est : Finset α → ℝ) (Y : Finset α) :=
  I.filter fun S => 3 / 4 ≤ est S ∧ S ⊆ Y

/-- The load `P` is needed at the actual truth. The missing-set bound `N` is needed only
on small sets, and is never applied to the missing set on a positive instance. The size
hypothesis allows ties across the cut. -/
theorem prefix_test (I : Finset (Finset α)) (w : Finset α → α → ℝ) (X Y : Finset α)
    (k g L : ℕ) (P N : ℝ) (hx : X.card = k) (hy : Y.card = k) (hg : Fintype.card α = 2 * k + g)
    (hsize : ∀ S ∈ I, L ≤ S.card) (hout : X ∩ Y ∉ I → (X ∩ Y).card ≤ L)
    (hw : ∀ S ∈ I, ∀ x, 0 ≤ w S x) (htot : ∀ S ∈ I, mass (w S) univ = 1)
    (hsupp : ∀ S ∈ I, mass (w S) S = 1)
    (hP : ∑ S ∈ I, mass (w S) (X ∩ Y) ≤ P)
    (hN : ∀ U : Finset α, U.card ≤ g + L → ∑ S ∈ I, mass (w S) U ≤ N) :
    (lower I w X Y < -N - 1 / 4 → X ∩ Y ∈ I) ∧
    (-N - 1 / 4 ≤ lower I w X Y →
      ∑ S ∈ I, |score (w S) X Y| ≤ 2 * P + N + 1 ∧
      ∀ est : Finset α → ℝ, (∀ S ∈ I, |est S - score (w S) X Y| < 1 / 8) →
        ((names I est Y).card : ℝ) ≤ 2 * P ∧
        ((∃ S ∈ names I est Y, S ⊆ X) ↔ X ∩ Y ∈ I)) := by
  have nn (S) (hS : S ∈ I) (U) : 0 ≤ mass (w S) U := sum_nonneg fun x _ => hw S hS x
  have bound (S) (hS : S ∈ I) : score (w S) X Y ≤ mass (w S) (X ∩ Y) := by
    rw [score_eq _ _ _ (htot S hS)]
    exact sub_le_self _ (nn S hS _)
  obtain ⟨hlo, hhi⟩ := lower_bounds I w X Y
  constructor
  · intro hneg
    by_contra hmiss
    have hm := hN (X ∪ Y)ᶜ (by rw [missing_card X Y k g hx hy hg]; exact Nat.add_le_add_left (hout hmiss) _)
    have hsum : ∑ S ∈ I, -(mass (w S) (X ∪ Y)ᶜ) ≤ ∑ S ∈ I, score (w S) X Y := by
      refine sum_le_sum fun S hS => ?_
      rw [score_eq _ _ _ (htot S hS)]
      linarith [nn S hS (X ∩ Y)]
    rw [sum_neg_distrib] at hsum
    linarith
  intro hnormal
  constructor
  · have hsum : ∑ S ∈ I, |score (w S) X Y| ≤
        ∑ S ∈ I, (2 * mass (w S) (X ∩ Y) - score (w S) X Y) := by
      refine sum_le_sum fun S hS => ?_
      exact abs_le.mpr ⟨by linarith [nn S hS (X ∩ Y)], by linarith [bound S hS]⟩
    rw [sum_sub_distrib, ← mul_sum] at hsum
    linarith
  intro est herr
  have hsub : names I est Y ⊆ I := filter_subset _ _
  constructor
  · have half : ∑ _S ∈ names I est Y, (1 / 2 : ℝ) ≤ P := by
      refine le_trans (b := ∑ S ∈ names I est Y, mass (w S) (X ∩ Y)) ?_ ?_
      · refine sum_le_sum fun S hS => ?_
        obtain ⟨hi, he, _⟩ := mem_filter.mp hS
        linarith [(abs_lt.mp (herr S hi)).2, bound S hi]
      exact (sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => nn S hS _).trans hP
    rw [sum_const, nsmul_eq_mul] at half
    linarith
  constructor
  · rintro ⟨S, hn, hsx⟩
    obtain ⟨hi, _, hsy⟩ := mem_filter.mp hn
    by_contra ha
    have heq := eq_of_subset_of_card_le (subset_inter hsx hsy) ((hout ha).trans (hsize S hi))
    exact ha (heq ▸ hi)
  · intro hi
    have full (U : Finset α) (hu : X ∩ Y ⊆ U) : mass (w (X ∩ Y)) U = 1 := by
      refine le_antisymm ?_ ?_
      · rw [← htot _ hi]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw _ hi x
      · rw [← hsupp _ hi]
        exact sum_le_sum_of_subset_of_nonneg hu fun x _ _ => hw _ hi x
    have hone : score (w (X ∩ Y)) X Y = 1 := by
      rw [score, full X inter_subset_left, full Y inter_subset_right]; norm_num
    refine ⟨X ∩ Y, mem_filter.mpr ⟨hi, ?_, inter_subset_right⟩, inter_subset_left⟩
    linarith [(abs_lt.mp (herr _ hi)).1]

end Prefix

section Shield

/-- Double counting charges the frequency of the original labels at every coordinate of
positive weight. Coordinates outside the support need not have bounded frequency. -/
theorem load_sum [Fintype α] (Q : Finset (Finset α)) (V : α → ℝ) (h : ℝ)
    (hv : ∀ x, 0 ≤ V x) (freq : ∀ x, 0 < V x → ((Q.filter (x ∈ ·)).card : ℝ) ≤ h) :
    ∑ S ∈ Q, mass V S ≤ h * mass V univ := by
  have rep (S : Finset α) : mass V S = ∑ x : α, if x ∈ S then V x else 0 := by
    rw [← sum_filter]; simp [mass]
  simp_rw [rep, mem_univ, ite_true]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rcases (hv x).eq_or_lt with hx | hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_right (freq x hx) hx.le

/-- A prefix of uniform measures on labels of size at least `L` has load at most `2h`
on a set of size at most `g + L` when `g ≤ L`. -/
theorem uniform_bound (I : Finset (Finset α)) (U : Finset α) (h : ℝ) (g L : ℕ)
    (hh : 0 ≤ h) (hL : 0 < L) (hg : g ≤ L) (hu : U.card ≤ g + L)
    (hsize : ∀ S ∈ I, L ≤ S.card) (freq : ∀ x ∈ U, ((I.filter (x ∈ ·)).card : ℝ) ≤ h) :
    ∑ x ∈ U, ∑ S ∈ I, (if x ∈ S then (1 : ℝ) / S.card else 0) ≤ 2 * h := by
  have hp : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _x ∈ U, h * (1 / (L : ℝ)) := by
      refine sum_le_sum fun x hx => ?_
      rw [← sum_filter]
      refine le_trans (b := ∑ _S ∈ I.filter (x ∈ ·), 1 / (L : ℝ)) ?_ ?_
      · exact sum_le_sum fun S hS => one_div_le_one_div_of_le hp
          (by exact_mod_cast hsize S (mem_filter.mp hS).1)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (freq x hx) (by positivity)
    _ ≤ 2 * h := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (U.card : ℝ) ≤ 2 * L := by exact_mod_cast (show U.card ≤ 2 * L by omega)
      calc
        _ ≤ (2 * L : ℝ) * (h * (1 / (L : ℝ))) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * h := by field_simp

noncomputable def light (Q : Finset (Finset α)) (V : α → ℝ) (h : ℝ) :=
  Q.filter fun S => mass V S ≤ 4 * h

/-- A weak three-quarters bound suffices even with integer rounding. -/
theorem light_many [Fintype α] (Q : Finset (Finset α)) (V : α → ℝ) (h : ℝ)
    (hh : 0 < h) (hv : ∀ x, 0 ≤ V x) (hV : mass V univ ≤ Q.card)
    (freq : ∀ x, 0 < V x → ((Q.filter (x ∈ ·)).card : ℝ) ≤ h) :
    3 * Q.card ≤ 4 * (light Q V h).card := by
  have hs : light Q V h ⊆ Q := filter_subset _ _
  have heavy : ∑ _S ∈ Q \ light Q V h, (4 * h) ≤ h * Q.card := by
    refine le_trans (b := ∑ S ∈ Q \ light Q V h, mass V S) ?_ ?_
    · refine sum_le_sum fun S hS => le_of_not_ge fun hle => ?_
      exact (mem_sdiff.mp hS).2 (mem_filter.mpr ⟨(mem_sdiff.mp hS).1, hle⟩)
    refine le_trans (b := ∑ S ∈ Q, mass V S) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sum_nonneg fun x _ => hv x
    exact (load_sum Q V h hv freq).trans (mul_le_mul_of_nonneg_left hV hh.le)
  rw [sum_const, nsmul_eq_mul] at heavy
  have hcard : (4 : ℝ) * (Q \ light Q V h).card ≤ Q.card := by
    apply le_of_mul_le_mul_left _ hh
    linarith
  have hnat : 4 * (Q \ light Q V h).card ≤ Q.card := by exact_mod_cast hcard
  rw [card_sdiff_of_subset hs] at hnat
  omega

/-- Only light labels on the wrong side of the cut are removed. -/
def shield (Q A I : Finset (Finset α)) (yes : Bool) := Q \ (if yes then A \ I else I)

/-- The answer is constrained only if the truth is light. Either way, the truth stays and
at least a quarter of the labels disappear, including for pools of size two or three. -/
theorem shield_step (Q A I : Finset (Finset α)) (Z : Finset α) (yes : Bool)
    (hz : Z ∈ Q) (hm : 2 ≤ Q.card) (ha : A ⊆ Q) (hi : I ⊆ A)
    (hmany : 3 * Q.card ≤ 4 * A.card) (hhalf : I.card = A.card / 2)
    (correct : Z ∈ A → (yes = true ↔ Z ∈ I)) :
    Z ∈ shield Q A I yes ∧ 4 * (shield Q A I yes).card ≤ 3 * Q.card := by
  cases yes
  · simp only [shield, Bool.false_eq_true, ↓reduceIte, mem_sdiff, card_sdiff_of_subset (hi.trans ha)]
    exact ⟨⟨hz, fun h => Bool.false_ne_true ((correct (hi h)).mpr h)⟩, by omega⟩
  · have hs : A \ I ⊆ Q := sdiff_subset.trans ha
    simp only [shield, ↓reduceIte, mem_sdiff, card_sdiff_of_subset hs, card_sdiff_of_subset hi]
    exact ⟨⟨hz, fun h => h.2 ((correct h.1).mp rfl)⟩, by omega⟩

end Shield

end IntersectionProtocol.Layer

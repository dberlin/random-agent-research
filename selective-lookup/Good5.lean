module

public import Marks
public import BoundedDiff
public import ExposureGood

/-!
# The good event of the depth-five restriction

The auxiliary randomness is a row selection `ω : Sel r B` and flags
`φ : Addr b B`, uniform and independent of the addresses `X : Addr b B`.
Probability is counting on `(Sel r B × Addr b B) × Addr b B`.

* `exists_bad5`: outside an exceptional set of triples, whose probability is
  bounded by the mark tail, the flag tail and five explicit tails, the number
  of free rows of `freeOf5` is within constants of its mean `B / 2 ^ r` and the
  pooled row law is close to uniform in L1.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Good5

/-! ## Counting on a triple product -/

/-- An event determined by the last two coordinates. -/
theorem card_assoc_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : Finset ((α × β) × γ)) (G : Finset (β × γ))
    (hG : ∀ x y z, ((x, y), z) ∈ E → (y, z) ∈ G) :
    E.card ≤ Fintype.card α * G.card := by
  have hsub : E ⊆ ((univ : Finset α) ×ˢ G).image fun p => ((p.1, p.2.1), p.2.2) := by
    rintro ⟨⟨x, y⟩, z⟩ hp
    exact Finset.mem_image.2 ⟨(x, (y, z)),
      Finset.mem_product.2 ⟨Finset.mem_univ _, hG x y z hp⟩, rfl⟩
  calc E.card ≤ (((univ : Finset α) ×ˢ G).image fun p => ((p.1, p.2.1), p.2.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((univ : Finset α) ×ˢ G).card := Finset.card_image_le
    _ = Fintype.card α * G.card := by rw [Finset.card_product, Finset.card_univ]

/-- An event whose section in the first coordinate is small for all values of
the other two. -/
theorem card_mid_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : Finset ((α × β) × γ)) (G : β → γ → Finset α) (c : ℝ)
    (hG : ∀ x y z, ((x, y), z) ∈ E → x ∈ G y z)
    (h : ∀ y z, ((G y z).card : ℝ) ≤ c * Fintype.card α) :
    (E.card : ℝ) ≤ c * (Fintype.card (α × β) * Fintype.card γ) := by
  refine card_prod_le_snd E (fun z => univ.filter fun q : α × β => q.1 ∈ G q.2 z) c ?_ ?_
  · rintro ⟨x, y⟩ z hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG x y z hq⟩
  · intro z
    have h2 := card_prod_le_snd (univ.filter fun q : α × β => q.1 ∈ G q.2 z)
      (fun y => G y z) c (fun x y hxy => (Finset.mem_filter.1 hxy).2) (fun y => h y z)
    rw [Fintype.card_prod, Nat.cast_mul]
    exact h2

/-- An event determined by the middle coordinate. -/
theorem card_flag_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E : Finset ((α × β) × γ)) (G : Finset β) (c : ℝ)
    (hG : ∀ x y z, ((x, y), z) ∈ E → y ∈ G)
    (h : (G.card : ℝ) ≤ c * Fintype.card β) :
    (E.card : ℝ) ≤ c * (Fintype.card (α × β) * Fintype.card γ) := by
  refine card_prod_le_snd E (fun _ => univ.filter fun q : α × β => q.2 ∈ G) c ?_ ?_
  · rintro ⟨x, y⟩ z hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG x y z hq⟩
  · intro _
    have h2 := card_prod_le_fst (univ.filter fun q : α × β => q.2 ∈ G)
      (fun _ => G) c (fun x y hxy => (Finset.mem_filter.1 hxy).2) (fun _ => h)
    rw [Fintype.card_prod, Nat.cast_mul]
    exact h2

/-! ## The L1 triangle inequality for pooled laws -/

theorem sum_abs_sub_unif_le {b : ℕ} (T : Word b → ℝ) (hT0 : ∀ a, 0 ≤ T a)
    (hT1 : ∑ a, T a = 1) : ∑ a : Word b, |T a - 1 / 2 ^ b| ≤ 2 := by
  have hU : ∑ _a : Word b, (1 : ℝ) / 2 ^ b = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
    rw [hc]
    field_simp
  calc ∑ a : Word b, |T a - 1 / 2 ^ b| ≤ ∑ a : Word b, (T a + 1 / 2 ^ b) :=
        Finset.sum_le_sum fun a _ => by
          have h1 := abs_sub (T a) (1 / 2 ^ b)
          rw [abs_of_nonneg (hT0 a), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ b)] at h1
          exact h1
    _ = 2 := by rw [Finset.sum_add_distrib, hT1, hU]; norm_num

theorem l1_triangle {b B : ℕ} (R R' : Finset (Fin B)) (hsub : R ⊆ R')
    (P T : Fin B → Word b → ℝ) (hT0 : ∀ i a, 0 ≤ T i a) (hT1 : ∀ i, ∑ a, T i a = 1) :
    ∑ a : Word b, |∑ i ∈ R, P i a - (R.card : ℝ) / 2 ^ b| ≤
      ∑ a : Word b, |∑ i ∈ R, (P i a - T i a)| + ∑ a : Word b, |∑ i ∈ R', (T i a - 1 / 2 ^ b)|
        + 2 * ((R'.card : ℝ) - R.card) := by
  have hpt : ∀ a : Word b, |∑ i ∈ R, P i a - (R.card : ℝ) / 2 ^ b| ≤
      |∑ i ∈ R, (P i a - T i a)| + |∑ i ∈ R', (T i a - 1 / 2 ^ b)| +
        ∑ i ∈ R' \ R, |T i a - 1 / 2 ^ b| := by
    intro a
    have hk : ∑ _i ∈ R, (1 : ℝ) / 2 ^ b = (R.card : ℝ) / 2 ^ b := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsd : ∑ i ∈ R' \ R, (T i a - 1 / 2 ^ b) + ∑ i ∈ R, (T i a - 1 / 2 ^ b) =
        ∑ i ∈ R', (T i a - 1 / 2 ^ b) := Finset.sum_sdiff hsub
    have h1 : ∑ i ∈ R, (P i a - T i a) = ∑ i ∈ R, P i a - ∑ i ∈ R, T i a :=
      Finset.sum_sub_distrib _ _
    have h2 : ∑ i ∈ R, (T i a - 1 / 2 ^ b) = ∑ i ∈ R, T i a - (R.card : ℝ) / 2 ^ b := by
      rw [Finset.sum_sub_distrib, hk]
    have he : ∑ i ∈ R, P i a - (R.card : ℝ) / 2 ^ b =
        ∑ i ∈ R, (P i a - T i a) + ∑ i ∈ R', (T i a - 1 / 2 ^ b) +
          -∑ i ∈ R' \ R, (T i a - 1 / 2 ^ b) := by
      linarith
    rw [he]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have h3 := Finset.abs_sum_le_sum_abs (fun i => T i a - 1 / 2 ^ b) (R' \ R)
    linarith
  have hlast : ∑ a : Word b, ∑ i ∈ R' \ R, |T i a - 1 / 2 ^ b| ≤
      2 * ((R'.card : ℝ) - R.card) := by
    rw [Finset.sum_comm]
    have hc : ((R' \ R).card : ℝ) = (R'.card : ℝ) - R.card := by
      have := Finset.card_sdiff_add_card_eq_card hsub
      have h' : ((R' \ R).card : ℝ) + R.card = R'.card := by exact_mod_cast this
      linarith
    calc ∑ i ∈ R' \ R, ∑ a : Word b, |T i a - 1 / 2 ^ b| ≤ ∑ _i ∈ R' \ R, (2 : ℝ) :=
          Finset.sum_le_sum fun i _ => sum_abs_sub_unif_le (T i) (hT0 i) (hT1 i)
      _ = 2 * ((R'.card : ℝ) - R.card) := by
          rw [Finset.sum_const, nsmul_eq_mul, hc]; ring
  calc ∑ a : Word b, |∑ i ∈ R, P i a - (R.card : ℝ) / 2 ^ b|
      ≤ ∑ a : Word b, (|∑ i ∈ R, (P i a - T i a)| + |∑ i ∈ R', (T i a - 1 / 2 ^ b)| +
          ∑ i ∈ R' \ R, |T i a - 1 / 2 ^ b|) := Finset.sum_le_sum fun a _ => hpt a
    _ = ∑ a : Word b, |∑ i ∈ R, (P i a - T i a)| +
          ∑ a : Word b, |∑ i ∈ R', (T i a - 1 / 2 ^ b)| +
          ∑ a : Word b, ∑ i ∈ R' \ R, |T i a - 1 / 2 ^ b| := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by linarith

/-! ## The exceptional events -/

variable {b B r : ℕ} {J : Type*} [Fintype J]
variable (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)

/-- The sampled rows with at least `v` free bits after the first pins. -/
def flagRows (v : ℕ) (ω : Sel r B) (φ : Addr b B) : Finset (Fin B) :=
  (selRows ω).filter fun i => v ≤ flagFree φ i

/-- The deficient rows: too few free bits or too many marks. -/
def defRows (u v : ℕ) (φ X : Addr b B) : Finset (Fin B) :=
  univ.filter fun i => flagFree φ i < v ∨ v < rowMarks kills price φ X i + u

/-- The rows with fewer than `v` free bits. -/
def lowRows (v : ℕ) (φ : Addr b B) : Finset (Fin B) := univ.filter fun i => flagFree φ i < v

/-- Too many marks. -/
def badM (r t : ℕ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => t ≤ (marks kills price p.1.2 p.2).card

/-- Too many rows with few free bits. -/
def badF (b r B v nd : ℕ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => nd ≤ (lowRows v p.1.2).card

/-- Too few selected rows. -/
def badLo (b r B : ℕ) (μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => ((selRows p.1.1).card : ℝ) ≤ μ / 2

/-- Too many selected rows. -/
def badHi (b r B : ℕ) (μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => 3 * μ ≤ ((selRows p.1.1).card : ℝ)

/-- Too many selected deficient rows. -/
def badD (r u v t nd : ℕ) (δ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => ((marks kills price p.1.2 p.2).card < t ∧ (lowRows v p.1.2).card < nd) ∧
    δ * μ / 8 ≤ ((selRows p.1.1 ∩ defRows kills price u v p.1.2 p.2).card : ℝ)

/-- The first-stage pooled law is far from uniform. -/
def badU (b r B v : ℕ) (γ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => μ / 4 ≤ ((flagRows v p.1.1 p.1.2).card : ℝ) ∧
    Real.sqrt (2 ^ b * ((flagRows v p.1.1 p.1.2).card : ℝ) / 2 ^ v) +
        γ * ((flagRows v p.1.1 p.1.2).card : ℝ) ≤
      ∑ a : Word b, |∑ i ∈ flagRows v p.1.1 p.1.2, (rowLaw (flagBits p.1.2) p.2 i a - 1 / 2 ^ b)|

/-- The final pooled law is far from the first-stage pooled law. -/
def badP (r u v : ℕ) (γ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  univ.filter fun p => μ / 4 ≤ ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) ∧
    Real.sqrt (2 ^ b * ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) / 2 ^ u) +
        γ * ((keptRows kills price u v p.1.1 p.1.2 p.2).card : ℝ) ≤
      ∑ a : Word b, |∑ i ∈ keptRows kills price u v p.1.1 p.1.2 p.2,
        (rowLaw (freeOf5 kills price u v p.1.1 p.1.2 p.2) p.2 i a -
          rowLaw (flagBits p.1.2) p.2 i a)|

/-- The exceptional set. -/
def badSet5 (r u v t nd : ℕ) (δ γ μ : ℝ) : Finset ((Sel r B × Addr b B) × Addr b B) :=
  badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪ badHi b r B μ ∪
    badD kills price r u v t nd δ μ ∪ badU b r B v γ μ ∪ badP kills price r u v γ μ

theorem card_total (b r B : ℕ) :
    (Fintype.card (Sel r B × Addr b B) : ℝ) * Fintype.card (Addr b B) =
      Fintype.card (Sel r B) * (Fintype.card (Addr b B) : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul]; ring

theorem card_badM_le (hp : ∀ e, 0 ≤ price e) (r t : ℕ) :
    ((badM kills price r t).card : ℝ) ≤
      Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  have h1 := card_assoc_le (badM kills price r t)
    (univ.filter fun p : Addr b B × Addr b B => t ≤ (marks kills price p.1 p.2).card)
    (fun _ φ X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
  have h2 := marks_tail kills price hp t
  rw [div_le_iff₀ (pow_pos card_addr_pos 2)] at h2
  have h1' : ((badM kills price r t).card : ℝ) ≤ Fintype.card (Sel r B) *
      ((univ.filter fun p : Addr b B × Addr b B =>
        t ≤ (marks kills price p.1 p.2).card).card : ℝ) := by
    exact_mod_cast h1
  rw [card_total]
  calc ((badM kills price r t).card : ℝ) ≤ Fintype.card (Sel r B) *
        ((univ.filter fun p : Addr b B × Addr b B =>
          t ≤ (marks kills price p.1 p.2).card).card : ℝ) := h1'
    _ ≤ Fintype.card (Sel r B) * (Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t *
          (Fintype.card (Addr b B) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (card_sel_pos r B).le
    _ = _ := by ring

theorem card_badF_le (b r B v nd : ℕ) :
    ((badF b r B v nd).card : ℝ) ≤
      2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  refine card_flag_le _ (univ.filter fun φ : Addr b B => nd ≤ (lowRows v φ).card) _
    (fun _ φ _ h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩) ?_
  have h := flag_tail (b := b) (B := B) v nd
  rw [div_le_iff₀ card_addr_pos] at h
  exact h

theorem card_badLo_le (b : ℕ) {r B : ℕ} {μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r) :
    ((badLo b r B μ).card : ℝ) ≤
      Real.exp (-μ / 8) * (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  refine card_mid_le _
    (fun _ _ => univ.filter fun ω : Sel r B => ((selRows ω ∩ univ).card : ℝ) ≤ μ / 2) _ ?_ ?_
  · intro ω φ X h
    have h0 : ((selRows ω).card : ℝ) ≤ μ / 2 := (Finset.mem_filter.1 h).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.inter_univ]; exact h0
  · intro _ _
    have h := sel_lower_tail r (univ : Finset (Fin B)) (μ / 2)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le)
    rw [univ_card_mul_inv, ← hμ]
    nlinarith [mul_nonneg hμ0 (sub_nonneg.2 exp_neg_one_le)]

theorem card_badHi_le (b : ℕ) {r B : ℕ} {μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r) :
    ((badHi b r B μ).card : ℝ) ≤
      Real.exp (-μ) * (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  refine card_mid_le _
    (fun _ _ => univ.filter fun ω : Sel r B => 3 * μ ≤ ((selRows ω ∩ univ).card : ℝ)) _ ?_ ?_
  · intro ω φ X h
    have h0 : 3 * μ ≤ ((selRows ω).card : ℝ) := (Finset.mem_filter.1 h).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.inter_univ]; exact h0
  · intro _ _
    have h := sel_upper_tail r (univ : Finset (Fin B)) (3 * μ)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le)
    rw [univ_card_mul_inv, ← hμ]
    nlinarith [mul_nonneg hμ0 (sub_nonneg.2 Real.exp_one_lt_three.le)]

/-- Few marks and few rows with few free bits leave few deficient rows. -/
theorem card_defRows_le {u v : ℕ} (huv : u ≤ v) {t nd : ℕ} {φ X : Addr b B}
    (hm : (marks kills price φ X).card < t) (hl : (lowRows v φ).card < nd) :
    ((defRows kills price u v φ X).card : ℝ) ≤
      (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) := by
  have hsub : defRows kills price u v φ X ⊆ lowRows v φ ∪
      univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u := by
    intro i hi
    rcases (Finset.mem_filter.1 hi).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h1 : (defRows kills price u v φ X).card ≤ (lowRows v φ).card +
      (univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1' : ((defRows kills price u v φ X).card : ℝ) ≤ ((lowRows v φ).card : ℝ) +
      ((univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card : ℝ) := by
    exact_mod_cast h1
  have hpos : (0 : ℝ) < ((v + 1 - u : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h2 := card_marked_rows_mul kills price u v φ X
  have h2' : ((univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card : ℝ) *
      ((v + 1 - u : ℕ) : ℝ) ≤ (t : ℝ) := by
    have h3 : (univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card *
        (v + 1 - u) ≤ t := h2.trans hm.le
    exact_mod_cast h3
  have h4 : ((univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card : ℝ) ≤
      (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) := (le_div_iff₀ hpos).2 h2'
  have h5 : ((lowRows v φ).card : ℝ) ≤ nd := by exact_mod_cast hl.le
  linarith

theorem card_badD_le (r : ℕ) {u v : ℕ} (huv : u ≤ v) {δ μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r)
    (t nd : ℕ) (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32) :
    ((badD kills price r u v t nd δ μ).card : ℝ) ≤
      Real.exp (-(δ * μ) / 16) *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  refine card_mid_le _ (fun φ X => univ.filter fun ω : Sel r B =>
      ((marks kills price φ X).card < t ∧ (lowRows v φ).card < nd) ∧
      δ * μ / 8 ≤ ((selRows ω ∩ defRows kills price u v φ X).card : ℝ)) _
    (fun ω φ X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
    fun φ X => ?_
  by_cases hc : (marks kills price φ X).card < t ∧ (lowRows v φ).card < nd
  · have hsub : (univ.filter fun ω : Sel r B =>
          ((marks kills price φ X).card < t ∧ (lowRows v φ).card < nd) ∧
          δ * μ / 8 ≤ ((selRows ω ∩ defRows kills price u v φ X).card : ℝ)) ⊆
        univ.filter fun ω : Sel r B =>
          δ * μ / 8 ≤ ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) := fun ω hω =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hω).2.2⟩
    have h := sel_upper_tail r (defRows kills price u v φ X) (δ * μ / 8)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le))
    have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
    have hH2 : ((defRows kills price u v φ X).card : ℝ) ≤ δ * B / 32 :=
      (card_defRows_le kills price huv hc.1 hc.2).trans hdef
    have hq0 : (0 : ℝ) ≤ ((defRows kills price u v φ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ :=
      mul_nonneg (Nat.cast_nonneg _) hinv
    have hq : ((defRows kills price u v φ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ δ * μ / 32 := by
      calc ((defRows kills price u v φ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹
          ≤ δ * B / 32 * ((2 : ℝ) ^ r)⁻¹ := mul_le_mul_of_nonneg_right hH2 hinv
        _ = δ * μ / 32 := by rw [hμ]; ring
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 Real.exp_one_lt_three.le)]
  · rw [Finset.filter_eq_empty_iff.2 fun ω _ h => hc h.1]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem card_badU_le (b r B v : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ) :
    ((badU b r B v γ μ).card : ℝ) ≤
      Real.exp (-(γ ^ 2 * μ) / 32) *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_fst _ (fun q : Sel r B × Addr b B => univ.filter fun X : Addr b B =>
      μ / 4 ≤ ((flagRows v q.1 q.2).card : ℝ) ∧
      Real.sqrt (2 ^ b * ((flagRows v q.1 q.2).card : ℝ) / 2 ^ v) +
          γ * ((flagRows v q.1 q.2).card : ℝ) ≤
        ∑ a : Word b, |∑ i ∈ flagRows v q.1 q.2, (rowLaw (flagBits q.2) X i a - 1 / 2 ^ b)|) _
    (fun q X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
    fun q => ?_
  by_cases hc : μ / 4 ≤ ((flagRows v q.1 q.2).card : ℝ)
  · have hsub : (univ.filter fun X : Addr b B =>
          μ / 4 ≤ ((flagRows v q.1 q.2).card : ℝ) ∧
          Real.sqrt (2 ^ b * ((flagRows v q.1 q.2).card : ℝ) / 2 ^ v) +
              γ * ((flagRows v q.1 q.2).card : ℝ) ≤
            ∑ a : Word b, |∑ i ∈ flagRows v q.1 q.2,
              (rowLaw (flagBits q.2) X i a - 1 / 2 ^ b)|) ⊆
        univ.filter fun X : Addr b B =>
          Real.sqrt (2 ^ b * ((flagRows v q.1 q.2).card : ℝ) / 2 ^ v) +
              γ * ((flagRows v q.1 q.2).card : ℝ) ≤
            ∑ a : Word b, |∑ i ∈ flagRows v q.1 q.2,
              (rowLaw (flagBits q.2) X i a - 1 / 2 ^ b)| := fun X hX =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hX).2.2⟩
    have h := pooled_l1_uniform (flagBits q.2) (flagRows v q.1 q.2) v
      (fun i hi => by
        rw [← flagFree_eq]
        exact (Finset.mem_filter.1 hi).2) hγ
    rw [div_le_iff₀ card_addr_pos] at h
    refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) card_addr_pos.le))
    nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.2 hc)]
  · rw [Finset.filter_eq_empty_iff.2 fun X _ h => hc h.1]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem card_badP_le (r u v : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (μ : ℝ) :
    ((badP kills price r u v γ μ).card : ℝ) ≤
      Real.exp (-(γ ^ 2 * μ) / 32) *
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_fst _ (fun q : Sel r B × Addr b B => univ.filter fun X : Addr b B =>
      μ / 4 ≤ ((keptRows kills price u v q.1 q.2 X).card : ℝ) ∧
      Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
          γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
        ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
          (rowLaw (freeOf5 kills price u v q.1 q.2 X) X i a -
            rowLaw (flagBits q.2) X i a)|) _
    (fun q X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
    fun q => ?_
  have h := pooled_l1_tail (flagBits q.2) (freeOf5 kills price u v q.1 q.2)
    (keptRows kills price u v q.1 q.2)
    (fun _ _ hs => freeOf5_congr kills price u v q.1 hs)
    (fun _ _ hs => keptRows_congr kills price u v q.1 hs)
    (fun X => freeOf5_subset_flagBits kills price u v q.1 q.2 X) u
    (fun _ _ hi => le_card_free_of_kept kills price hi) ⌈μ / 4⌉₊ hγ
  rw [div_le_iff₀ card_addr_pos] at h
  have hsub : (univ.filter fun X : Addr b B =>
        μ / 4 ≤ ((keptRows kills price u v q.1 q.2 X).card : ℝ) ∧
        Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
            γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
          ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
            (rowLaw (freeOf5 kills price u v q.1 q.2 X) X i a -
              rowLaw (flagBits q.2) X i a)|) ⊆
      univ.filter fun X : Addr b B =>
        ⌈μ / 4⌉₊ ≤ (keptRows kills price u v q.1 q.2 X).card ∧
        Real.sqrt (2 ^ b * ((keptRows kills price u v q.1 q.2 X).card : ℝ) / 2 ^ u) +
            γ * ((keptRows kills price u v q.1 q.2 X).card : ℝ) ≤
          ∑ a : Word b, |∑ i ∈ keptRows kills price u v q.1 q.2 X,
            (rowLaw (freeOf5 kills price u v q.1 q.2 X) X i a -
              rowLaw (flagBits q.2) X i a)| := fun X hX =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.ceil_le.2 (Finset.mem_filter.1 hX).2.1,
      (Finset.mem_filter.1 hX).2.2⟩
  refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) card_addr_pos.le))
  have hn : μ / 4 ≤ (⌈μ / 4⌉₊ : ℝ) := Nat.le_ceil _
  nlinarith [mul_nonneg (sq_nonneg γ) (sub_nonneg.2 hn)]

/-- The probability of the exceptional set. -/
theorem card_badSet5_le (hp : ∀ e, 0 ≤ price e) (r : ℕ) {u v : ℕ} (huv : u ≤ v) {δ γ μ : ℝ}
    (hμ : μ = (B : ℝ) / 2 ^ r) (hγ : 0 ≤ γ) (t nd : ℕ)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32) :
    ((badSet5 kills price r u v t nd δ γ μ).card : ℝ) /
        (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) ≤
      Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t
        + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
        + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
        + 2 * Real.exp (-(γ ^ 2 * μ) / 32) := by
  have hpos : (0 : ℝ) < Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) card_addr_pos
  rw [div_le_iff₀ hpos]
  have h1 := card_badM_le kills price hp r t
  have h2 := card_badF_le b r B v nd
  have h3 := card_badLo_le b (r := r) (B := B) hμ
  have h4 := card_badHi_le b (r := r) (B := B) hμ
  have h5 := card_badD_le kills price r huv hμ t nd hdef
  have h6 := card_badU_le b r B v hγ μ
  have h7 := card_badP_le kills price r u v hγ μ
  have hU : (badSet5 kills price r u v t nd δ γ μ).card ≤
      (badM kills price r t).card + (badF b r B v nd).card + (badLo b r B μ).card +
        (badHi b r B μ).card + (badD kills price r u v t nd δ μ).card +
        (badU b r B v γ μ).card + (badP kills price r u v γ μ).card := by
    unfold badSet5
    have u1 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ ∪ badD kills price r u v t nd δ μ ∪ badU b r B v γ μ)
      (badP kills price r u v γ μ)
    have u2 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ ∪ badD kills price r u v t nd δ μ) (badU b r B v γ μ)
    have u3 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ ∪
      badHi b r B μ) (badD kills price r u v t nd δ μ)
    have u4 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd ∪ badLo b r B μ)
      (badHi b r B μ)
    have u5 := Finset.card_union_le (badM kills price r t ∪ badF b r B v nd) (badLo b r B μ)
    have u6 := Finset.card_union_le (badM kills price r t) (badF b r B v nd)
    omega
  have hU' : ((badSet5 kills price r u v t nd δ γ μ).card : ℝ) ≤
      (badM kills price r t).card + (badF b r B v nd).card + (badLo b r B μ).card +
        (badHi b r B μ).card + (badD kills price r u v t nd δ μ).card +
        (badU b r B v γ μ).card + (badP kills price r u v γ μ).card := by
    exact_mod_cast hU
  linarith

/-- Outside the exceptional set the restriction is good. -/
theorem good_of_notMem_badSet5 {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) {δ γ μ : ℝ}
    (hμ0 : 0 ≤ μ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (t nd : ℕ)
    (ω : Sel r B) (φ X : Addr b B)
    (h : ((ω, φ), X) ∉ badSet5 kills price r u v t nd δ γ μ) :
    μ / 4 ≤ ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) ∧
      ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) ≤ 3 * μ ∧
      ∑ a : Word b, |∑ i ∈ freeRows (freeOf5 kills price u v ω φ X),
            rowLaw (freeOf5 kills price u v ω φ X) X i a
          - ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) / 2 ^ b| ≤
        (13 * γ + δ) * ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ)
          + 5 * Real.sqrt (2 ^ b * ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) / 2 ^ u)
      := by
  unfold badSet5 at h
  simp only [Finset.mem_union, not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h
  have h1 : (marks kills price φ X).card < t :=
    lt_of_not_ge fun hc => g1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h1' : (lowRows v φ).card < nd :=
    lt_of_not_ge fun hc => g2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h2 : μ / 2 < ((selRows ω).card : ℝ) :=
    lt_of_not_ge fun hc => g3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h3 : ((selRows ω).card : ℝ) < 3 * μ :=
    lt_of_not_ge fun hc => g4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have h4 : ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) < δ * μ / 8 :=
    lt_of_not_ge fun hc => g5 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h1'⟩, hc⟩)
  have h5 : μ / 4 ≤ ((flagRows v ω φ).card : ℝ) →
      ∑ a : Word b, |∑ i ∈ flagRows v ω φ, (rowLaw (flagBits φ) X i a - 1 / 2 ^ b)| <
        Real.sqrt (2 ^ b * ((flagRows v ω φ).card : ℝ) / 2 ^ v) +
          γ * ((flagRows v ω φ).card : ℝ) := fun hk =>
    lt_of_not_ge fun hc => g6 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hc⟩)
  have h6 : μ / 4 ≤ ((keptRows kills price u v ω φ X).card : ℝ) →
      ∑ a : Word b, |∑ i ∈ keptRows kills price u v ω φ X,
          (rowLaw (freeOf5 kills price u v ω φ X) X i a - rowLaw (flagBits φ) X i a)| <
        Real.sqrt (2 ^ b * ((keptRows kills price u v ω φ X).card : ℝ) / 2 ^ u) +
          γ * ((keptRows kills price u v ω φ X).card : ℝ) := fun hk =>
    lt_of_not_ge fun hc => g7 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hc⟩)
  rw [freeRows_freeOf5 kills price hu ω φ X]
  -- set relations
  have hKF : keptRows kills price u v ω φ X ⊆ flagRows v ω φ := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hi'.1, hi'.2.1⟩
  have hFS : flagRows v ω φ ⊆ selRows ω := Finset.filter_subset _ _
  have hsplit : ((keptRows kills price u v ω φ X).card : ℝ) +
      ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) = (selRows ω).card := by
    have hun : keptRows kills price u v ω φ X ∪ (selRows ω ∩ defRows kills price u v φ X) =
        selRows ω := by
      ext i
      simp only [keptRows, defRows, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (hh | hh) <;> exact hh.1
      · intro hi
        by_cases hc : v ≤ flagFree φ i ∧ rowMarks kills price φ X i + u ≤ v
        · exact Or.inl ⟨hi, hc⟩
        · refine Or.inr ⟨hi, ?_⟩
          by_contra hn
          rw [not_or, not_lt, not_lt] at hn
          exact hc hn
    have hd : Disjoint (keptRows kills price u v ω φ X)
        (selRows ω ∩ defRows kills price u v φ X) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have a1 := (Finset.mem_filter.1 hi1).2
      have a2 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi2).2).2
      omega
    have hcard := Finset.card_union_of_disjoint hd
    rw [hun] at hcard
    exact_mod_cast hcard.symm
  have hdiff : ((flagRows v ω φ).card : ℝ) - (keptRows kills price u v ω φ X).card ≤
      ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) := by
    have hsd : flagRows v ω φ \ keptRows kills price u v ω φ X ⊆
        selRows ω ∩ defRows kills price u v φ X := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      have hf := Finset.mem_filter.1 hi1
      refine Finset.mem_inter.2 ⟨hf.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      by_contra hn
      rw [not_or, not_lt, not_lt] at hn
      exact hi2 (Finset.mem_filter.2 ⟨hf.1, hn⟩)
    have hc1 := Finset.card_le_card hsd
    have hc2 := Finset.card_sdiff_add_card_eq_card hKF
    have hc1' : ((flagRows v ω φ \ keptRows kills price u v ω φ X).card : ℝ) ≤
        ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) := by exact_mod_cast hc1
    have hc2' : ((flagRows v ω φ \ keptRows kills price u v ω φ X).card : ℝ) +
        (keptRows kills price u v ω φ X).card = (flagRows v ω φ).card := by exact_mod_cast hc2
    linarith
  have hk0n : ((flagRows v ω φ).card : ℝ) ≤ (selRows ω).card := by
    exact_mod_cast Finset.card_le_card hFS
  have hkk0 : ((keptRows kills price u v ω φ X).card : ℝ) ≤ (flagRows v ω φ).card := by
    exact_mod_cast Finset.card_le_card hKF
  have hL := l1_triangle (keptRows kills price u v ω φ X) (flagRows v ω φ) hKF
    (rowLaw (freeOf5 kills price u v ω φ X) X) (rowLaw (flagBits φ) X)
    (fun i a => rowLaw_nonneg _ X i a) (fun i => rowLaw_sum _ X i)
  -- abbreviate the reals
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((keptRows kills price u v ω φ X).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = ((flagRows v ω φ).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((selRows ω ∩ defRows kills price u v φ X).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℝ, n₀ = ((selRows ω).card : ℝ) := ⟨_, rfl⟩
  rw [← hk] at hsplit hdiff hkk0 hL h6 ⊢
  rw [← hk₀] at hdiff hk0n hkk0 hL h5
  rw [← hm] at hsplit hdiff h4
  rw [← hn₀] at hsplit hk0n h2 h3
  have hk0 : (0 : ℝ) ≤ k := by rw [hk]; exact Nat.cast_nonneg _
  have hδμ : δ * μ ≤ μ := mul_le_of_le_one_left hμ0 hδ1
  have hkμ : μ / 4 ≤ k := by linarith
  have hk3 : k ≤ 3 * μ := by
    have : (0 : ℝ) ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    linarith
  refine ⟨hkμ, hk3, ?_⟩
  have hk₀12 : k₀ ≤ 12 * k := by linarith
  have hd2 : 2 * (k₀ - k) ≤ δ * k := by
    have := mul_le_mul_of_nonneg_left hkμ hδ.le
    linarith
  have ha := h5 (by linarith)
  have hb := h6 hkμ
  have hx0 : (0 : ℝ) ≤ 2 ^ b * k / 2 ^ u := by positivity
  have hs : Real.sqrt (2 ^ b * k₀ / 2 ^ v) ≤ 4 * Real.sqrt (2 ^ b * k / 2 ^ u) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hx0]
    have hpow : (2 : ℝ) ^ u ≤ 2 ^ v := pow_le_pow_right₀ (by norm_num) huv
    have hk00 : (0 : ℝ) ≤ k₀ := hk0.trans hkk0
    calc (2 : ℝ) ^ b * k₀ / 2 ^ v ≤ 2 ^ b * k₀ / 2 ^ u :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ ≤ 2 ^ b * (12 * k) / 2 ^ u := by gcongr
      _ ≤ 4 ^ 2 * (2 ^ b * k / 2 ^ u) := by
          have : (2 : ℝ) ^ b * (12 * k) / 2 ^ u = 12 * (2 ^ b * k / 2 ^ u) := by ring
          rw [this]
          nlinarith
  have hγk : γ * k₀ ≤ γ * (12 * k) := mul_le_mul_of_nonneg_left hk₀12 hγ
  nlinarith

end Good5

open Good5 in
/-- **The good event for depth five.** Outside an exceptional set of triples
(row selection, flags, addresses), the number of free rows of `freeOf5` is
between `μ / 4` and `3 μ` for `μ = B / 2 ^ r`, and the pooled final row law is
within `(13 γ + δ) k + 5 sqrt (2 ^ b k / 2 ^ u)` of `k` times the uniform law
in L1, where `k` is the number of free rows. -/
theorem exists_bad5 {b B : ℕ} {J : Type*} [Fintype J]
    (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)
    (hp : ∀ e, 0 ≤ price e) (r : ℕ) {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v)
    {δ γ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (t nd : ℕ)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32) :
    ∃ Bad : Finset ((Sel r B × Addr b B) × Addr b B),
      (Bad.card : ℝ) / (Fintype.card (Sel r B × Addr b B) * Fintype.card (Addr b B)) ≤
          Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t
          + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
          + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
          + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
          + 2 * Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32) ∧
      ∀ (ω : Sel r B) (φ X : Addr b B), ((ω, φ), X) ∉ Bad →
        (B : ℝ) / 2 ^ r / 4 ≤ ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) ∧
        ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) ≤ 3 * ((B : ℝ) / 2 ^ r) ∧
        ∑ a : Word b, |∑ i ∈ freeRows (freeOf5 kills price u v ω φ X),
              rowLaw (freeOf5 kills price u v ω φ X) X i a
            - ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) / 2 ^ b| ≤
          (13 * γ + δ) * ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ)
            + 5 * Real.sqrt (2 ^ b * ((freeRows (freeOf5 kills price u v ω φ X)).card : ℝ) / 2 ^ u) :=
  ⟨badSet5 kills price r u v t nd δ γ ((B : ℝ) / 2 ^ r) ,
    card_badSet5_le kills price hp r huv rfl hγ t nd hdef,
    fun ω φ X h => good_of_notMem_badSet5 kills price hu huv (by positivity) hδ hδ1 hγ t nd ω φ X h⟩

end

end SelectiveLookup

#print axioms SelectiveLookup.exists_bad5

module

public import CubeTilt
public import Wires

/-!
# The good event of the restriction

The free rows are the selected rows with at most `r₀` exposed bits at the leaf
of the exposure strategy, and the free bits are their unexposed bits.

* `freeConsistent_freeOf`: the free set is constant on its cubes.
* `freeRows_freeOf`: the rows having a free bit are the free rows.
* `exists_bad`: outside an exceptional set of pairs (selection, assignment),
  whose probability is bounded by the step tail plus four explicit tails, few
  bits are exposed, the number of free rows is within constants of its mean and
  the pooled row law is pointwise at most `(1 + δ)` times uniform.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B r : ℕ}

/-- The free rows: selected rows with at most `r₀` exposed bits at the leaf. -/
def goodRows (S : Strategy b B) (r₀ : ℕ) (ω : Sel r B) (X : Addr b B) : Finset (Fin B) :=
  (selRows ω).filter fun i => (S.leaf X).rowCount i ≤ r₀

/-- The free bits: the unexposed bits of the free rows. -/
def freeOf (S : Strategy b B) (r₀ : ℕ) (ω : Sel r B) (X : Addr b B) : Finset (Fin B × Fin b) :=
  freeBits (S.leaf X) (goodRows S r₀ ω X)

/-- The rows with more than `r₀` exposed bits at the leaf. -/
def heavyRows (S : Strategy b B) (r₀ : ℕ) (X : Addr b B) : Finset (Fin B) :=
  univ.filter fun i => r₀ < (S.leaf X).rowCount i

/-- **G1.** The free set is the same for all assignments of its cube. -/
theorem freeConsistent_freeOf (S : Strategy b B) (r₀ : ℕ) (ω : Sel r B) :
    FreeConsistent (freeOf S r₀ ω) := by
  intro X X' h
  have hag : (S.leaf X).Agrees X' := by
    intro i j v hv
    have hn : (i, j) ∉ freeOf S r₀ ω X := by
      intro hm
      unfold freeOf freeBits at hm
      have h0 : S.leaf X i j = none := (Finset.mem_filter.1 hm).2.2
      exact Option.some_ne_none v (hv.symm.trans h0)
    rw [h i j hn]
    exact S.agrees_run X (B * b) i j v hv
  have hl : S.leaf X' = S.leaf X := S.run_eq_of_agrees (B * b) hag
  show freeOf S r₀ ω X' = freeOf S r₀ ω X
  unfold freeOf goodRows
  rw [hl]

theorem PA.exists_none_of_rowCount_lt (π : PA b B) (i : Fin B) (h : π.rowCount i < b) :
    ∃ j, π i j = none := by
  by_contra hc
  replace hc : ∀ j, π i j ≠ none := fun j hj => hc ⟨j, hj⟩
  have hb : π.rowCount i = b := by
    unfold PA.rowCount
    rw [Finset.filter_true_of_mem fun j _ => Option.isSome_iff_ne_none.2 (hc j)]
    simp
  omega

/-- **G2.** The rows having a free bit are the free rows. -/
theorem freeRows_freeOf (S : Strategy b B) {r₀ : ℕ} (hr₀ : r₀ < b) (ω : Sel r B)
    (X : Addr b B) : freeRows (freeOf S r₀ ω X) = goodRows S r₀ ω X := by
  ext i
  unfold freeRows freeOf freeBits
  constructor
  · intro h
    obtain ⟨⟨i', j⟩, hp, rfl⟩ := Finset.mem_image.1 h
    exact (Finset.mem_filter.1 hp).2.1
  · intro hi
    obtain ⟨j, hj⟩ := PA.exists_none_of_rowCount_lt (S.leaf X) i
      (lt_of_le_of_lt (Finset.mem_filter.1 hi).2 hr₀)
    exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hj⟩, rfl⟩

/-- On a free row the row law is the likelihood ratio over `2 ^ b`. -/
theorem rowLaw_freeOf (S : Strategy b B) (r₀ : ℕ) (ω : Sel r B) (X : Addr b B) {i : Fin B}
    (hi : i ∈ goodRows S r₀ ω X) (a : Word b) :
    rowLaw (freeOf S r₀ ω X) X i a = Zrow r₀ (S.leaf X) i a / 2 ^ b := by
  have hc : (S.leaf X).rowCount i ≤ r₀ := (Finset.mem_filter.1 hi).2
  have hF : ∀ j, (i, j) ∈ freeOf S r₀ ω X ↔ S.leaf X i j = none := by
    intro j
    unfold freeOf freeBits
    constructor
    · intro h; exact (Finset.mem_filter.1 h).2.2
    · intro h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h⟩
  rw [rowLaw_eq_of_agrees _ X (S.leaf X) i hF (S.agrees_run X (B * b)) a]
  have hle := (S.leaf X).rowCount_le i
  by_cases hr : (S.leaf X).RowAgrees i a
  · rw [Zrow_eq_of ⟨hc, hr⟩]
    have hpow : (2 : ℝ) ^ b = 2 ^ (b - (S.leaf X).rowCount i) * 2 ^ (S.leaf X).rowCount i := by
      rw [← pow_add]; congr 1; omega
    simp only [hr, ↓reduceIte]
    rw [hpow, eq_div_iff (by positivity)]
    field_simp
  · rw [Zrow_eq_zero (fun hc' => hr hc'.2)]
    simp [hr]

/-! ## Counting on a product -/

theorem card_prod_le_fst {α β : Type*} [Fintype α] [Fintype β] (E : Finset (α × β))
    (F : α → Finset β) (c : ℝ) (hF : ∀ x y, (x, y) ∈ E → y ∈ F x)
    (h : ∀ x, ((F x).card : ℝ) ≤ c * Fintype.card β) :
    (E.card : ℝ) ≤ c * (Fintype.card α * Fintype.card β) := by
  have hsub : E ⊆ univ.biUnion fun x => (F x).image (Prod.mk x) := by
    rintro ⟨x, y⟩ hp
    exact Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, Finset.mem_image.2 ⟨y, hF x y hp, rfl⟩⟩
  calc (E.card : ℝ) ≤ ((univ.biUnion fun x => (F x).image (Prod.mk x)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x : α, (((F x).image (Prod.mk x)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x : α, c * Fintype.card β := Finset.sum_le_sum fun x _ =>
        le_trans (by exact_mod_cast Finset.card_image_le) (h x)
    _ = c * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem card_prod_le_snd {α β : Type*} [Fintype α] [Fintype β] (E : Finset (α × β))
    (G : β → Finset α) (c : ℝ) (hG : ∀ x y, (x, y) ∈ E → x ∈ G y)
    (h : ∀ y, ((G y).card : ℝ) ≤ c * Fintype.card α) :
    (E.card : ℝ) ≤ c * (Fintype.card α * Fintype.card β) := by
  have hsub : E ⊆ univ.biUnion fun y => (G y).image fun x => (x, y) := by
    rintro ⟨x, y⟩ hp
    exact Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hG x y hp, rfl⟩⟩
  calc (E.card : ℝ) ≤ ((univ.biUnion fun y => (G y).image fun x => (x, y)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ y : β, (((G y).image fun x => (x, y)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _y : β, c * Fintype.card α := Finset.sum_le_sum fun y _ =>
        le_trans (by exact_mod_cast Finset.card_image_le) (h y)
    _ = c * (Fintype.card α * Fintype.card β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## The five exceptional events -/

theorem exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  exact le_trans (by norm_num) Real.exp_one_gt_d9.le

theorem univ_card_mul_inv (r B : ℕ) :
    ((univ : Finset (Fin B)).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ = (B : ℝ) / 2 ^ r := by
  rw [Finset.card_univ, Fintype.card_fin, div_eq_mul_inv]

/-- Too many exposed bits. -/
def bad1 (S : Strategy b B) (r t : ℕ) : Finset (Sel r B × Addr b B) :=
  univ.filter fun p => t ≤ (S.leaf p.2).count

/-- Too few selected rows. -/
def bad2 (b r B : ℕ) (μ : ℝ) : Finset (Sel r B × Addr b B) :=
  univ.filter fun p => ((selRows p.1).card : ℝ) ≤ μ / 2

/-- Too many selected rows. -/
def bad3 (b r B : ℕ) (μ : ℝ) : Finset (Sel r B × Addr b B) :=
  univ.filter fun p => 3 * μ ≤ ((selRows p.1).card : ℝ)

/-- Too many selected heavily exposed rows. -/
def bad4 (S : Strategy b B) (r r₀ : ℕ) (δ μ : ℝ) (t : ℕ) : Finset (Sel r B × Addr b B) :=
  univ.filter fun p => (S.leaf p.2).count < t ∧
    δ * μ / 8 ≤ ((selRows p.1 ∩ heavyRows S r₀ p.2).card : ℝ)

/-- Some word is overloaded on the selected rows. -/
def bad5 (S : Strategy b B) (r r₀ : ℕ) (δ μ : ℝ) : Finset (Sel r B × Addr b B) :=
  univ.filter fun p => μ / 2 < ((selRows p.1).card : ℝ) ∧
    ∃ a : Word b, (1 + δ / 4) * ((selRows p.1).card : ℝ) ≤
      ∑ i ∈ selRows p.1, Zrow r₀ (S.leaf p.2) i a

/-- The exceptional set. -/
def badSet (S : Strategy b B) (r r₀ : ℕ) (δ μ : ℝ) (t : ℕ) : Finset (Sel r B × Addr b B) :=
  bad1 S r t ∪ bad2 b r B μ ∪ bad3 b r B μ ∪ bad4 S r r₀ δ μ t ∪ bad5 S r r₀ δ μ

theorem card_bad1_le (S : Strategy b B) (r t : ℕ) :
    ((bad1 S r t).card : ℝ) ≤
      ((univ.filter fun X : Addr b B => t ≤ (S.leaf X).count).card : ℝ) /
          Fintype.card (Addr b B) *
        (Fintype.card (Sel r B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_fst _ (fun _ => univ.filter fun X : Addr b B => t ≤ (S.leaf X).count) _
    (fun ω X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩) fun _ => ?_
  rw [div_mul_cancel₀ _ (card_addr_pos (b := b) (B := B)).ne']

theorem card_bad2_le (b : ℕ) {r B : ℕ} {μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r) :
    ((bad2 b r B μ : Finset (Sel r B × Addr b B)).card : ℝ) ≤
      Real.exp (-μ / 8) * (Fintype.card (Sel r B) * Fintype.card (Addr b B)) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  refine card_prod_le_snd _
    (fun _ => univ.filter fun ω : Sel r B => ((selRows ω ∩ univ).card : ℝ) ≤ μ / 2) _ ?_ ?_
  · intro ω X h
    have h0 : ((selRows ω).card : ℝ) ≤ μ / 2 := (Finset.mem_filter.1 h).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.inter_univ]; exact h0
  · intro _
    have h := sel_lower_tail r (univ : Finset (Fin B)) (μ / 2)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le)
    rw [univ_card_mul_inv, ← hμ]
    nlinarith [mul_nonneg hμ0 (sub_nonneg.2 exp_neg_one_le)]

theorem card_bad3_le (b : ℕ) {r B : ℕ} {μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r) :
    ((bad3 b r B μ : Finset (Sel r B × Addr b B)).card : ℝ) ≤
      Real.exp (-μ) * (Fintype.card (Sel r B) * Fintype.card (Addr b B)) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  refine card_prod_le_snd _
    (fun _ => univ.filter fun ω : Sel r B => 3 * μ ≤ ((selRows ω ∩ univ).card : ℝ)) _ ?_ ?_
  · intro ω X h
    have h0 : 3 * μ ≤ ((selRows ω).card : ℝ) := (Finset.mem_filter.1 h).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.inter_univ]; exact h0
  · intro _
    have h := sel_upper_tail r (univ : Finset (Fin B)) (3 * μ)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le)
    rw [univ_card_mul_inv, ← hμ]
    nlinarith [mul_nonneg hμ0 (sub_nonneg.2 Real.exp_one_lt_three.le)]

/-- Few exposed bits leave few heavily exposed rows. -/
theorem card_heavyRows_mul_le (S : Strategy b B) (r₀ : ℕ) (X : Addr b B) :
    (heavyRows S r₀ X).card * (r₀ + 1) ≤ (S.leaf X).count := by
  have h1 : (heavyRows S r₀ X).card • (r₀ + 1) ≤
      ∑ i ∈ heavyRows S r₀ X, (S.leaf X).rowCount i :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ heavyRows S r₀ X, (S.leaf X).rowCount i ≤ (S.leaf X).count :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [smul_eq_mul] at h1
  exact h1.trans h2

theorem card_bad4_le (S : Strategy b B) (r r₀ : ℕ) {δ μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r)
    (t : ℕ) (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32) :
    ((bad4 S r r₀ δ μ t).card : ℝ) ≤
      Real.exp (-(δ * μ) / 16) * (Fintype.card (Sel r B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_snd _ (fun X => univ.filter fun ω : Sel r B => (S.leaf X).count < t ∧
      δ * μ / 8 ≤ ((selRows ω ∩ heavyRows S r₀ X).card : ℝ)) _
    (fun ω X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩) fun X => ?_
  by_cases hc : (S.leaf X).count < t
  · have hsub : (univ.filter fun ω : Sel r B => (S.leaf X).count < t ∧
          δ * μ / 8 ≤ ((selRows ω ∩ heavyRows S r₀ X).card : ℝ)) ⊆
        univ.filter fun ω : Sel r B =>
          δ * μ / 8 ≤ ((selRows ω ∩ heavyRows S r₀ X).card : ℝ) := fun ω hω =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hω).2.2⟩
    have h := sel_upper_tail r (heavyRows S r₀ X) (δ * μ / 8)
    rw [div_le_iff₀ (card_sel_pos r B)] at h
    refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (card_sel_pos r B).le))
    have hinv : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
    have hH : ((heavyRows S r₀ X).card : ℝ) * ((r₀ : ℝ) + 1) ≤ (S.leaf X).count := by
      exact_mod_cast card_heavyRows_mul_le S r₀ X
    have hct : ((S.leaf X).count : ℝ) ≤ t := by exact_mod_cast hc.le
    have hr1 : (0 : ℝ) < (r₀ : ℝ) + 1 := by positivity
    have hH2 : ((heavyRows S r₀ X).card : ℝ) ≤ δ * B / 32 := by
      refine le_of_mul_le_mul_right ?_ hr1
      calc ((heavyRows S r₀ X).card : ℝ) * ((r₀ : ℝ) + 1) ≤ t := hH.trans hct
        _ ≤ δ * (r₀ + 1) * B / 32 := ht
        _ = δ * B / 32 * ((r₀ : ℝ) + 1) := by ring
    have hq0 : (0 : ℝ) ≤ ((heavyRows S r₀ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ :=
      mul_nonneg (Nat.cast_nonneg _) hinv
    have hq : ((heavyRows S r₀ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ δ * μ / 32 := by
      calc ((heavyRows S r₀ X).card : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤ δ * B / 32 * ((2 : ℝ) ^ r)⁻¹ :=
            mul_le_mul_of_nonneg_right hH2 hinv
        _ = δ * μ / 32 := by rw [hμ]; ring
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 Real.exp_one_lt_three.le)]
  · rw [Finset.filter_eq_empty_iff.2 fun ω _ h => hc h.1]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem card_bad5_le (S : Strategy b B) (r r₀ : ℕ) {δ μ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((bad5 S r r₀ δ μ).card : ℝ) ≤
      2 ^ b * Real.exp (-(δ ^ 2 * μ) / (128 * 2 ^ r₀)) *
        (Fintype.card (Sel r B) * Fintype.card (Addr b B)) := by
  refine card_prod_le_fst _ (fun ω => univ.filter fun X : Addr b B =>
      μ / 2 < ((selRows ω).card : ℝ) ∧
      ∃ a : Word b, (1 + δ / 4) * ((selRows ω).card : ℝ) ≤
        ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a) _
    (fun ω X h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩) fun ω => ?_
  by_cases hc : μ / 2 < ((selRows ω).card : ℝ)
  · have hsub : (univ.filter fun X : Addr b B => μ / 2 < ((selRows ω).card : ℝ) ∧
          ∃ a : Word b, (1 + δ / 4) * ((selRows ω).card : ℝ) ≤
            ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a) ⊆
        univ.filter fun X : Addr b B =>
          ∃ a : Word b, (1 + δ / 4) * ((selRows ω).card : ℝ) ≤
            ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a := fun X hX =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hX).2.2⟩
    have h := load_tail S r₀ (selRows ω) (δ := δ / 4) (by positivity) (by linarith)
    rw [div_le_iff₀ card_addr_pos] at h
    refine le_trans (by exact_mod_cast Finset.card_le_card hsub) (h.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by positivity)) card_addr_pos.le))
    have hH : (0 : ℝ) < 2 ^ r₀ := by positivity
    rw [← sub_nonneg]
    have he : -(δ ^ 2 * μ) / (128 * 2 ^ r₀) -
        -((δ / 4) ^ 2 * ((selRows ω).card : ℝ)) / (4 * 2 ^ r₀) =
        δ ^ 2 * (2 * ((selRows ω).card : ℝ) - μ) / (128 * 2 ^ r₀) := by
      field_simp; ring
    rw [he]
    exact div_nonneg (mul_nonneg (sq_nonneg δ) (by linarith)) (by positivity)
  · rw [Finset.filter_eq_empty_iff.2 fun X _ h => hc h.1]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- The probability of the exceptional set. -/
theorem card_badSet_le (S : Strategy b B) (r r₀ : ℕ) {δ μ : ℝ} (hμ : μ = (B : ℝ) / 2 ^ r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℕ) (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32) :
    ((badSet S r r₀ δ μ t).card : ℝ) /
        (Fintype.card (Sel r B) * Fintype.card (Addr b B)) ≤
      ((univ.filter fun X : Addr b B => t ≤ (S.leaf X).count).card : ℝ) /
          Fintype.card (Addr b B)
        + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
        + 2 ^ b * Real.exp (-(δ ^ 2 * μ) / (128 * 2 ^ r₀)) := by
  have hpos : (0 : ℝ) < Fintype.card (Sel r B) * Fintype.card (Addr b B) :=
    mul_pos (card_sel_pos r B) card_addr_pos
  rw [div_le_iff₀ hpos]
  have h1 := card_bad1_le S r t
  have h2 := card_bad2_le b hμ
  have h3 := card_bad3_le b hμ
  have h4 := card_bad4_le S r r₀ hμ t ht
  have h5 := card_bad5_le S r r₀ (μ := μ) hδ hδ1
  have hU : (badSet S r r₀ δ μ t).card ≤ (bad1 S r t).card + (bad2 b r B μ).card +
      (bad3 b r B μ).card + (bad4 S r r₀ δ μ t).card + (bad5 S r r₀ δ μ).card := by
    unfold badSet
    have u1 := Finset.card_union_le (bad1 S r t ∪ bad2 b r B μ ∪ bad3 b r B μ ∪ bad4 S r r₀ δ μ t)
      (bad5 S r r₀ δ μ)
    have u2 := Finset.card_union_le (bad1 S r t ∪ bad2 b r B μ ∪ bad3 b r B μ) (bad4 S r r₀ δ μ t)
    have u3 := Finset.card_union_le (bad1 S r t ∪ bad2 b r B μ) (bad3 b r B μ)
    have u4 := Finset.card_union_le (bad1 S r t) (bad2 b r B μ)
    omega
  have hU' : ((badSet S r r₀ δ μ t).card : ℝ) ≤ (bad1 S r t).card + (bad2 b r B μ).card +
      (bad3 b r B μ).card + (bad4 S r r₀ δ μ t).card + (bad5 S r r₀ δ μ).card := by
    exact_mod_cast hU
  linarith

/-- Outside the exceptional set the restriction is good. -/
theorem good_of_notMem_badSet (S : Strategy b B) {r₀ : ℕ} (hr₀ : r₀ < b) {δ μ : ℝ}
    (hμ0 : 0 ≤ μ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (t : ℕ) (ω : Sel r B) (X : Addr b B)
    (h : (ω, X) ∉ badSet S r r₀ δ μ t) :
    (S.leaf X).count < t ∧
      μ / 4 ≤ ((freeRows (freeOf S r₀ ω X)).card : ℝ) ∧
      ((freeRows (freeOf S r₀ ω X)).card : ℝ) ≤ 3 * μ ∧
      ∀ a : Word b, ∑ i ∈ freeRows (freeOf S r₀ ω X), rowLaw (freeOf S r₀ ω X) X i a ≤
        (1 + δ) * ((freeRows (freeOf S r₀ ω X)).card : ℝ) / 2 ^ b := by
  unfold badSet bad1 bad2 bad3 bad4 bad5 at h
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le,
    not_and, not_exists] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h4' : ((selRows ω ∩ heavyRows S r₀ X).card : ℝ) < δ * μ / 8 := h4 h1
  have h5' : ∀ a : Word b, ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a <
      (1 + δ / 4) * ((selRows ω).card : ℝ) := h5 h2
  have h2' : μ / 2 < ((selRows ω).card : ℝ) := h2
  have h3' : ((selRows ω).card : ℝ) < 3 * μ := h3
  rw [freeRows_freeOf S hr₀ ω X]
  have hsplit : ((goodRows S r₀ ω X).card : ℝ) + ((selRows ω ∩ heavyRows S r₀ X).card : ℝ) =
      (selRows ω).card := by
    have hu : goodRows S r₀ ω X ∪ (selRows ω ∩ heavyRows S r₀ X) = selRows ω := by
      ext i
      simp only [goodRows, heavyRows, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (hh | hh) <;> exact hh.1
      · intro hi
        rcases le_or_gt ((S.leaf X).rowCount i) r₀ with hc | hc
        · exact Or.inl ⟨hi, hc⟩
        · exact Or.inr ⟨hi, hc⟩
    have hd : Disjoint (goodRows S r₀ ω X) (selRows ω ∩ heavyRows S r₀ X) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have a1 : (S.leaf X).rowCount i ≤ r₀ := (Finset.mem_filter.1 hi1).2
      have a2 : r₀ < (S.leaf X).rowCount i :=
        (Finset.mem_filter.1 (Finset.mem_inter.1 hi2).2).2
      omega
    have hcard := Finset.card_union_of_disjoint hd
    rw [hu] at hcard
    exact_mod_cast hcard.symm
  have hm0 : (0 : ℝ) ≤ ((selRows ω ∩ heavyRows S r₀ X).card : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ ((selRows ω).card : ℝ) := Nat.cast_nonneg _
  have hδμ : δ * μ ≤ μ := mul_le_of_le_one_left hμ0 hδ1
  refine ⟨h1, by linarith, by linarith, fun a => ?_⟩
  have hrow : ∀ i ∈ goodRows S r₀ ω X,
      rowLaw (freeOf S r₀ ω X) X i a = Zrow r₀ (S.leaf X) i a / 2 ^ b :=
    fun i hi => rowLaw_freeOf S r₀ ω X hi a
  have hsum : ∑ i ∈ goodRows S r₀ ω X, Zrow r₀ (S.leaf X) i a =
      ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni =>
      Zrow_eq_zero fun hc => hni (Finset.mem_filter.2 ⟨hi, hc.1⟩)
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_div, hsum]
  have h5a := h5' a
  have hm : ((selRows ω ∩ heavyRows S r₀ X).card : ℝ) ≤ δ * ((selRows ω).card : ℝ) / 4 := by
    nlinarith [mul_pos hδ (sub_pos.2 h2')]
  have hfin : ∑ i ∈ selRows ω, Zrow r₀ (S.leaf X) i a ≤
      (1 + δ) * ((goodRows S r₀ ω X).card : ℝ) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) (sub_nonneg.2 hm),
      mul_nonneg (mul_nonneg hn0 hδ.le) (by linarith : (0 : ℝ) ≤ 2 - δ)]
  gcongr

/-- **G3.** The good event: outside an exceptional set of pairs, few bits are
exposed, the number of free rows is between `μ / 4` and `3 μ` for
`μ = B / 2 ^ r`, and the pooled row law is at most `(1 + δ)` times uniform. -/
theorem exists_bad (S : Strategy b B) (r : ℕ) {r₀ : ℕ} (hr₀ : r₀ < b) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (t : ℕ) (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32) :
    ∃ Bad : Finset (Sel r B × Addr b B),
      (Bad.card : ℝ) / (Fintype.card (Sel r B) * Fintype.card (Addr b B)) ≤
        ((univ.filter fun X : Addr b B => t ≤ (S.leaf X).count).card : ℝ) /
            Fintype.card (Addr b B)
          + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
          + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
          + 2 ^ b * Real.exp (-(δ ^ 2 * ((B : ℝ) / 2 ^ r)) / (128 * 2 ^ r₀)) ∧
      ∀ (ω : Sel r B) (X : Addr b B), (ω, X) ∉ Bad →
        (S.leaf X).count < t ∧
        (B : ℝ) / 2 ^ r / 4 ≤ ((freeRows (freeOf S r₀ ω X)).card : ℝ) ∧
        ((freeRows (freeOf S r₀ ω X)).card : ℝ) ≤ 3 * ((B : ℝ) / 2 ^ r) ∧
        ∀ a : Word b, ∑ i ∈ freeRows (freeOf S r₀ ω X), rowLaw (freeOf S r₀ ω X) X i a ≤
          (1 + δ) * ((freeRows (freeOf S r₀ ω X)).card : ℝ) / 2 ^ b :=
  ⟨badSet S r r₀ δ ((B : ℝ) / 2 ^ r) t, card_badSet_le S r r₀ rfl hδ hδ1 t ht,
    fun ω X h => good_of_notMem_badSet S hr₀ (by positivity) hδ hδ1 t ω X h⟩

end

end SelectiveLookup

#print axioms SelectiveLookup.freeConsistent_freeOf
#print axioms SelectiveLookup.freeRows_freeOf
#print axioms SelectiveLookup.exists_bad

module

public import Pins

/-!
# Non-adaptive pins and marks: structure and tails

Probability is counting. For flags `φ` and addresses `X` (independent and
uniform on `Addr b B`) the probability of an event is its count divided by
`(Fintype.card (Addr b B)) ^ 2`.

* Structural facts about `pinPA`, `marks`, `markPA`, `keptRows`, `freeOf5`.
* `flag_tail`: few rows have fewer than `v` free bits.
* `marks_tail`: the number of marks has a geometric tail. The proof runs an
  analysis-only adaptive process on the array of flags and values
  (`Addr b (B + B)`: rows `Fin.castAdd` are flags, rows `Fin.natAdd` are
  values) and uses `Strategy.sum_run_le` with the potential `markPot`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B r : ℕ} {J : Type*} [Fintype J]
variable (kills : J → Fin B → Fin b → Bool → Prop) (price : J → ℝ)

/-! ## Structural facts -/

theorem pinPA_of_free {φ : Addr b B} (X : Addr b B) {i : Fin B} {j : Fin b}
    (h : φ i j = true) : pinPA φ X i j = none := by
  unfold pinPA
  split_ifs
  rfl

theorem pinPA_of_pinned {φ : Addr b B} (X : Addr b B) {i : Fin B} {j : Fin b}
    (h : ¬ φ i j = true) : pinPA φ X i j = some (X i j) := by
  unfold pinPA
  split_ifs
  rfl

theorem pinPA_eq_some {φ X : Addr b B} {i : Fin B} {j : Fin b} {v : Bool}
    (h : pinPA φ X i j = some v) : ¬ φ i j = true ∧ X i j = v := by
  by_cases hc : φ i j = true
  · rw [pinPA_of_free X hc] at h; cases h
  · rw [pinPA_of_pinned X hc] at h; exact ⟨hc, Option.some.inj h⟩

/-- **S1.** -/
theorem pinPA_agrees (φ X : Addr b B) : (pinPA φ X).Agrees X :=
  fun _ _ _ h => (pinPA_eq_some h).2

theorem mem_marks {φ X : Addr b B} {ij : Fin B × Fin b} :
    ij ∈ marks kills price φ X ↔
      φ ij.1 ij.2 = true ∧ 1 ≤ load kills price (pinPA φ X) ij.1 ij.2 := by
  unfold marks
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- **S1.** -/
theorem markPA_eq_none_iff (φ X : Addr b B) (i : Fin B) (j : Fin b) :
    markPA kills price φ X i j = none ↔ φ i j = true ∧ (i, j) ∉ marks kills price φ X := by
  unfold markPA
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) h

theorem markPA_of_pinned {φ : Addr b B} (X : Addr b B) {i : Fin B} {j : Fin b}
    (h : ¬ φ i j = true) : markPA kills price φ X i j = some (X i j) := by
  unfold markPA
  split_ifs with hc
  · exact absurd hc.1 h
  · rfl

/-- **S1.** -/
theorem markPA_agrees (φ X : Addr b B) : (markPA kills price φ X).Agrees X := by
  intro i j v h
  unfold markPA at h
  split_ifs at h
  exact Option.some.inj h

/-- Fewer survivors, smaller load. -/
theorem load_mono (hp : ∀ e, 0 ≤ price e) {π π' : PA b B}
    (h : ∀ e, survives kills π e → survives kills π' e) (i : Fin B) (j : Fin b) :
    load kills price π i j ≤ load kills price π' i j := by
  unfold load
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [mem_filter] at he ⊢
    exact ⟨he.1, h e he.2.1, he.2.2⟩
  · intro e _ _
    exact hp e

/-- **S2.** Every free bit of `markPA` has load less than one. -/
theorem load_markPA_lt (hp : ∀ e, 0 ≤ price e) (φ X : Addr b B) (i : Fin B) (j : Fin b)
    (h : markPA kills price φ X i j = none) :
    load kills price (markPA kills price φ X) i j < 1 := by
  obtain ⟨h1, h2⟩ := (markPA_eq_none_iff kills price φ X i j).1 h
  have hlt : load kills price (pinPA φ X) i j < 1 := by
    by_contra hc
    exact h2 ((mem_marks kills price).2 ⟨h1, not_lt.1 hc⟩)
  refine lt_of_le_of_lt (load_mono kills price hp (fun e he => ?_) i j) hlt
  intro i' j' v hv
  apply he i' j' v
  obtain ⟨hc, hx⟩ := pinPA_eq_some hv
  rw [markPA_of_pinned kills price X hc, hx]

/-- **S3.** -/
theorem pinPA_congr {φ X X' : Addr b B} (h : SameOff (flagBits φ) X X') :
    pinPA φ X' = pinPA φ X := by
  funext i j
  by_cases hc : φ i j = true
  · rw [pinPA_of_free X hc, pinPA_of_free X' hc]
  · rw [pinPA_of_pinned X hc, pinPA_of_pinned X' hc, h i j]
    intro hm
    exact hc (mem_filter.1 hm).2

/-- **S3.** -/
theorem marks_congr {φ X X' : Addr b B} (h : SameOff (flagBits φ) X X') :
    marks kills price φ X' = marks kills price φ X := by
  unfold marks
  rw [pinPA_congr h]

/-- **S3.** -/
theorem rowMarks_congr {φ X X' : Addr b B} (h : SameOff (flagBits φ) X X') (i : Fin B) :
    rowMarks kills price φ X' i = rowMarks kills price φ X i := by
  unfold rowMarks
  rw [marks_congr kills price h]

/-- **S3.** -/
theorem keptRows_congr (u v : ℕ) (ω : Sel r B) {φ X X' : Addr b B}
    (h : SameOff (flagBits φ) X X') :
    keptRows kills price u v ω φ X' = keptRows kills price u v ω φ X := by
  unfold keptRows
  simp only [rowMarks_congr kills price h]

theorem mem_freeOf5 {u v : ℕ} {ω : Sel r B} {φ X : Addr b B} {ij : Fin B × Fin b} :
    ij ∈ freeOf5 kills price u v ω φ X ↔
      ij.1 ∈ keptRows kills price u v ω φ X ∧ φ ij.1 ij.2 = true ∧
        ij ∉ marks kills price φ X := by
  unfold freeOf5 freeBits
  rw [mem_filter, markPA_eq_none_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- **S3.** -/
theorem freeOf5_congr (u v : ℕ) (ω : Sel r B) {φ X X' : Addr b B}
    (h : SameOff (flagBits φ) X X') :
    freeOf5 kills price u v ω φ X' = freeOf5 kills price u v ω φ X := by
  ext ij
  rw [mem_freeOf5, mem_freeOf5, keptRows_congr kills price u v ω h, marks_congr kills price h]

/-- **S3.** -/
theorem freeOf5_subset_flagBits (u v : ℕ) (ω : Sel r B) (φ X : Addr b B) :
    freeOf5 kills price u v ω φ X ⊆ flagBits φ := by
  intro ij hij
  exact mem_filter.2 ⟨mem_univ _, ((mem_freeOf5 kills price).1 hij).2.1⟩

/-- **S3.** The final free set does not change inside its cube. -/
theorem freeConsistent_freeOf5 (u v : ℕ) (ω : Sel r B) (φ : Addr b B) :
    FreeConsistent (freeOf5 kills price u v ω φ) := by
  intro X X' h
  exact freeOf5_congr kills price u v ω fun i j hij =>
    h i j fun hm => hij (freeOf5_subset_flagBits kills price u v ω φ X hm)

/-- **S4.** A kept row has at least `u` final free bits. -/
theorem le_card_free_of_kept {u v : ℕ} {ω : Sel r B} {φ X : Addr b B} {i : Fin B}
    (hi : i ∈ keptRows kills price u v ω φ X) :
    u ≤ (univ.filter fun j : Fin b => (i, j) ∈ freeOf5 kills price u v ω φ X).card := by
  have hk : v ≤ flagFree φ i ∧ rowMarks kills price φ X i + u ≤ v := by
    unfold keptRows at hi
    exact (mem_filter.1 hi).2
  have heq : (univ.filter fun j : Fin b => (i, j) ∈ freeOf5 kills price u v ω φ X) =
      (univ.filter fun j : Fin b => φ i j = true) \
        (univ.filter fun j : Fin b => (i, j) ∈ marks kills price φ X) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_freeOf5, hi]
  rw [heq]
  have hsd := Finset.le_card_sdiff (univ.filter fun j : Fin b => (i, j) ∈ marks kills price φ X)
    (univ.filter fun j : Fin b => φ i j = true)
  unfold flagFree rowMarks at hk
  omega

/-- **S4.** -/
theorem freeRows_freeOf5 {u v : ℕ} (hu : 1 ≤ u) (ω : Sel r B) (φ X : Addr b B) :
    freeRows (freeOf5 kills price u v ω φ X) = keptRows kills price u v ω φ X := by
  ext i
  unfold freeRows
  rw [mem_image]
  constructor
  · rintro ⟨ij, hij, rfl⟩
    exact ((mem_freeOf5 kills price).1 hij).1
  · intro hi
    have hc := le_card_free_of_kept kills price hi
    have hpos : 0 < (univ.filter fun j : Fin b =>
        (i, j) ∈ freeOf5 kills price u v ω φ X).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    exact ⟨(i, j), (mem_filter.1 hj).2, rfl⟩

/-- **S4.** -/
theorem flagFree_eq (φ : Addr b B) (i : Fin B) :
    flagFree φ i = (univ.filter fun j : Fin b => (i, j) ∈ flagBits φ).card := by
  unfold flagFree
  refine congrArg Finset.card ?_
  ext j
  simp [flagBits]

theorem sum_rowMarks (φ X : Addr b B) :
    ∑ i, rowMarks kills price φ X i = (marks kills price φ X).card := by
  unfold rowMarks
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.2 ⟨(mem_filter.1 hj).2, rfl⟩
  · intro j _ j' _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨i', j⟩ h
    obtain ⟨hm, hi⟩ := mem_filter.1 h
    have hi' : i' = i := hi
    subst hi'
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hm⟩, rfl⟩

/-- **S5.** A row with more than `v - u` marks has at least `v + 1 - u`. -/
theorem card_marked_rows_mul (u v : ℕ) (φ X : Addr b B) :
    (univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card * (v + 1 - u) ≤
      (marks kills price φ X).card := by
  rw [← sum_rowMarks]
  calc (univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u).card * (v + 1 - u)
      = ∑ _i ∈ univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u, (v + 1 - u) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ univ.filter fun i : Fin B => v < rowMarks kills price φ X i + u,
          rowMarks kills price φ X i :=
        Finset.sum_le_sum fun i hi => by
          have := (mem_filter.1 hi).2
          omega
    _ ≤ ∑ i, rowMarks kills price φ X i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## Flag tail -/

theorem sum_exp_neg_free (b : ℕ) :
    ∑ w : Word b, Real.exp (-((univ.filter fun j => w j = true).card : ℝ)) =
      2 ^ b * rho ^ b := by
  have hpt : ∀ w : Word b, Real.exp (-((univ.filter fun j => w j = true).card : ℝ)) =
      ∏ j, (if w j = true then Real.exp (-1) else 1) := by
    intro w
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1
    ring
  have hfac := Fintype.prod_sum (fun (_ : Fin b) (x : Bool) =>
    (if x = true then Real.exp (-1) else (1 : ℝ)))
  rw [Finset.sum_congr rfl fun w _ => hpt w]
  refine hfac.symm.trans ?_
  simp only [Fintype.sum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow]
  congr 1
  unfold rho
  simp
  ring

/-- All rows of `T` are deficient with probability at most `q ^ |T|`. -/
theorem flag_rows_count (v : ℕ) (T : Finset (Fin B)) :
    ((univ.filter fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v).card : ℝ) ≤
      Fintype.card (Addr b B) * (Real.exp v * rho ^ b) ^ T.card := by
  obtain ⟨g, hg⟩ : ∃ g : Fin B → Word b → ℝ, g = fun i w =>
      if i ∈ T then Real.exp v * Real.exp (-((univ.filter fun j => w j = true).card : ℝ))
      else 1 := ⟨_, rfl⟩
  have hg0 : ∀ i w, 0 ≤ g i w := by
    intro i w
    rw [hg]
    dsimp only
    split_ifs <;> positivity
  have hm := card_filter_le_sum (fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v)
    (fun φ => ∏ i, g i (φ i))
    (fun φ => Finset.prod_nonneg fun i _ => hg0 i (φ i))
    (fun φ hφ => by
      calc (1 : ℝ) = ∏ _i : Fin B, (1 : ℝ) := by simp
        _ ≤ ∏ i, g i (φ i) := by
          refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => ?_
          rw [hg]
          dsimp only
          split_ifs with hi
          · have h1 : (flagFree φ i : ℝ) < v := by exact_mod_cast hφ i hi
            unfold flagFree at h1
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith)
          · exact le_rfl)
  have hfac := Fintype.prod_sum (fun (i : Fin B) (w : Word b) => g i w)
  have hrow : ∀ i : Fin B, ∑ w : Word b, g i w =
      2 ^ b * (if i ∈ T then Real.exp v * rho ^ b else 1) := by
    intro i
    rw [hg]
    dsimp only
    split_ifs with hi
    · rw [← Finset.mul_sum, sum_exp_neg_free]; ring
    · simp
  have hcard : (Fintype.card (Addr b B) : ℝ) = ((2 : ℝ) ^ b) ^ B := by simp
  calc ((univ.filter fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v).card : ℝ)
      ≤ ∑ φ : Addr b B, ∏ i, g i (φ i) := hm
    _ = ∏ i : Fin B, ∑ w : Word b, g i w := hfac.symm
    _ = ∏ i : Fin B, (2 ^ b * (if i ∈ T then Real.exp v * rho ^ b else 1)) :=
        Finset.prod_congr rfl fun i _ => hrow i
    _ = Fintype.card (Addr b B) * (Real.exp v * rho ^ b) ^ T.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcard]

/-- **Flag tail.** At least `n` rows have fewer than `v` free bits with
probability at most `2 ^ B * (e ^ v * ((1 + e⁻¹) / 2) ^ b) ^ n`. -/
theorem flag_tail (v n : ℕ) :
    ((univ.filter fun φ : Addr b B =>
        n ≤ (univ.filter fun i : Fin B => flagFree φ i < v).card).card : ℝ)
        / Fintype.card (Addr b B) ≤
      2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ n := by
  rw [div_le_iff₀ card_addr_pos]
  have hsub : (univ.filter fun φ : Addr b B =>
        n ≤ (univ.filter fun i : Fin B => flagFree φ i < v).card) ⊆
      (powersetCard n (univ : Finset (Fin B))).biUnion fun T =>
        univ.filter fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v := by
    intro φ hφ
    obtain ⟨T, hT, hTn⟩ := Finset.exists_subset_card_eq (mem_filter.1 hφ).2
    exact mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hTn⟩,
      mem_filter.2 ⟨mem_univ _, fun i hi => (mem_filter.1 (hT hi)).2⟩⟩
  have hq : (0 : ℝ) ≤ Real.exp v * rho ^ b :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg rho_pos.le _)
  have hnum : (((powersetCard n (univ : Finset (Fin B))).card : ℕ) : ℝ) ≤ 2 ^ B := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_two_pow B n
  calc ((univ.filter fun φ : Addr b B =>
        n ≤ (univ.filter fun i : Fin B => flagFree φ i < v).card).card : ℝ)
      ≤ (((powersetCard n (univ : Finset (Fin B))).biUnion fun T =>
          univ.filter fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ T ∈ powersetCard n (univ : Finset (Fin B)),
          ((univ.filter fun φ : Addr b B => ∀ i ∈ T, flagFree φ i < v).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ powersetCard n (univ : Finset (Fin B)),
          (Fintype.card (Addr b B) * (Real.exp v * rho ^ b) ^ n : ℝ) :=
        Finset.sum_le_sum fun T hT => by
          have h := flag_rows_count (b := b) v T
          rw [(mem_powersetCard.1 hT).2] at h
          exact h
    _ = ((powersetCard n (univ : Finset (Fin B))).card : ℝ) *
          (Fintype.card (Addr b B) * (Real.exp v * rho ^ b) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ B * (Fintype.card (Addr b B) * (Real.exp v * rho ^ b) ^ n) :=
        mul_le_mul_of_nonneg_right hnum
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _))
    _ = 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ n * Fintype.card (Addr b B) := by
        unfold rho; ring

/-! ## The analysis process for the mark count

States are partial assignments of the array of flags (rows `Fin.castAdd`) and
values (rows `Fin.natAdd`). -/

/-- The flag entry of a state. -/
def fl (σ : PA b (B + B)) (i : Fin B) (j : Fin b) : Option Bool := σ (Fin.castAdd B i) j

/-- The value entry of a state. -/
def vl (σ : PA b (B + B)) (i : Fin B) (j : Fin b) : Option Bool := σ (Fin.natAdd B i) j

theorem castAdd_ne_natAdd' (i i' : Fin B) : Fin.castAdd B i' ≠ Fin.natAdd B i := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

theorem fl_set_flag (σ : PA b (B + B)) (i : Fin B) (j : Fin b) (w : Bool) (i' : Fin B)
    (j' : Fin b) :
    fl (σ.set (Fin.castAdd B i) j w) i' j' = if i' = i ∧ j' = j then some w else fl σ i' j' := by
  unfold fl
  rw [PA.set_apply]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc; simp
  · have hc' : ¬(Fin.castAdd B i' = Fin.castAdd B i ∧ j' = j) := fun h =>
      hc ⟨Fin.castAdd_injective _ _ h.1, h.2⟩
    simp only [hc, hc', ite_false]

theorem fl_set_val (σ : PA b (B + B)) (i : Fin B) (j : Fin b) (w : Bool) (i' : Fin B)
    (j' : Fin b) : fl (σ.set (Fin.natAdd B i) j w) i' j' = fl σ i' j' := by
  unfold fl
  rw [PA.set_apply]
  have hc' : ¬(Fin.castAdd B i' = Fin.natAdd B i ∧ j' = j) := fun h =>
    castAdd_ne_natAdd' i i' h.1
  simp only [hc', ite_false]

theorem vl_set_val (σ : PA b (B + B)) (i : Fin B) (j : Fin b) (w : Bool) (i' : Fin B)
    (j' : Fin b) :
    vl (σ.set (Fin.natAdd B i) j w) i' j' = if i' = i ∧ j' = j then some w else vl σ i' j' := by
  unfold vl
  rw [PA.set_apply]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc; simp
  · have hc' : ¬(Fin.natAdd B i' = Fin.natAdd B i ∧ j' = j) := fun h =>
      hc ⟨Fin.natAdd_injective _ _ h.1, h.2⟩
    simp only [hc, hc', ite_false]

theorem vl_set_flag (σ : PA b (B + B)) (i : Fin B) (j : Fin b) (w : Bool) (i' : Fin B)
    (j' : Fin b) : vl (σ.set (Fin.castAdd B i) j w) i' j' = vl σ i' j' := by
  unfold vl
  rw [PA.set_apply]
  have hc' : ¬(Fin.natAdd B i' = Fin.castAdd B i ∧ j' = j) := fun h =>
    castAdd_ne_natAdd' i' i h.1.symm
  simp only [hc', ite_false]

/-- The revealed values of the queried pinned bits. -/
def piOf (σ : PA b (B + B)) : PA b B := fun i j => if fl σ i j = some false then vl σ i j else none

/-- The pending bits: flag revealed as pinned, value not yet revealed. -/
def pend (σ : PA b (B + B)) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => fl σ ij.1 ij.2 = some false ∧ vl σ ij.1 ij.2 = none

/-- The bits whose flag has been revealed. -/
def flagged (σ : PA b (B + B)) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => fl σ ij.1 ij.2 ≠ none

section Updates

variable {σ : PA b (B + B)} {i : Fin B} {j : Fin b}

theorem piOf_set_flag (hf : fl σ i j = none) (hv : vl σ i j = none) (w : Bool) :
    piOf (σ.set (Fin.castAdd B i) j w) = piOf σ := by
  funext i' j'
  unfold piOf
  rw [fl_set_flag, vl_set_flag]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc
    simp [hf, hv]
  · simp [hc]

theorem pend_set_flag_true (hf : fl σ i j = none) :
    pend (σ.set (Fin.castAdd B i) j true) = pend σ := by
  ext ⟨i', j'⟩
  simp only [pend, mem_filter, mem_univ, true_and, fl_set_flag, vl_set_flag]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc
    simp [hf]
  · simp [hc]

theorem pend_set_flag_false (hf : fl σ i j = none) (hv : vl σ i j = none) :
    pend (σ.set (Fin.castAdd B i) j false) = insert (i, j) (pend σ) := by
  ext ⟨i', j'⟩
  simp only [pend, mem_filter, mem_univ, true_and, fl_set_flag, vl_set_flag, mem_insert,
    Prod.mk.injEq]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc
    simp [hv]
  · simp [hc]

theorem flagged_set_flag (w : Bool) :
    flagged (σ.set (Fin.castAdd B i) j w) = insert (i, j) (flagged σ) := by
  ext ⟨i', j'⟩
  simp only [flagged, mem_filter, mem_univ, true_and, fl_set_flag, mem_insert, Prod.mk.injEq]
  by_cases hc : i' = i ∧ j' = j
  · simp [hc]
  · simp [hc]

theorem card_flagged_set_flag (hf : fl σ i j = none) (w : Bool) :
    (flagged (σ.set (Fin.castAdd B i) j w)).card = (flagged σ).card + 1 := by
  rw [flagged_set_flag, Finset.card_insert_of_notMem]
  intro h
  exact (mem_filter.1 h).2 hf

theorem piOf_none_of_val (hv : vl σ i j = none) : piOf σ i j = none := by
  unfold piOf
  rw [hv]
  simp

theorem piOf_set_val (hf : fl σ i j = some false) (w : Bool) :
    piOf (σ.set (Fin.natAdd B i) j w) = (piOf σ).set i j w := by
  funext i' j'
  unfold piOf
  rw [fl_set_val, vl_set_val, PA.set_apply]
  by_cases hc : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc
    simp [hf]
  · simp [hc]

theorem pend_set_val (w : Bool) :
    pend (σ.set (Fin.natAdd B i) j w) = (pend σ).erase (i, j) := by
  ext ⟨i', j'⟩
  simp only [pend, mem_filter, mem_univ, true_and, fl_set_val, vl_set_val, mem_erase, ne_eq,
    Prod.mk.injEq]
  by_cases hc : i' = i ∧ j' = j
  · simp [hc]
  · simp [hc]

theorem flagged_set_val (w : Bool) :
    flagged (σ.set (Fin.natAdd B i) j w) = flagged σ := by
  ext ⟨i', j'⟩
  simp only [flagged, mem_filter, mem_univ, true_and, fl_set_val]

end Updates

/-- The analysis strategy: resolve a pending value; otherwise query the flag of
an unqueried bit whose current load is at least one. -/
def markStrategy : Strategy b (B + B) := fun σ =>
  if h : ∃ ij : Fin B × Fin b, fl σ ij.1 ij.2 = some false ∧ vl σ ij.1 ij.2 = none then
    some (Fin.natAdd B (Classical.choose h).1, (Classical.choose h).2)
  else if h' : ∃ ij : Fin B × Fin b, fl σ ij.1 ij.2 = none ∧ vl σ ij.1 ij.2 = none ∧
      1 ≤ load kills price (piOf σ) ij.1 ij.2 then
    some (Fin.castAdd B (Classical.choose h').1, (Classical.choose h').2)
  else none

theorem markStrategy_spec (σ : PA b (B + B)) :
    (markStrategy kills price σ = none ∧ pend σ = ∅ ∧
        ∀ i j, fl σ i j = none → vl σ i j = none → load kills price (piOf σ) i j < 1) ∨
      (∃ i j, markStrategy kills price σ = some (Fin.natAdd B i, j) ∧
        fl σ i j = some false ∧ vl σ i j = none) ∨
      ∃ i j, markStrategy kills price σ = some (Fin.castAdd B i, j) ∧ pend σ = ∅ ∧
        fl σ i j = none ∧ vl σ i j = none ∧ 1 ≤ load kills price (piOf σ) i j := by
  have hpe : (¬∃ ij : Fin B × Fin b, fl σ ij.1 ij.2 = some false ∧ vl σ ij.1 ij.2 = none) →
      pend σ = ∅ := fun h =>
    Finset.eq_empty_of_forall_notMem fun ij hij => h ⟨ij, (mem_filter.1 hij).2⟩
  unfold markStrategy
  split_ifs with h h'
  · right; left
    exact ⟨(Classical.choose h).1, (Classical.choose h).2, rfl, Classical.choose_spec h⟩
  · right; right
    exact ⟨(Classical.choose h').1, (Classical.choose h').2, rfl, hpe h,
      Classical.choose_spec h'⟩
  · left
    refine ⟨rfl, hpe h, fun i j hf hv => ?_⟩
    by_contra hlt
    exact h' ⟨(i, j), hf, hv, not_lt.1 hlt⟩

/-- The base of the mark tail. -/
def rho2 : ℝ := (3 + Real.exp (-1)) / 4

theorem rho2_eq : rho2 = (1 + rho) / 2 := by unfold rho2 rho; ring

theorem rho2_pos : 0 < rho2 := by unfold rho2; positivity

theorem rho2_le_one : rho2 ≤ 1 := by
  rw [rho2_eq]
  have := rho_le_one
  linarith

/-- The weight of the pending state. -/
def markW (σ : PA b (B + B)) : ℝ :=
  if ∃ u : Fin B × Fin b, pend σ = {u} ∧ 1 ≤ load kills price (piOf σ) u.1 u.2 then rho else 1

theorem markW_eq_rho {σ : PA b (B + B)}
    (h : ∃ u : Fin B × Fin b, pend σ = {u} ∧ 1 ≤ load kills price (piOf σ) u.1 u.2) :
    markW kills price σ = rho := by
  unfold markW
  split_ifs
  rfl

theorem markW_eq_one {σ : PA b (B + B)}
    (h : ¬∃ u : Fin B × Fin b, pend σ = {u} ∧ 1 ≤ load kills price (piOf σ) u.1 u.2) :
    markW kills price σ = 1 := by
  unfold markW
  split_ifs
  rfl

theorem markW_of_empty {σ : PA b (B + B)} (h : pend σ = ∅) : markW kills price σ = 1 :=
  markW_eq_one kills price (by
    rintro ⟨u, hu, -⟩
    rw [h] at hu
    exact Finset.singleton_ne_empty u hu.symm)

theorem markW_le_one (σ : PA b (B + B)) : markW kills price σ ≤ 1 := by
  unfold markW
  split_ifs
  · exact rho_le_one
  · exact le_rfl

theorem markW_pos (σ : PA b (B + B)) : 0 < markW kills price σ := by
  unfold markW
  split_ifs
  · exact rho_pos
  · exact one_pos

/-- The potential of the mark tail. -/
def markPot (σ : PA b (B + B)) : ℝ :=
  rho2⁻¹ ^ (flagged σ).card * (markW kills price σ * Real.exp (surv kills price (piOf σ)))

theorem markPot_nonneg (σ : PA b (B + B)) : 0 ≤ markPot kills price σ :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 rho2_pos.le) _)
    (mul_nonneg (markW_pos kills price σ).le (Real.exp_pos _).le)

theorem markPot_empty :
    markPot kills price (PA.empty : PA b (B + B)) = Real.exp (∑ e, price e) := by
  have h1 : flagged (PA.empty : PA b (B + B)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun ij hij => (mem_filter.1 hij).2 rfl
  have h2 : pend (PA.empty : PA b (B + B)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun ij hij => by
      have := (mem_filter.1 hij).2.1
      simp [fl, PA.empty] at this
  have h3 : piOf (PA.empty : PA b (B + B)) = PA.empty := by
    funext i j
    simp [piOf, fl, PA.empty]
  unfold markPot
  rw [h1, markW_of_empty kills price h2, h3, surv_empty, Finset.card_empty, pow_zero, one_mul,
    one_mul]

/-- The supermartingale step, valid at every state. -/
theorem markPot_step (hp : ∀ e, 0 ≤ price e) (σ : PA b (B + B)) (i' : Fin (B + B)) (j : Fin b)
    (hS : markStrategy kills price σ = some (i', j)) :
    (markPot kills price (σ.set i' j false) + markPot kills price (σ.set i' j true)) / 2 ≤
      markPot kills price σ := by
  have hA : 0 ≤ rho2⁻¹ ^ (flagged σ).card := pow_nonneg (inv_nonneg.2 rho2_pos.le) _
  rcases markStrategy_spec kills price σ with ⟨h0, -⟩ | ⟨i, j0, hT, hf, hv⟩ |
    ⟨i, j0, hT, hpe, hf, hv, hl⟩
  · rw [h0] at hS; cases hS
  · -- a value step
    rw [hT] at hS
    cases hS
    have hπ := piOf_none_of_val hv
    have hk0 := killed_nonneg kills price hp (piOf σ) i j false
    have hk1 := killed_nonneg kills price hp (piOf σ) i j true
    have hmem : (i, j) ∈ pend σ := mem_filter.2 ⟨mem_univ _, hf, hv⟩
    have hx0 : Real.exp (-killed kills price (piOf σ) i j false) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hx1 : Real.exp (-killed kills price (piOf σ) i j true) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have key : (markW kills price (σ.set (Fin.natAdd B i) j false) *
          Real.exp (-killed kills price (piOf σ) i j false) +
        markW kills price (σ.set (Fin.natAdd B i) j true) *
          Real.exp (-killed kills price (piOf σ) i j true)) / 2 ≤ markW kills price σ := by
      by_cases hex : ∃ u : Fin B × Fin b, pend σ = {u} ∧
          1 ≤ load kills price (piOf σ) u.1 u.2
      · obtain ⟨u, hu, hl⟩ := hex
        have hu' : (i, j) = u := by
          rw [hu] at hmem
          exact Finset.mem_singleton.1 hmem
        subst hu'
        have hem : ∀ w, pend (σ.set (Fin.natAdd B i) j w) = ∅ := by
          intro w
          rw [pend_set_val, hu]
          simp
        rw [markW_of_empty kills price (hem false), markW_of_empty kills price (hem true),
          markW_eq_rho kills price ⟨(i, j), hu, hl⟩]
        have hk := load_le_killed kills price hp (piOf σ) i j
        have hexp := exp_pair_le hk0 hk1 (by linarith)
        unfold rho
        linarith
      · rw [markW_eq_one kills price hex]
        have a0 := markW_le_one kills price (σ.set (Fin.natAdd B i) j false)
        have a1 := markW_le_one kills price (σ.set (Fin.natAdd B i) j true)
        have c0 := mul_le_mul a0 hx0 (Real.exp_pos _).le zero_le_one
        have c1 := mul_le_mul a1 hx1 (Real.exp_pos _).le zero_le_one
        linarith
    unfold markPot
    rw [flagged_set_val, flagged_set_val, piOf_set_val hf, piOf_set_val hf,
      surv_set kills price hπ, surv_set kills price hπ, sub_eq_add_neg, sub_eq_add_neg,
      Real.exp_add, Real.exp_add]
    have hE := (Real.exp_pos (surv kills price (piOf σ))).le
    calc (rho2⁻¹ ^ (flagged σ).card * (markW kills price (σ.set (Fin.natAdd B i) j false) *
            (Real.exp (surv kills price (piOf σ)) *
              Real.exp (-killed kills price (piOf σ) i j false))) +
          rho2⁻¹ ^ (flagged σ).card * (markW kills price (σ.set (Fin.natAdd B i) j true) *
            (Real.exp (surv kills price (piOf σ)) *
              Real.exp (-killed kills price (piOf σ) i j true)))) / 2
        = rho2⁻¹ ^ (flagged σ).card * Real.exp (surv kills price (piOf σ)) *
            ((markW kills price (σ.set (Fin.natAdd B i) j false) *
              Real.exp (-killed kills price (piOf σ) i j false) +
            markW kills price (σ.set (Fin.natAdd B i) j true) *
              Real.exp (-killed kills price (piOf σ) i j true)) / 2) := by ring
      _ ≤ rho2⁻¹ ^ (flagged σ).card * Real.exp (surv kills price (piOf σ)) *
            markW kills price σ := mul_le_mul_of_nonneg_left key (mul_nonneg hA hE)
      _ = _ := by ring
  · -- a flag step
    rw [hT] at hS
    cases hS
    have hpf : pend (σ.set (Fin.castAdd B i) j false) = {(i, j)} := by
      rw [pend_set_flag_false hf hv, hpe]
      rfl
    have hpt : pend (σ.set (Fin.castAdd B i) j true) = ∅ := by
      rw [pend_set_flag_true hf, hpe]
    have hwf : markW kills price (σ.set (Fin.castAdd B i) j false) = rho :=
      markW_eq_rho kills price ⟨(i, j), hpf, by rw [piOf_set_flag hf hv]; exact hl⟩
    have hinv : rho2⁻¹ * ((rho + 1) / 2) = 1 := by
      rw [rho2_eq, add_comm]
      exact inv_mul_cancel₀ (by have := rho_pos; linarith)
    unfold markPot
    rw [card_flagged_set_flag hf, card_flagged_set_flag hf, piOf_set_flag hf hv,
      piOf_set_flag hf hv, hwf, markW_of_empty kills price hpt, markW_of_empty kills price hpe,
      pow_succ]
    refine le_of_eq ?_
    calc (rho2⁻¹ ^ (flagged σ).card * rho2⁻¹ * (rho * Real.exp (surv kills price (piOf σ))) +
          rho2⁻¹ ^ (flagged σ).card * rho2⁻¹ * (1 * Real.exp (surv kills price (piOf σ)))) / 2
        = rho2⁻¹ ^ (flagged σ).card * Real.exp (surv kills price (piOf σ)) *
            (rho2⁻¹ * ((rho + 1) / 2)) := by ring
      _ = _ := by rw [hinv]; ring

/-- Along the run, a revealed value has a revealed flag. -/
theorem flagFirst_run (Z : Addr b (B + B)) (n : ℕ) (i : Fin B) (j : Fin b)
    (h : fl ((markStrategy kills price).run Z n) i j = none) :
    vl ((markStrategy kills price).run Z n) i j = none := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [Strategy.run_succ] at h ⊢
    rcases (markStrategy kills price).step_cases Z ((markStrategy kills price).run Z n) with
      h1 | ⟨i', j', hS, -, h1⟩
    · rw [h1] at h ⊢; exact ih i j h
    · rw [h1] at h ⊢
      rcases markStrategy_spec kills price ((markStrategy kills price).run Z n) with
        ⟨h0, -⟩ | ⟨i0, j0, hT, hf, -⟩ | ⟨i0, j0, hT, -, -, hv, -⟩
      · rw [h0] at hS; cases hS
      · rw [hT] at hS
        cases hS
        rw [fl_set_val] at h
        rw [vl_set_val]
        split_ifs with hc
        · obtain ⟨rfl, rfl⟩ := hc
          rw [hf] at h; cases h
        · exact ih i j h
      · rw [hT] at hS
        cases hS
        rw [fl_set_flag] at h
        rw [vl_set_flag]
        split_ifs at h with hc
        exact ih i j h

/-- At the leaf nothing is pending and every bit with an unrevealed flag has
current load less than one. -/
theorem markLeaf_facts (Z : Addr b (B + B)) :
    pend ((markStrategy kills price).leaf Z) = ∅ ∧
      ∀ i j, fl ((markStrategy kills price).leaf Z) i j = none →
        load kills price (piOf ((markStrategy kills price).leaf Z)) i j < 1 := by
  rcases markStrategy_spec kills price ((markStrategy kills price).leaf Z) with
    ⟨-, hpe, hlt⟩ | ⟨i, j, hT, -, hv⟩ | ⟨i, j, hT, -, hf, -, -⟩
  · exact ⟨hpe, fun i j hf => hlt i j hf (flagFirst_run kills price Z _ i j hf)⟩
  · rcases (markStrategy kills price).leaf_stop Z with h0 | ⟨i'', j'', hS', hn'⟩
    · rw [h0] at hT; cases hT
    · rw [hT] at hS'; cases hS'; exact absurd hv hn'
  · rcases (markStrategy kills price).leaf_stop Z with h0 | ⟨i'', j'', hS', hn'⟩
    · rw [h0] at hT; cases hT
    · rw [hT] at hS'; cases hS'; exact absurd hf hn'

omit [Fintype J] in
theorem survives_piOf {Z : Addr b (B + B)} {σ : PA b (B + B)} (hσ : σ.Agrees Z) (e : J)
    (h : survives kills
      (pinPA (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i))) e) :
    survives kills (piOf σ) e := by
  intro i j v hv
  apply h i j v
  unfold piOf at hv
  split_ifs at hv with hc
  have h1 : Z (Fin.castAdd B i) j = false := hσ _ _ _ hc
  have h2 : Z (Fin.natAdd B i) j = v := hσ _ _ _ hv
  rw [pinPA_of_pinned _ (by rw [h1]; simp), h2]

/-- Every marked bit has its flag revealed at the leaf. -/
theorem marks_subset_flagged (hp : ∀ e, 0 ≤ price e) (Z : Addr b (B + B)) :
    marks kills price (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i)) ⊆
      flagged ((markStrategy kills price).leaf Z) := by
  intro ij hij
  have hm := ((mem_marks kills price).1 hij).2
  by_contra hnot
  have hf : fl ((markStrategy kills price).leaf Z) ij.1 ij.2 = none := by
    by_contra hc
    exact hnot (mem_filter.2 ⟨mem_univ _, hc⟩)
  have h1 := (markLeaf_facts kills price Z).2 _ _ hf
  have h2 := load_mono kills price hp
    (fun e he => survives_piOf kills ((markStrategy kills price).agrees_run Z ((B + B) * b)) e he)
    ij.1 ij.2
  have h3 : load kills price (piOf ((markStrategy kills price).leaf Z)) ij.1 ij.2 =
      load kills price (piOf ((markStrategy kills price).run Z ((B + B) * b))) ij.1 ij.2 := rfl
  linarith

/-- Flags and values as one array. -/
def splitEquiv (b B : ℕ) : Addr b (B + B) ≃ Addr b B × Addr b B where
  toFun Z := (fun i => Z (Fin.castAdd B i), fun i => Z (Fin.natAdd B i))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun i => Fin.append_right _ _ i)

theorem marks_tail_aux (hp : ∀ e, 0 ≤ price e) (t : ℕ) :
    ((univ.filter fun Z : Addr b (B + B) => t ≤ (marks kills price
        (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i))).card).card : ℝ) ≤
      Fintype.card (Addr b (B + B)) * (Real.exp (∑ e, price e) * rho2 ^ t) := by
  have hsum := (markStrategy kills price).sum_run_le (markPot kills price)
    (fun σ i j hS _ => markPot_step kills price hp σ i j hS) ((B + B) * b)
  have hinv : 1 ≤ rho2⁻¹ := (one_le_inv₀ rho2_pos).2 rho2_le_one
  have hmark := card_filter_le_sum
    (fun Z : Addr b (B + B) => t ≤ (marks kills price
        (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i))).card)
    (fun Z => rho2 ^ t * markPot kills price ((markStrategy kills price).leaf Z))
    (fun Z => mul_nonneg (pow_nonneg rho2_pos.le _) (markPot_nonneg kills price _))
    (fun Z hZ => by
      have hc := Finset.card_le_card (marks_subset_flagged kills price hp Z)
      have h1 : rho2⁻¹ ^ t ≤ rho2⁻¹ ^ (flagged ((markStrategy kills price).leaf Z)).card :=
        pow_le_pow_right₀ hinv (hZ.trans hc)
      have h2 : 1 ≤ Real.exp (surv kills price (piOf ((markStrategy kills price).leaf Z))) :=
        Real.one_le_exp (surv_nonneg kills price hp _)
      have h3 : rho2 ^ t * rho2⁻¹ ^ t = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ rho2_pos.ne', one_pow]
      unfold markPot
      rw [markW_of_empty kills price (markLeaf_facts kills price Z).1, one_mul]
      calc (1 : ℝ) = rho2 ^ t * (rho2⁻¹ ^ t * 1) := by rw [mul_one, h3]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 zero_le_one (pow_nonneg (inv_nonneg.2 rho2_pos.le) _))
            (pow_nonneg rho2_pos.le _))
  calc ((univ.filter fun Z : Addr b (B + B) => t ≤ (marks kills price
        (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i))).card).card : ℝ)
      ≤ ∑ Z, rho2 ^ t * markPot kills price ((markStrategy kills price).leaf Z) := hmark
    _ = rho2 ^ t * ∑ Z, markPot kills price ((markStrategy kills price).run Z ((B + B) * b)) := by
        rw [Finset.mul_sum]; rfl
    _ ≤ rho2 ^ t * (Fintype.card (Addr b (B + B)) * markPot kills price PA.empty) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg rho2_pos.le _)
    _ = Fintype.card (Addr b (B + B)) * (Real.exp (∑ e, price e) * rho2 ^ t) := by
        rw [markPot_empty]; ring

/-- **Mark count tail.** Over independent uniform flags `p.1` and addresses
`p.2`, at least `t` bits are marked with probability at most
`exp (∑ price) * ((3 + e⁻¹) / 4) ^ t`. -/
theorem marks_tail (hp : ∀ e, 0 ≤ price e) (t : ℕ) :
    ((univ.filter fun p : Addr b B × Addr b B => t ≤ (marks kills price p.1 p.2).card).card : ℝ)
        / (Fintype.card (Addr b B) : ℝ) ^ 2 ≤
      Real.exp (∑ e, price e) * ((3 + Real.exp (-1)) / 4) ^ t := by
  have hc : (univ.filter fun p : Addr b B × Addr b B =>
        t ≤ (marks kills price p.1 p.2).card).card =
      (univ.filter fun Z : Addr b (B + B) => t ≤ (marks kills price
        (fun i => Z (Fin.castAdd B i)) (fun i => Z (Fin.natAdd B i))).card).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr ((splitEquiv b B).subtypeEquiv fun _ => Iff.rfl).symm
  have hcard : (Fintype.card (Addr b (B + B)) : ℝ) = (Fintype.card (Addr b B) : ℝ) ^ 2 := by
    rw [Fintype.card_congr (splitEquiv b B), Fintype.card_prod]
    push_cast
    ring
  have haux := marks_tail_aux kills price hp t
  rw [div_le_iff₀ (pow_pos card_addr_pos 2), hc]
  rw [hcard] at haux
  unfold rho2 at haux
  linarith

end

end SelectiveLookup

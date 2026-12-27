module

public import Exposure

/-!
# Tails for the exposure process: load martingale and independent selection

Probabilities are counts divided by `Fintype.card`, as in `Exposure`.

* Part C: for any strategy, the likelihood ratios `Zrow` of the lightly
  exposed rows. `expect_loadPot_le` (the product martingale), `load_tail` (the
  simultaneous tail over all words), `PA.card_rowAgrees` and `rowLaw_eq_Zrow`
  (the row law identity).
* Part D: independent selection of rows with probability `2 ^ (-r)`:
  `sel_upper_tail` and `sel_lower_tail`.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b B : ℕ}

/-! ## Part C: the load martingale -/

/-- The likelihood ratio `2 ^ b * Pr[X_i = a | transcript]` for a row with at
most `r₀` exposed bits, and zero for the other rows. -/
def Zrow (r₀ : ℕ) (π : PA b B) (i : Fin B) (a : Word b) : ℝ :=
  if π.rowCount i ≤ r₀ ∧ π.RowAgrees i a then 2 ^ π.rowCount i else 0

theorem Zrow_eq_of {r₀ : ℕ} {π : PA b B} {i : Fin B} {a : Word b}
    (h : π.rowCount i ≤ r₀ ∧ π.RowAgrees i a) : Zrow r₀ π i a = 2 ^ π.rowCount i := by
  unfold Zrow
  split_ifs
  rfl

theorem Zrow_eq_zero {r₀ : ℕ} {π : PA b B} {i : Fin B} {a : Word b}
    (h : ¬(π.rowCount i ≤ r₀ ∧ π.RowAgrees i a)) : Zrow r₀ π i a = 0 := by
  unfold Zrow
  split_ifs
  rfl

theorem Zrow_nonneg (r₀ : ℕ) (π : PA b B) (i : Fin B) (a : Word b) : 0 ≤ Zrow r₀ π i a := by
  unfold Zrow; split_ifs <;> positivity

theorem Zrow_le (r₀ : ℕ) (π : PA b B) (i : Fin B) (a : Word b) : Zrow r₀ π i a ≤ 2 ^ r₀ := by
  unfold Zrow
  split_ifs with h
  · exact pow_le_pow_right₀ (by norm_num) h.1
  · positivity

theorem Zrow_empty (r₀ : ℕ) (i : Fin B) (a : Word b) :
    Zrow r₀ (PA.empty : PA b B) i a = 1 := by
  rw [Zrow_eq_of ⟨by rw [PA.rowCount_empty]; exact Nat.zero_le _,
    fun j v hv => by simp [PA.empty] at hv⟩, PA.rowCount_empty, pow_zero]

theorem PA.rowAgrees_set_self {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none)
    (v : Bool) (a : Word b) :
    (π.set i j v).RowAgrees i a ↔ π.RowAgrees i a ∧ a j = v := by
  constructor
  · intro h
    refine ⟨fun j' w hw => h j' w ?_, h j v (PA.set_self π i j v)⟩
    rw [PA.set_apply]
    split_ifs with hc
    · obtain ⟨-, rfl⟩ := hc
      rw [hn] at hw; cases hw
    · exact hw
  · rintro ⟨h1, h2⟩ j' w hw
    rw [PA.set_apply] at hw
    split_ifs at hw with hc
    · obtain ⟨-, rfl⟩ := hc
      cases hw
      exact h2
    · exact h1 j' w hw

theorem Zrow_set_of_ne (r₀ : ℕ) (π : PA b B) {i i' : Fin B} (j : Fin b) (v : Bool) (a : Word b)
    (h : i' ≠ i) : Zrow r₀ (π.set i j v) i' a = Zrow r₀ π i' a := by
  unfold Zrow PA.RowAgrees
  rw [PA.rowCount_set_of_ne π j v h, PA.set_row_of_ne π j v h]

/-- Exposing a fresh bit of row `i` doubles the ratio or kills it. -/
theorem Zrow_set_add {r₀ : ℕ} {π : PA b B} {i : Fin B} {j : Fin b} (hn : π i j = none)
    (a : Word b) :
    Zrow r₀ (π.set i j false) i a + Zrow r₀ (π.set i j true) i a ≤ 2 * Zrow r₀ π i a := by
  have hcond : ∀ v, ((π.set i j v).rowCount i ≤ r₀ ∧ (π.set i j v).RowAgrees i a) ↔
      (π.rowCount i + 1 ≤ r₀ ∧ π.RowAgrees i a) ∧ a j = v := by
    intro v; rw [PA.rowCount_set_self hn, PA.rowAgrees_set_self hn, and_assoc]
  by_cases h : π.rowCount i + 1 ≤ r₀ ∧ π.RowAgrees i a
  · have h0 : Zrow r₀ π i a = 2 ^ π.rowCount i := Zrow_eq_of ⟨by omega, h.2⟩
    have hv : ∀ v, Zrow r₀ (π.set i j v) i a =
        if a j = v then 2 * 2 ^ π.rowCount i else 0 := by
      intro v
      by_cases hv : a j = v
      · rw [Zrow_eq_of ((hcond v).2 ⟨h, hv⟩), PA.rowCount_set_self hn]
        simp [hv, pow_succ, mul_comm]
      · rw [Zrow_eq_zero (fun hc => hv ((hcond v).1 hc).2)]
        simp [hv]
    rw [hv, hv, h0]
    cases a j <;> simp
  · have hz : ∀ v, Zrow r₀ (π.set i j v) i a = 0 := fun v =>
      Zrow_eq_zero fun hc => h ((hcond v).1 hc).1
    rw [hz, hz]
    have := Zrow_nonneg r₀ π i a
    linarith

/-- The product potential of the load martingale. -/
def loadPot (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b) (s : ℝ) (π : PA b B) : ℝ :=
  ∏ i ∈ R₀, (1 + s * Zrow r₀ π i a)

theorem loadPot_nonneg (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b) {s : ℝ} (hs : 0 ≤ s)
    (π : PA b B) : 0 ≤ loadPot r₀ R₀ a s π :=
  Finset.prod_nonneg fun i _ => by
    have := mul_nonneg hs (Zrow_nonneg r₀ π i a)
    linarith

/-- **C1**, the supermartingale step: valid at every fresh bit, for every strategy. -/
theorem loadPot_step (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b) {s : ℝ} (hs : 0 ≤ s)
    (π : PA b B) (i : Fin B) (j : Fin b) (hn : π i j = none) :
    (loadPot r₀ R₀ a s (π.set i j false) + loadPot r₀ R₀ a s (π.set i j true)) / 2 ≤
      loadPot r₀ R₀ a s π := by
  unfold loadPot
  by_cases hi : i ∈ R₀
  · have hrest : ∀ v, ∏ i' ∈ R₀.erase i, (1 + s * Zrow r₀ (π.set i j v) i' a) =
        ∏ i' ∈ R₀.erase i, (1 + s * Zrow r₀ π i' a) := fun v =>
      Finset.prod_congr rfl fun i' hi' => by
        rw [Zrow_set_of_ne r₀ π j v a (Finset.ne_of_mem_erase hi')]
    have hP : 0 ≤ ∏ i' ∈ R₀.erase i, (1 + s * Zrow r₀ π i' a) :=
      Finset.prod_nonneg fun i' _ => by
        have := mul_nonneg hs (Zrow_nonneg r₀ π i' a)
        linarith
    have hsplit : ∀ ρ : PA b B, ∏ i' ∈ R₀, (1 + s * Zrow r₀ ρ i' a) =
        (1 + s * Zrow r₀ ρ i a) * ∏ i' ∈ R₀.erase i, (1 + s * Zrow r₀ ρ i' a) := fun ρ =>
      (Finset.mul_prod_erase R₀ (fun i' => 1 + s * Zrow r₀ ρ i' a) hi).symm
    rw [hsplit π, hsplit (π.set i j false), hsplit (π.set i j true), hrest, hrest]
    have hz := Zrow_set_add (r₀ := r₀) hn a
    nlinarith [mul_nonneg hP hs, mul_nonneg (mul_nonneg hP hs) (sub_nonneg.2 hz)]
  · have hsame : ∀ v, ∏ i' ∈ R₀, (1 + s * Zrow r₀ (π.set i j v) i' a) =
        ∏ i' ∈ R₀, (1 + s * Zrow r₀ π i' a) := fun v =>
      Finset.prod_congr rfl fun i' hi' => by
        rw [Zrow_set_of_ne r₀ π j v a (fun h => hi (by rw [← h]; exact hi'))]
    rw [hsame, hsame]
    linarith

theorem loadPot_empty (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b) (s : ℝ) :
    loadPot r₀ R₀ a s (PA.empty : PA b B) = (1 + s) ^ R₀.card := by
  unfold loadPot
  simp [Zrow_empty]

/-- **C1.** The product of the lightly exposed likelihood ratios is a
supermartingale along any strategy. -/
theorem expect_loadPot_le (S : Strategy b B) (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b)
    {s : ℝ} (hs : 0 ≤ s) :
    𝔼 X, ∏ i ∈ R₀, (1 + s * Zrow r₀ (S.leaf X) i a) ≤ (1 + s) ^ R₀.card := by
  have h := S.expect_leaf_le (loadPot r₀ R₀ a s)
    (fun π i j _ hn => loadPot_step r₀ R₀ a hs π i j hn)
  rw [loadPot_empty] at h
  exact h

theorem exp_le_one_add_half {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (δ / 2 - δ ^ 2 / 8) ≤ 1 + δ / 2 := by
  have hl := Real.le_log_one_add_of_nonneg (x := δ / 2) (by positivity)
  have h1 : δ / 2 - δ ^ 2 / 8 ≤ 2 * (δ / 2) / (δ / 2 + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hδ 3]
  calc Real.exp (δ / 2 - δ ^ 2 / 8) ≤ Real.exp (Real.log (1 + δ / 2)) :=
        Real.exp_le_exp.2 (h1.trans hl)
    _ = 1 + δ / 2 := Real.exp_log (by positivity)

/-- The chord bound for the exponential on `[0, H]`. -/
theorem exp_chord {δ y H z : ℝ} (hy : Real.exp y ≤ 1 + δ / 2) (hH : 0 < H) (hz0 : 0 ≤ z)
    (hzH : z ≤ H) : Real.exp (y * z / H) ≤ 1 + δ / 2 / H * z := by
  have ht0 : 0 ≤ z / H := div_nonneg hz0 hH.le
  have ht1 : z / H ≤ 1 := (div_le_one hH).2 hzH
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y) (sub_nonneg.2 ht1) ht0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have he : y * z / H = z / H * y := by ring
  rw [he]
  have h2 : z / H * Real.exp y ≤ z / H * (1 + δ / 2) := mul_le_mul_of_nonneg_left hy ht0
  have h3 : 1 - z / H + z / H * (1 + δ / 2) = 1 + δ / 2 / H * z := by ring
  linarith

/-- **C2** for one word. -/
theorem load_tail_word (S : Strategy b B) (r₀ : ℕ) (R₀ : Finset (Fin B)) (a : Word b) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((univ.filter fun X : Addr b B =>
        (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ) ≤
      Fintype.card (Addr b B) * Real.exp (-(δ ^ 2 * R₀.card) / (4 * 2 ^ r₀)) := by
  have hZH : ∀ (π : PA b B) (i : Fin B), Zrow r₀ π i a ≤ 2 ^ r₀ := fun π i => Zrow_le r₀ π i a
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 2 ^ r₀ := ⟨_, rfl⟩
  rw [← hH] at hZH ⊢
  have hHpos : 0 < H := by rw [hH]; positivity
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = δ / 2 - δ ^ 2 / 8 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyexp : Real.exp y ≤ 1 + δ / 2 := by rw [hy]; exact exp_le_one_add_half hδ
  have hs : (0 : ℝ) ≤ δ / 2 / H := by positivity
  have hn0 : (0 : ℝ) ≤ R₀.card := Nat.cast_nonneg _
  -- the potential dominates the exponential of the sum
  have hlow : ∀ π : PA b B, Real.exp (y / H * ∑ i ∈ R₀, Zrow r₀ π i a) ≤
      loadPot r₀ R₀ a (δ / 2 / H) π := by
    intro π
    unfold loadPot
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
    have := exp_chord hyexp hHpos (Zrow_nonneg r₀ π i a) (hZH π i)
    have he : y / H * Zrow r₀ π i a = y * Zrow r₀ π i a / H := by ring
    rw [he]
    exact this
  have hmark := card_filter_le_sum
    (fun X : Addr b B => (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a)
    (fun X => Real.exp (-(y / H * ((1 + δ) * R₀.card))) * loadPot r₀ R₀ a (δ / 2 / H) (S.leaf X))
    (fun X => mul_nonneg (Real.exp_pos _).le (loadPot_nonneg r₀ R₀ a hs _))
    (fun X hX => by
      have h1 : Real.exp (y / H * ((1 + δ) * R₀.card)) ≤ loadPot r₀ R₀ a (δ / 2 / H) (S.leaf X) :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hX (div_nonneg hy0 hHpos.le))).trans
          (hlow _)
      calc (1 : ℝ) = Real.exp (-(y / H * ((1 + δ) * R₀.card))) *
            Real.exp (y / H * ((1 + δ) * R₀.card)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
  have hsum := S.sum_run_le (loadPot r₀ R₀ a (δ / 2 / H))
    (fun π i j _ hn => loadPot_step r₀ R₀ a hs π i j hn) (B * b)
  rw [loadPot_empty] at hsum
  have hpow : (1 + δ / 2 / H) ^ R₀.card ≤ Real.exp (R₀.card * (δ / 2 / H)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (δ / 2 / H)]) _
  have hexpo : -(y / H * ((1 + δ) * R₀.card)) + R₀.card * (δ / 2 / H) ≤
      -(δ ^ 2 * R₀.card) / (4 * H) := by
    rw [← sub_nonneg]
    have he : -(δ ^ 2 * R₀.card) / (4 * H) -
        (-(y / H * ((1 + δ) * R₀.card)) + R₀.card * (δ / 2 / H)) =
        R₀.card * δ ^ 2 * (1 - δ) / (8 * H) := by
      rw [hy]; field_simp; ring
    rw [he]
    exact div_nonneg (mul_nonneg (mul_nonneg hn0 (sq_nonneg δ)) (sub_nonneg.2 hδ1))
      (by positivity)
  calc ((univ.filter fun X : Addr b B =>
        (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ)
      ≤ ∑ X, Real.exp (-(y / H * ((1 + δ) * R₀.card))) *
          loadPot r₀ R₀ a (δ / 2 / H) (S.leaf X) := hmark
    _ = Real.exp (-(y / H * ((1 + δ) * R₀.card))) *
          ∑ X, loadPot r₀ R₀ a (δ / 2 / H) (S.run X (B * b)) := by
      rw [Finset.mul_sum]; rfl
    _ ≤ Real.exp (-(y / H * ((1 + δ) * R₀.card))) *
          (Fintype.card (Addr b B) * Real.exp (R₀.card * (δ / 2 / H))) :=
      mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))) (Real.exp_pos _).le
    _ = Fintype.card (Addr b B) *
          Real.exp (-(y / H * ((1 + δ) * R₀.card)) + R₀.card * (δ / 2 / H)) := by
      rw [Real.exp_add]; ring
    _ ≤ Fintype.card (Addr b B) * Real.exp (-(δ ^ 2 * R₀.card) / (4 * H)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexpo) (Nat.cast_nonneg _)

/-- **C2.** Simultaneously for all words, the lightly exposed likelihood
ratios of the rows of `R₀` have sum less than `(1 + δ) |R₀|`, except with
probability `2 ^ b * exp (-δ² |R₀| / (4 * 2 ^ r₀))`. -/
theorem load_tail (S : Strategy b B) (r₀ : ℕ) (R₀ : Finset (Fin B)) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((univ.filter fun X : Addr b B =>
        ∃ a : Word b, (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ) /
        Fintype.card (Addr b B) ≤
      2 ^ b * Real.exp (-(δ ^ 2 * R₀.card) / (4 * 2 ^ r₀)) := by
  rw [div_le_iff₀ card_addr_pos]
  have hsub : (univ.filter fun X : Addr b B =>
        ∃ a : Word b, (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a) ⊆
      univ.biUnion fun a : Word b => univ.filter fun X : Addr b B =>
        (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a := by
    intro X hX
    obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hX).2
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  have hW : (Fintype.card (Word b) : ℝ) = 2 ^ b := by simp
  calc ((univ.filter fun X : Addr b B =>
        ∃ a : Word b, (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ)
      ≤ ((univ.biUnion fun a : Word b => univ.filter fun X : Addr b B =>
          (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ a : Word b, ((univ.filter fun X : Addr b B =>
          (1 + δ) * R₀.card ≤ ∑ i ∈ R₀, Zrow r₀ (S.leaf X) i a).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _a : Word b,
          (Fintype.card (Addr b B) * Real.exp (-(δ ^ 2 * R₀.card) / (4 * 2 ^ r₀)) : ℝ) :=
        Finset.sum_le_sum fun a _ => load_tail_word S r₀ R₀ a hδ hδ1
    _ = 2 ^ b * Real.exp (-(δ ^ 2 * R₀.card) / (4 * 2 ^ r₀)) * Fintype.card (Addr b B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hW]; ring

/-- **C3.** The number of words agreeing with a row of a partial assignment. -/
theorem PA.card_rowAgrees (π : PA b B) (i : Fin B) :
    (univ.filter fun a : Word b => π.RowAgrees i a).card = 2 ^ (b - π.rowCount i) := by
  have hind : ∀ a : Word b, (if π.RowAgrees i a then 1 else 0 : ℕ) =
      ∏ j, (if π i j = some (!a j) then 0 else 1) := by
    intro a
    by_cases h : π.RowAgrees i a
    · have h1 : ∀ j ∈ (univ : Finset (Fin b)),
          (if π i j = some (!a j) then 0 else 1 : ℕ) = 1 := by
        intro j _
        split_ifs with hj
        · exact absurd (h j _ hj) (by cases a j <;> simp)
        · rfl
      rw [Finset.prod_eq_one h1]; simp [h]
    · have hex : ∃ j v, π i j = some v ∧ a j ≠ v := by
        by_contra hc
        exact h fun j v hv => by_contra fun hne => hc ⟨j, v, hv, hne⟩
      obtain ⟨j, v, hv, hne⟩ := hex
      have hv' : π i j = some (!a j) := by
        rw [hv]; congr 1; revert hne; cases a j <;> cases v <;> simp
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hv'])]; simp [h]
  have hps := Fintype.prod_sum
    (fun (j : Fin b) (x : Bool) => (if π i j = some (!x) then 0 else 1 : ℕ))
  have hfac : ∀ j : Fin b, ∑ x : Bool, (if π i j = some (!x) then 0 else 1 : ℕ) =
      if (π i j).isSome then 1 else 2 := by
    intro j
    rw [Fintype.sum_bool]
    rcases π i j with _ | (_ | _) <;> simp
  rw [Finset.card_filter, Finset.sum_congr rfl fun a _ => hind a]
  refine hps.symm.trans ?_
  simp only [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
    (fun j => (π i j).isSome = true)
  have hb : (univ : Finset (Fin b)).card = b := by simp
  unfold PA.rowCount
  omega

/-- **C3.** For a lightly exposed row, the uniform law on the words agreeing
with the row is `Zrow / 2 ^ b`. -/
theorem rowLaw_eq_Zrow (r₀ : ℕ) (π : PA b B) (i : Fin B) (a : Word b)
    (h : π.rowCount i ≤ r₀) :
    (if π.RowAgrees i a then
        (((univ.filter fun a' : Word b => π.RowAgrees i a').card : ℝ))⁻¹ else 0) =
      Zrow r₀ π i a / 2 ^ b := by
  rw [PA.card_rowAgrees]
  have hle := π.rowCount_le i
  by_cases hr : π.RowAgrees i a
  · rw [Zrow_eq_of ⟨h, hr⟩]
    have hpow : (2 : ℝ) ^ b = 2 ^ (b - π.rowCount i) * 2 ^ π.rowCount i := by
      rw [← pow_add]; congr 1; omega
    simp only [hr, ↓reduceIte]
    push_cast
    rw [hpow, eq_div_iff (by positivity)]
    field_simp
  · rw [Zrow_eq_zero (fun hc => hr hc.2)]
    simp [hr]

/-! ## Part D: independent row selection -/

/-- The auxiliary space of the row selection: `r` fair bits for each row. -/
abbrev Sel (r B : ℕ) := Fin B → (Fin r → Bool)

/-- Row `i` is selected iff its string is all false; this has probability
`2 ^ (-r)`, independently over the rows. -/
def selRows {r B : ℕ} (ω : Sel r B) : Finset (Fin B) := univ.filter fun i => ∀ t, ω i t = false

/-- The exponential moments of the number of selected rows in `T`. -/
theorem sum_exp_sel (r : ℕ) (T : Finset (Fin B)) (θ : ℝ) :
    ∑ ω : Sel r B, Real.exp (θ * ((selRows ω ∩ T).card : ℝ)) =
      Fintype.card (Sel r B) * (1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) ^ T.card := by
  have hpt : ∀ ω : Sel r B, Real.exp (θ * ((selRows ω ∩ T).card : ℝ)) =
      ∏ i, (if i ∈ T ∧ ω i = (fun _ => false) then Real.exp θ else 1) := by
    intro ω
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, mul_comm,
      Real.exp_nat_mul]
    congr 2
    ext i
    simp only [selRows, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      funext_iff]
    exact and_comm
  have hfac := Fintype.prod_sum (fun (i : Fin B) (w : Fin r → Bool) =>
    (if i ∈ T ∧ w = (fun _ => false) then Real.exp θ else (1 : ℝ)))
  have hcard : (Fintype.card (Fin r → Bool) : ℝ) = 2 ^ r := by simp
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  have hrow : ∀ i : Fin B,
      ∑ w : Fin r → Bool, (if i ∈ T ∧ w = (fun _ => false) then Real.exp θ else (1 : ℝ)) =
        2 ^ r * (if i ∈ T then 1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1) else 1) := by
    intro i
    by_cases hi : i ∈ T
    · have hw : ∀ w : Fin r → Bool,
          (if i ∈ T ∧ w = (fun _ => false) then Real.exp θ else (1 : ℝ)) =
            1 + if w = (fun _ => false) then Real.exp θ - 1 else 0 := by
        intro w
        by_cases hw : w = fun _ => false <;> simp [hi, hw]
      rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_add_distrib,
        Finset.sum_ite_eq' univ (fun _ => false) (fun _ => Real.exp θ - 1)]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, hi,
        nsmul_eq_mul, mul_one]
      rw [hcard]
      field_simp
    · simp [hi]
  have hSel : (Fintype.card (Sel r B) : ℝ) = ((2 : ℝ) ^ r) ^ B := by simp
  calc ∑ ω : Sel r B, Real.exp (θ * ((selRows ω ∩ T).card : ℝ))
      = ∑ ω : Sel r B, ∏ i, (if i ∈ T ∧ ω i = (fun _ => false) then Real.exp θ else 1) :=
        Finset.sum_congr rfl fun ω _ => hpt ω
    _ = ∏ i : Fin B, ∑ w : Fin r → Bool,
          (if i ∈ T ∧ w = (fun _ => false) then Real.exp θ else (1 : ℝ)) := hfac.symm
    _ = ∏ i : Fin B, (2 ^ r * (if i ∈ T then 1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1) else 1)) :=
        Finset.prod_congr rfl fun i _ => hrow i
    _ = Fintype.card (Sel r B) * (1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) ^ T.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, hSel]

theorem sel_mgf_le (r : ℕ) (T : Finset (Fin B)) (θ : ℝ) :
    ∑ ω : Sel r B, Real.exp (θ * ((selRows ω ∩ T).card : ℝ)) ≤
      Fintype.card (Sel r B) * Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) := by
  rw [sum_exp_sel]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := by positivity
  have hp1 : ((2 : ℝ) ^ r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hbase : 0 ≤ 1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1) := by
    nlinarith [Real.exp_pos θ, mul_nonneg hp0 (Real.exp_pos θ).le]
  calc (1 + ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) ^ T.card
      ≤ Real.exp (((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) ^ T.card :=
        pow_le_pow_left₀ hbase
          (by linarith [Real.add_one_le_exp (((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1))]) _
    _ = Real.exp (T.card * (((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp θ - 1)) := by rw [mul_assoc]

theorem card_sel_pos (r B : ℕ) : (0 : ℝ) < Fintype.card (Sel r B) :=
  Nat.cast_pos.2 Fintype.card_pos

/-- **D1.** Upper tail of the number of selected rows in `T`. -/
theorem sel_upper_tail (r : ℕ) (T : Finset (Fin B)) (a : ℝ) :
    ((univ.filter fun ω : Sel r B => a ≤ ((selRows ω ∩ T).card : ℝ)).card : ℝ) /
        Fintype.card (Sel r B) ≤
      Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp 1 - 1) - a) := by
  rw [div_le_iff₀ (card_sel_pos r B)]
  have hm := card_filter_le_sum (fun ω : Sel r B => a ≤ ((selRows ω ∩ T).card : ℝ))
    (fun ω => Real.exp (-a) * Real.exp (1 * ((selRows ω ∩ T).card : ℝ)))
    (fun ω => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun ω h => by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith))
  have hmgf := sel_mgf_le r T 1
  calc ((univ.filter fun ω : Sel r B => a ≤ ((selRows ω ∩ T).card : ℝ)).card : ℝ)
      ≤ ∑ ω : Sel r B, Real.exp (-a) * Real.exp (1 * ((selRows ω ∩ T).card : ℝ)) := hm
    _ = Real.exp (-a) * ∑ ω : Sel r B, Real.exp (1 * ((selRows ω ∩ T).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-a) * (Fintype.card (Sel r B) *
          Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp 1 - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp 1 - 1) - a) * Fintype.card (Sel r B) := by
        have he : T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp 1 - 1) - a =
            -a + T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp 1 - 1) := by ring
        rw [he, Real.exp_add]; ring

/-- **D2.** Lower tail of the number of selected rows in `T`. -/
theorem sel_lower_tail (r : ℕ) (T : Finset (Fin B)) (a : ℝ) :
    ((univ.filter fun ω : Sel r B => ((selRows ω ∩ T).card : ℝ) ≤ a).card : ℝ) /
        Fintype.card (Sel r B) ≤
      Real.exp (a - T.card * ((2 : ℝ) ^ r)⁻¹ * (1 - Real.exp (-1))) := by
  rw [div_le_iff₀ (card_sel_pos r B)]
  have hm := card_filter_le_sum (fun ω : Sel r B => ((selRows ω ∩ T).card : ℝ) ≤ a)
    (fun ω => Real.exp a * Real.exp (-1 * ((selRows ω ∩ T).card : ℝ)))
    (fun ω => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fun ω h => by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith))
  have hmgf := sel_mgf_le r T (-1)
  have he : a - T.card * ((2 : ℝ) ^ r)⁻¹ * (1 - Real.exp (-1)) =
      a + T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp (-1) - 1) := by ring
  calc ((univ.filter fun ω : Sel r B => ((selRows ω ∩ T).card : ℝ) ≤ a).card : ℝ)
      ≤ ∑ ω : Sel r B, Real.exp a * Real.exp (-1 * ((selRows ω ∩ T).card : ℝ)) := hm
    _ = Real.exp a * ∑ ω : Sel r B, Real.exp (-1 * ((selRows ω ∩ T).card : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp a * (Fintype.card (Sel r B) *
          Real.exp (T.card * ((2 : ℝ) ^ r)⁻¹ * (Real.exp (-1) - 1))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (a - T.card * ((2 : ℝ) ^ r)⁻¹ * (1 - Real.exp (-1))) *
          Fintype.card (Sel r B) := by
        rw [he, Real.exp_add]; ring

end

end SelectiveLookup

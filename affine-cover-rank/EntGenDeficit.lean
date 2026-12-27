import EntGenFiber

/-!
# The entropy deficit and the divergence identity (Section 7.1; proof of Theorem 8, Step 1)

The entropy deficit of `W` is `Δ(W) = dim W - H(y_W)` for `y` uniform in `Y`; in Lean we use the
existing `potential Y W = bits Y (perp W) - |Y| dim (perp W)`, which equals `|Y| (Δ(W) - A)`,
`A = log₂(2^n/|Y|)`.

For a column `y`, a slice direction `U` (`= perp W`) and a piece direction `Di` (`= H_i`), the
column fiber of `y` is `Y^v = cell Y U y`; in the intrinsic coordinates of the slice it is
`colset Y U y = {t : inc U t + y ∈ Y}`. The answers on `K_i + W` extending `v` are the fibers of
`H'' = comap (inc U) Di` (`= H_i ∩ W^⊥` in intrinsic coordinates), indexed by
`b : Cube (dim (perp H''))`, `Q_i = 2^{u_i}` of them.

* `fiberLaw`, `diverge`: the distribution `P_{i,v}` and its divergence `D_{i,v}` from uniform.
* `diverge_sum` (**divergence identity**): `∑_{y ∈ Y} D(y) = |Y| u + bits Y (U ⊓ Di) - bits Y U`,
  i.e. `Δ(W + K_i) - Δ(W) = ∑_v (|Y^v|/|Y|) D_{i,v}`.
* `diverge_nonneg`, `light_fibers` (Lemma 13 applied to `P_{i,v}`), `bad_columns` (Markov).
* `dim_pre`, `width_le`: `u_i = dim U - dim (U ⊓ Di) ≤ codim Di`.
-/

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section

variable {n : ℕ}

/-- `H_i ∩ W^⊥` in the intrinsic coordinates of `U = W^⊥`. -/
def hpre (U Di : Space n) : Space (dim U) := Submodule.comap (inc U) Di

/-- The column fiber of `y`, in intrinsic coordinates. -/
def colset (Y : Finset (Cube n)) (U : Space n) (y : Cube n) : Finset (Cube (dim U)) :=
  univ.filter fun t => inc U t + y ∈ Y

/-- The number of columns of the fiber of `y` with answer `b` on `K_i + W`. -/
def fcount (Y : Finset (Cube n)) (U Di : Space n) (y : Cube n)
    (b : Cube (dim (perp (hpre U Di)))) : ℝ :=
  ((colset Y U y).filter fun t => fb (hpre U Di) t = b).card

/-- The distribution `P_{i,v}` of the answer on `K_i + W`. -/
def fiberLaw (Y : Finset (Cube n)) (U Di : Space n) (y : Cube n)
    (b : Cube (dim (perp (hpre U Di)))) : ℝ :=
  fcount Y U Di y b / (colset Y U y).card

/-- The divergence `D_{i,v}` of `P_{i,v}` from uniform, in bits. -/
def diverge (Y : Finset (Cube n)) (U Di : Space n) (y : Cube n) : ℝ :=
  ∑ b, fiberLaw Y U Di y b * logb 2 ((Fintype.card (Cube (dim (perp (hpre U Di)))) : ℝ) *
    fiberLaw Y U Di y b)

lemma sum_inc_preimage (U : Space n) (y : Cube n) (S : Finset (Cube n))
    (hS : ∀ y' ∈ S, y' + y ∈ U) (G : Cube n → ℝ) :
    ∑ t ∈ univ.filter (fun t => inc U t + y ∈ S), G (inc U t + y) = ∑ y' ∈ S, G y' := by
  refine sum_bij (fun t _ => inc U t + y) (fun t ht => (mem_filter.mp ht).2)
    (fun a _ b _ h => inc_inj U (add_right_cancel h)) ?_ (fun _ _ => rfl)
  intro y' hy'
  have h := hS y' hy'
  rw [← inc_range U] at h
  obtain ⟨t, ht⟩ := LinearMap.mem_range.mp h
  refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [ht, add_assoc, add_self_cube, add_zero]; exact hy'
  · rw [ht, add_assoc, add_self_cube, add_zero]

lemma card_inc_preimage (U : Space n) (y : Cube n) (S : Finset (Cube n))
    (hS : ∀ y' ∈ S, y' + y ∈ U) :
    ((univ.filter (fun t : Cube (dim U) => inc U t + y ∈ S)).card : ℝ) = S.card := by
  have := sum_inc_preimage U y S hS (fun _ => 1)
  simpa using this

lemma colset_eq (Y : Finset (Cube n)) (U : Space n) (y : Cube n) :
    colset Y U y = univ.filter fun t => inc U t + y ∈ cell Y U y := by
  ext t
  simp only [colset, mem_filter, mem_univ, true_and, mem_cell]
  rw [add_assoc, add_self_cube, add_zero]
  exact (and_iff_left (inc_mem U t)).symm

lemma colset_card (Y : Finset (Cube n)) (U : Space n) (y : Cube n) :
    ((colset Y U y).card : ℝ) = (cell Y U y).card := by
  rw [colset_eq]
  exact card_inc_preimage U y _ (fun y' hy' => (mem_cell.mp hy').2)

lemma colset_zero {Y : Finset (Cube n)} (U : Space n) {y : Cube n} (hy : y ∈ Y) :
    (0 : Cube (dim U)) ∈ colset Y U y := by
  simp [colset, hy]

lemma dim_pre (U Di : Space n) : dim (hpre U Di) = dim (U ⊓ Di) := by
  have e : (hpre U Di).map (inc U) = U ⊓ Di := by
    rw [hpre, Submodule.map_comap_eq, inc_range]
  rw [← e]
  exact (Submodule.equivMapOfInjective _ (inc_inj U) _).finrank_eq

lemma width_eq (U Di : Space n) : dim (perp (hpre U Di)) + dim (U ⊓ Di) = dim U := by
  have := dim_perp (hpre U Di)
  rw [dim_pre] at this
  omega

lemma width_le (U Di : Space n) : dim (perp (hpre U Di)) + dim Di ≤ n := by
  have h1 := width_eq U Di
  have h2 := dim_mod U Di
  have h3 := dim_le (U ⊔ Di)
  omega

/-- The answer classes of the fiber: the columns with the answer of `t` form the cell of
`inc U t + y` modulo `U ⊓ Di`. -/
lemma fcount_eq (Y : Finset (Cube n)) (U Di : Space n) (y : Cube n) (t : Cube (dim U)) :
    fcount Y U Di y (fb (hpre U Di) t) = (cell Y (U ⊓ Di) (inc U t + y)).card := by
  have e : (colset Y U y).filter (fun t' => fb (hpre U Di) t' = fb (hpre U Di) t) =
      univ.filter fun t' => inc U t' + y ∈ cell Y (U ⊓ Di) (inc U t + y) := by
    ext t'
    simp only [colset, mem_filter, mem_univ, true_and, mem_cell, fb_eq_iff]
    have e1 : inc U t' + y + (inc U t + y) = inc U (t' + t) := by
      rw [map_add, add_add_add_comm, add_self_cube, add_zero]
    rw [e1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, inc_mem U _, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  unfold fcount
  rw [e]
  refine card_inc_preimage U y _ (fun y' hy' => ?_)
  have h := (mem_cell.mp hy').2.1
  have e2 : y' + y = y' + (inc U t + y) + inc U t := by
    have : y' + (inc U t + y) + inc U t = y' + y + (inc U t + inc U t) := by abel
    rw [this, add_self_cube, add_zero]
  rw [e2]
  exact U.add_mem h (inc_mem U t)

lemma fiberLaw_nonneg (Y : Finset (Cube n)) (U Di : Space n) (y : Cube n) (b) :
    0 ≤ fiberLaw Y U Di y b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma fiberLaw_sum {Y : Finset (Cube n)} (U Di : Space n) {y : Cube n} (hy : y ∈ Y) :
    ∑ b, fiberLaw Y U Di y b = 1 := by
  unfold fiberLaw fcount
  rw [← sum_div]
  have h : ∑ b, (((colset Y U y).filter fun t => fb (hpre U Di) t = b).card : ℝ) =
      (colset Y U y).card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (fun t _ => mem_univ (fb (hpre U Di) t))).symm
  rw [h, div_self]
  exact Nat.cast_ne_zero.mpr (card_ne_zero_of_mem (colset_zero U hy))

/-- The divergence in terms of cells. -/
lemma diverge_eq {Y : Finset (Cube n)} (U Di : Space n) {y : Cube n} (hy : y ∈ Y) :
    diverge Y U Di y = dim (perp (hpre U Di)) +
      (∑ y' ∈ cell Y U y, logb 2 (cell Y (U ⊓ Di) y').card) / (cell Y U y).card -
        logb 2 (cell Y U y).card := by
  set u := dim (perp (hpre U Di))
  set C := colset Y U y
  have hC : (0 : ℝ) < C.card := Nat.cast_pos.mpr (card_pos.mpr ⟨0, colset_zero U hy⟩)
  have hCc : (C.card : ℝ) = (cell Y U y).card := colset_card Y U y
  -- pointwise: `P log(2^u P) = P u + P log P`
  have pt : ∀ b, fiberLaw Y U Di y b *
      logb 2 ((Fintype.card (Cube u) : ℝ) * fiberLaw Y U Di y b) =
      fiberLaw Y U Di y b * u + fcount Y U Di y b *
        (logb 2 (fcount Y U Di y b) - logb 2 C.card) / C.card := by
    intro b
    rw [card_cube]
    rcases (fiberLaw_nonneg Y U Di y b).eq_or_lt with h0 | hpos
    · have hc : fcount Y U Di y b = 0 := by
        have := h0.symm
        unfold fiberLaw at this
        rcases div_eq_zero_iff.mp this with h | h
        · exact h
        · exact absurd h hC.ne'
      rw [← h0, hc]; simp
    · have hc : 0 < fcount Y U Di y b := by
        unfold fiberLaw at hpos
        exact (div_pos_iff_of_pos_right hC).mp hpos
      rw [logb_mul (by positivity) hpos.ne', logb_pow, logb_self_eq_one (by norm_num),
        mul_one]
      unfold fiberLaw
      rw [logb_div hc.ne' hC.ne']
      ring
  unfold diverge
  rw [sum_congr rfl fun b _ => pt b, sum_add_distrib, ← sum_mul, fiberLaw_sum U Di hy, one_mul]
  -- group the second sum by columns
  have e2 : ∑ b, fcount Y U Di y b * (logb 2 (fcount Y U Di y b) - logb 2 C.card) / C.card =
      (∑ t ∈ C, (logb 2 (fcount Y U Di y (fb (hpre U Di) t)) - logb 2 C.card)) / C.card := by
    rw [← sum_div]
    congr 1
    rw [← sum_fiberwise' C (fb (hpre U Di))
      (fun b => logb 2 (fcount Y U Di y b) - logb 2 C.card)]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [e2]
  simp_rw [fcount_eq]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div]
  have e3 : ∑ t ∈ C, logb 2 ((cell Y (U ⊓ Di) (inc U t + y)).card : ℝ) =
      ∑ y' ∈ cell Y U y, logb 2 ((cell Y (U ⊓ Di) y').card : ℝ) := by
    rw [show C = colset Y U y from rfl, colset_eq]
    exact sum_inc_preimage U y (cell Y U y) (fun y' hy' => (mem_cell.mp hy').2)
      (fun y' => logb 2 ((cell Y (U ⊓ Di) y').card : ℝ))
  rw [e3, hCc]
  have hc2 : (0 : ℝ) < (cell Y U y).card := hCc ▸ hC
  field_simp
  ring

/-- Double counting over the cells: `∑_{y ∈ Y} (∑_{y' ∈ cell y} G y') / |cell y| = ∑_{y ∈ Y} G y`. -/
lemma sum_cells (Y : Finset (Cube n)) (U : Space n) (G : Cube n → ℝ) :
    ∑ y ∈ Y, (∑ y' ∈ cell Y U y, G y') / (cell Y U y).card = ∑ y ∈ Y, G y := by
  have e1 : ∀ y ∈ Y, (∑ y' ∈ cell Y U y, G y') / (cell Y U y).card =
      ∑ y' ∈ cell Y U y, G y' / (cell Y U y').card := by
    intro y _
    rw [sum_div]
    refine sum_congr rfl fun y' hy' => ?_
    rw [cell_eq Y (show y' + y ∈ U from (mem_cell.mp hy').2)]
  rw [sum_congr rfl e1]
  rw [sum_comm' (t' := Y) (s' := fun y' => cell Y U y')]
  · refine sum_congr rfl fun y' hy' => ?_
    rw [sum_const, nsmul_eq_mul, mul_div_assoc', mul_div_cancel_left₀]
    exact (cell_pos U hy').ne'
  · intro y y'
    simp only [mem_cell]
    constructor
    · rintro ⟨hy, hy', h⟩; exact ⟨⟨hy, by rwa [add_comm]⟩, hy'⟩
    · rintro ⟨⟨hy, h⟩, hy'⟩; exact ⟨hy, hy', by rwa [add_comm]⟩

/-- **Divergence identity** (Section 7.1): `∑_{y ∈ Y} D(y) = |Y| u + bits Y (U ⊓ Di) - bits Y U`,
i.e. `|Y| (Δ(W + K_i) - Δ(W)) = ∑_v |Y^v| D_{i,v}`. -/
theorem diverge_sum (Y : Finset (Cube n)) (U Di : Space n) :
    ∑ y ∈ Y, diverge Y U Di y =
      Y.card * (dim (perp (hpre U Di)) : ℝ) + bits Y (U ⊓ Di) - bits Y U := by
  rw [sum_congr rfl fun y hy => diverge_eq U Di hy, sum_sub_distrib, sum_add_distrib,
    sum_cells Y U (fun y' => logb 2 ((cell Y (U ⊓ Di) y').card : ℝ)), sum_const, nsmul_eq_mul]
  rfl

lemma diverge_nonneg {Y : Finset (Cube n)} (U Di : Space n) {y : Cube n} (hy : y ∈ Y) :
    0 ≤ diverge Y U Di y := by
  have h := light_le_five_kl (fiberLaw Y U Di y) (fiberLaw_nonneg Y U Di y)
    (fiberLaw_sum U Di hy) ∅ (by simp)
  simp only [card_empty, Nat.cast_zero, zero_div] at h
  unfold diverge
  linarith

/-- **Lemma 13 applied to `P_{i,v}`.** The answers that are not heavy number at most
`5 D 2^u`. -/
lemma light_fibers {Y : Finset (Cube n)} (U Di : Space n) {y : Cube n} (hy : y ∈ Y) :
    ((univ.filter fun b : Cube (dim (perp (hpre U Di))) =>
        (((colset Y U y).filter fun t => fb (hpre U Di) t = b).card : ℝ) <
          (colset Y U y).card / (2 * 2 ^ dim (perp (hpre U Di)))).card : ℝ) ≤
      5 * diverge Y U Di y * 2 ^ dim (perp (hpre U Di)) := by
  set u := dim (perp (hpre U Di))
  have hC : (0 : ℝ) < (colset Y U y).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0, colset_zero U hy⟩)
  have h := light_le_five_kl (fiberLaw Y U Di y) (fiberLaw_nonneg Y U Di y)
    (fiberLaw_sum U Di hy) (univ.filter fun b : Cube u =>
        (((colset Y U y).filter fun t => fb (hpre U Di) t = b).card : ℝ) <
          (colset Y U y).card / (2 * 2 ^ u)) (by
      intro b hb
      have hb' := (mem_filter.mp hb).2
      rw [card_cube]
      unfold fiberLaw fcount
      rw [mul_div_assoc', div_le_iff₀ hC]
      rw [lt_div_iff₀ (by positivity)] at hb'
      linarith)
  rw [card_cube] at h
  unfold diverge
  rw [card_cube]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- **Markov's inequality for the bad columns.** -/
lemma bad_columns (Y : Finset (Cube n)) (D : Cube n → ℝ) (hD : ∀ y ∈ Y, 0 ≤ D y) {c T : ℝ}
    (hc : 0 ≤ c) (hT : 0 < T) (hsum : ∑ y ∈ Y, D y ≤ c * Y.card) :
    ((Y.filter fun y => T * c < D y).card : ℝ) ≤ Y.card / T := by
  rw [le_div_iff₀ hT]
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    have : Y.filter (fun y => T * 0 < D y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy hlt
      have hall : ∀ y ∈ Y, D y = 0 := by
        have h0' : ∑ y ∈ Y, D y = 0 := le_antisymm (by simpa using hsum) (sum_nonneg hD)
        exact (sum_eq_zero_iff_of_nonneg hD).mp h0'
      rw [hall y hy] at hlt
      simp at hlt
    rw [this]; simp
  · have h1 : ((Y.filter fun y => T * c < D y).card : ℝ) * (T * c) ≤ c * Y.card := by
      calc ((Y.filter fun y => T * c < D y).card : ℝ) * (T * c)
          = ∑ y ∈ Y.filter (fun y => T * c < D y), T * c := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Y.filter (fun y => T * c < D y), D y :=
            sum_le_sum fun y hy => (mem_filter.mp hy).2.le
        _ ≤ ∑ y ∈ Y, D y :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y hy _ => hD y hy)
        _ ≤ c * Y.card := hsum
    nlinarith

end
end AffineCoverRank.Flats

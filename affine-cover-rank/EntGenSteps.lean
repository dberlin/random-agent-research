import EntGenSlice
import EntGenCount

/-!
# Steps 1–3 of the proof of Proposition 1 (general form of the spectral entropy bound)

* `choose_slice` (**Step 1**): a space `W` of linear forms maximizing `Δ(W) - λ dim W` has
  `λ dim W ≤ A` and, for every piece direction `H_i`, `∑_v (|Y^v|/|Y|) D_{i,v} ≤ λ u_i`.
* `bad_fraction` (**Step 2**): if every representation of a bad sum has a row with a discarded
  owner, a column in a sparse fiber, or is a bad pair, then the bad sums form a fraction at most
  `4β/(3Tδ)` of the cube.
* `good_slice` (**Step 3**): a slice through a good point has
  `H(p_e) ≤ w₀ + log₂(16 r L/δ) + 2 + 5 T λ w₀ L` (Lemma 23 on the slice table).
-/

namespace AffineCoverRank.Flats
open Finset Real Matrix
noncomputable section

variable {n s : ℕ}

/-- **Step 1: the slice space.** -/
theorem choose_slice (Y : Finset (Cube n)) (hY : 0 < (Y.card : ℝ)) (lam : ℝ) :
    ∃ W : Space n, lam * dim W ≤ logb 2 (2 ^ n / Y.card) ∧
      ∀ Di : Space n, ∑ y ∈ Y, diverge Y (perp W) Di y ≤
        lam * (dim (perp (hpre (perp W) Di)) : ℝ) * Y.card := by
  classical
  obtain ⟨W, -, hmax⟩ := exists_max_image (univ : Finset (Space n))
    (fun V => potential Y V - lam * Y.card * dim V) ⟨⊥, mem_univ _⟩
  refine ⟨W, ?_, fun Di => ?_⟩
  · have h := hmax ⊥ (mem_univ _)
    rw [potential_start Y hY] at h
    simp only [finrank_bot, Nat.cast_zero, mul_zero, sub_zero] at h
    have hp := potential_nonpos Y W
    have : lam * dim W * Y.card ≤ logb 2 (2 ^ n / Y.card) * Y.card := by nlinarith
    exact le_of_mul_le_mul_right this hY
  · have h := hmax (W ⊔ perp Di) (mem_univ _)
    have hpW' : perp (W ⊔ perp Di) = perp W ⊓ Di := by rw [perp_sup, perp_perp]
    have d1 : dim (W ⊔ perp Di) + dim (perp (W ⊔ perp Di)) = n := dim_perp _
    have d2 : dim W + dim (perp W) = n := dim_perp W
    have d3 := width_eq (perp W) Di
    rw [hpW'] at d1
    have e := diverge_sum Y (perp W) Di
    unfold potential at h
    rw [hpW'] at h
    have c1 : (dim (W ⊔ perp Di) : ℝ) + dim (perp W ⊓ Di) = n := by exact_mod_cast d1
    have c2 : (dim W : ℝ) + dim (perp W) = n := by exact_mod_cast d2
    have c3 : (dim (perp (hpre (perp W) Di)) : ℝ) + dim (perp W ⊓ Di) = dim (perp W) := by
      exact_mod_cast d3
    have hdiff : (dim (W ⊔ perp Di) : ℝ) = dim W + dim (perp (hpre (perp W) Di)) := by linarith
    rw [hdiff, mul_add] at h
    have hY3 : (Y.card : ℝ) * dim (perp (hpre (perp W) Di)) + Y.card * dim (perp W ⊓ Di) =
        Y.card * dim (perp W) := by rw [← c3]; ring
    rw [e, show lam * (dim (perp (hpre (perp W) Di)) : ℝ) * Y.card =
      lam * Y.card * dim (perp (hpre (perp W) Di)) by ring]
    linarith

/-- **Step 2: bad sums.** -/
theorem bad_fraction (X Y : Finset (Cube n)) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (Good : Cube n → Prop) [DecidablePred Good] (Rd Lo : Finset (Cube n))
    (bp : Cube n → Cube n → Prop) [∀ x y, Decidable (bp x y)]
    (htri : ∀ z, ¬ Good z → ∀ x ∈ X, x + z ∈ Y → x ∈ Rd ∨ x + z ∈ Lo ∨ bp x (x + z))
    (h1 : (Rd.card : ℝ) < δ * 2 ^ n / 8) (h2 : (Lo.card : ℝ) < δ * 2 ^ n / 8)
    (h3 : ∀ x ∈ X, ((Y.filter fun y => bp x y).card : ℝ) ≤ Y.card / T) :
    ((univ.filter fun z => ¬ Good z).card : ℝ) / 2 ^ n ≤
      4 * ((Y.card : ℝ) / 2 ^ n) / (3 * T * δ) := by
  classical
  set reps : Cube n → Finset (Cube n) := fun z => X.filter fun x => x + z ∈ Y
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hX : (X.card : ℝ) ≤ 2 ^ n := by
    rw [← card_cube]; exact_mod_cast card_le_univ X
  refine bad_sums (univ.filter fun z => ¬ Good z) (fun z => ((reps z).card : ℝ))
    (fun z => (((reps z).filter fun x => x ∈ Rd).card : ℝ))
    (fun z => (((reps z).filter fun x => x + z ∈ Lo).card : ℝ))
    (fun z => (((reps z).filter fun x => bp x (x + z)).card : ℝ))
    hN hδ hT hX (by positivity) (fun z _ => floor z) ?_ ?_ ?_ ?_
  · intro z _
    refine lt_of_le_of_lt ?_ h1
    exact_mod_cast card_le_card (fun x hx => (mem_filter.mp hx).2)
  · intro z _
    refine lt_of_le_of_lt ?_ h2
    have : ((reps z).filter fun x => x + z ∈ Lo).card ≤ Lo.card :=
      card_le_card_of_injOn (fun x => x + z) (fun x hx => (mem_filter.mp hx).2)
        (fun a _ b _ h => add_right_cancel h)
    exact_mod_cast this
  · intro z hz
    have hz' := (mem_filter.mp hz).2
    have hsub : reps z ⊆ ((reps z).filter fun x => x ∈ Rd) ∪
        ((reps z).filter fun x => x + z ∈ Lo) ∪ ((reps z).filter fun x => bp x (x + z)) := by
      intro x hx
      obtain ⟨hxX, hxY⟩ := mem_filter.mp hx
      rcases htri z hz' x hxX hxY with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  · calc ∑ z ∈ univ.filter (fun z => ¬ Good z), (((reps z).filter fun x => bp x (x + z)).card : ℝ)
        ≤ ∑ z, (((reps z).filter fun x => bp x (x + z)).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ z, ((X.filter fun x => x + z ∈ Y ∧ bp x (x + z)).card : ℝ) := by
          refine sum_congr rfl fun z _ => ?_
          simp only [reps, filter_filter]
      _ = ∑ x ∈ X, ((Y.filter fun y => bp x y).card : ℝ) := pair_count X Y bp
      _ ≤ ∑ _x ∈ X, (Y.card : ℝ) / T := sum_le_sum h3
      _ = X.card * ((Y.card : ℝ) / 2 ^ n * 2 ^ n) / T := by
          rw [sum_const, nsmul_eq_mul, div_mul_cancel₀ _ hN.ne', mul_div_assoc]

/-- **Step 3: good slices.** -/
theorem good_slice (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (pieces : ∀ x, x ∈ X ↔ ∃ i, x + a i ∈ D i)
    (U : Space n) {z x : Cube n} {i : Fin s} (hi : x + a i ∈ D i)
    (hy : x + z ∈ Y) {δ lam T w r L : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hT : 0 < T)
    (hu : (dim (perp (hpre U (D i))) : ℝ) ≤ w)
    (hcell : δ / 8 * 2 ^ dim U ≤ ((cell Y U (x + z)).card : ℝ))
    (hdiv : diverge Y U (D i) (x + z) ≤ T * (lam * dim (perp (hpre U (D i)))))
    (hr : ((tbl f X Y).rank : ℝ) ≤ r) (hr1 : 1 ≤ r) (hL : L = logb 2 (2 * (sp f : ℝ)))
    (hL1 : 1 ≤ L) :
    spectralEntropy (slice f U z) ≤ w + logb 2 (16 * r * L / δ) + 2 + 5 * T * lam * w * L := by
  classical
  set Hh := hpre U (D i)
  set u := dim (perp Hh)
  set g := slice f U z
  have gbit := slice_sign bit U z
  have hYne : (colset Y U (x + z)).Nonempty := ⟨0, colset_zero U hy⟩
  have hw : 0 ≤ w := le_trans (Nat.cast_nonneg _) hu
  -- the slice table is a submatrix of the restricted table
  have hrk : ((Matrix.of fun (s' : Cube (dim Hh)) (t : colset Y U (x + z)) =>
      g (0 + inc Hh s' + t.1)).rank : ℝ) ≤ r := by
    have hrow : ∀ s' : Cube (dim Hh), inc U (inc Hh s') + x ∈ X := by
      intro s'
      refine (pieces _).mpr ⟨i, ?_⟩
      have hmem : inc U (inc Hh s') ∈ D i := inc_mem Hh s'
      rw [add_assoc]
      exact (D i).add_mem hmem hi
    have hcol : ∀ t : colset Y U (x + z), inc U t.1 + (x + z) ∈ Y :=
      fun t => (mem_filter.mp t.2).2
    have e : (Matrix.of fun (s' : Cube (dim Hh)) (t : colset Y U (x + z)) =>
        g (0 + inc Hh s' + t.1)) =
        (tbl f X Y).submatrix (fun s' => ⟨inc U (inc Hh s') + x, hrow s'⟩)
          (fun t => ⟨inc U t.1 + (x + z), hcol t⟩) := by
      ext s' t
      simp only [Matrix.of_apply, Matrix.submatrix_apply, tbl, g, slice, zero_add, map_add]
      congr 1
      have : inc U (inc Hh s') + x + (inc U t.1 + (x + z)) =
          inc U (inc Hh s') + inc U t.1 + z + (x + x) := by abel
      rw [this, add_self_cube, add_zero]
    have hle := Matrix.rank_submatrix_le (tbl f X Y)
      (fun s' : Cube (dim Hh) => (⟨inc U (inc Hh s') + x, hrow s'⟩ : X))
      (fun t : colset Y U (x + z) => (⟨inc U t.1 + (x + z), hcol t⟩ : Y))
    rw [e]
    exact le_trans (Nat.cast_le.mpr hle) hr
  -- the fibers that are not heavy
  have hε : ((univ.filter fun b : Cube u =>
      (((colset Y U (x + z)).filter fun t => fb Hh t = b).card : ℝ) <
        (colset Y U (x + z)).card / (2 * 2 ^ u)).card : ℝ) ≤ (5 * T * lam * w) * 2 ^ u := by
    refine (light_fibers U (D i) hy).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : T * (lam * u) ≤ T * (lam * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hlam.le) hT.le
    linarith
  have hL0 : 0 < L := by linarith
  have hH := heavy_list gbit Hh 0 (colset Y U (x + z)) hYne (η := 1 / L) (by positivity)
    ((div_le_one hL0).mpr hL1) hrk hε
  -- the arithmetic of the slice bound
  have hβ' : δ / 8 ≤ (colset Y U (x + z)).card / 2 ^ dim U := by
    rw [colset_card, le_div_iff₀ (by positivity)]; exact hcell
  have hsp : sp g ≤ sp f := sp_affine f (inc U) z
  have hsp1 : 1 ≤ sp g := by
    have : sp g ≠ 0 := fun e => sign_ne_zero gbit (zero_of_sp e)
    exact Nat.one_le_iff_ne_zero.mpr this
  have hlk : logb 2 (sp g) ≤ L := by
    rw [hL]
    apply logb_le_logb_of_le (by norm_num) (by exact_mod_cast hsp1)
    have : (sp g : ℝ) ≤ sp f := by exact_mod_cast hsp
    linarith
  have hfin := slice_arith (u := u) (w := w) (lk := logb 2 (sp g)) (T := T) (lam := lam)
    (ε := 5 * T * lam * w) hu hr1 hL1 hδ hβ' (by positivity) le_rfl hlk
  linarith

end
end AffineCoverRank.Flats

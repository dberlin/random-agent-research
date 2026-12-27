import EntGenSteps

/-!
# Proposition 1: the general form of the spectral entropy bound (equation (entgen))

For a sign label `f` on `𝔽₂^n`, a row set `X` that is a union of `s ≥ 1` affine pieces
`a_i + D_i`, an arbitrary column set `Y`, `0 < δ ≤ 1` and the floor
`|X ∩ (z + Y)| ≥ δ 2^n` for every `z`, and all `λ, T > 0`:

`H(p) ≤ 2A/λ + 4β/(3Tδ) L + 5Tλ w₀ L + w₀ + log₂(16 r L/δ) + 2`

with `β = |Y|/2^n`, `A = log₂(1/β)`, `L = log₂(2 sp(f))`, `w₀ = ⌈log₂(8s/δ)⌉`, `r` the rank of the
restricted XOR table and `H(p) = spectralEntropy f`.

The proof follows the paper's four steps:
* Step 1 (`choose_slice`): `W` maximizes `Δ(W) - λ dim W` (the entropy deficit, via
  `potential`); the divergence identity (`diverge_sum`) and Lemma 13 (`light_fibers`).
* Step 2 (`bad_fraction`, with `owner`, `discarded_rows`, `low_columns`, `bad_columns`,
  `pair_count`): the bad sums form a fraction at most `4β/(3Tδ)`.
* Step 3 (`good_slice`): Lemma 23 (`heavy_list`, from Lemma 22 `energy_rank`) on the slice table.
* Step 4 (`entropy_slices`: chain rule and mixture inequality) and the assembly below.
-/

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section

variable {n s : ℕ}

/-- **Proposition 1 (general form, (entgen)).** -/
theorem entropy_general (f : Cube n → ℝ) (bit : ∀ z, f z = 1 ∨ f z = -1)
    (X Y : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x + a i ∈ D i) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    let β : ℝ := Y.card / 2 ^ n
    let A := logb 2 (1 / β)
    let L := logb 2 (2 * (sp f : ℝ))
    let w : ℝ := ⌈logb 2 (8 * s / δ)⌉₊
    let r : ℝ := (tbl f X Y).rank
    spectralEntropy f ≤ 2 * A / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + w +
      logb 2 (16 * r * L / δ) + 2 := by
  classical
  intro β A L w r
  have hf := sign_ne_zero bit
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hYpos : (0 : ℝ) < Y.card := by
    have hp : (0 : ℝ) < ((X.filter fun x => x + 0 ∈ Y).card : ℝ) :=
      lt_of_lt_of_le (by positivity) (floor 0)
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
    have hxY : x ∈ Y := by simpa using (mem_filter.mp hx).2
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, hxY⟩)
  have hr1 : 1 ≤ r := by
    have := (spectral_entropy_rank f hf X Y hδ h1 floor).1
    show (1 : ℝ) ≤ ((tbl f X Y).rank : ℝ)
    exact_mod_cast this
  have hL1 : 1 ≤ L := (length_eq hf).2
  have hL0 : 0 ≤ L := by linarith
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨W, hWdim, hWdiv⟩ := choose_slice Y hYpos lam
  set U := perp W with hU
  have hWU : perp U = W := perp_perp W
  set o := owner D a hs with ho_def
  have ho : ∀ x ∈ X, x + a (o x) ∈ D (o x) := fun x hx => owner_mem D a hs ((pieces x).mp hx)
  -- the residual width of a retained piece is at most `w₀`
  have hu : ∀ i, δ * 2 ^ n / (8 * s) ≤ (2 : ℝ) ^ dim (D i) →
      (dim (perp (hpre U (D i))) : ℝ) ≤ w := by
    intro i hi
    have hle := width_le U (D i)
    have hd : dim (D i) ≤ n := by omega
    have e : (2 : ℝ) ^ n = 2 ^ (n - dim (D i)) * 2 ^ dim (D i) := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    have hp : (0 : ℝ) < 2 ^ dim (D i) := by positivity
    have key : (2 : ℝ) ^ (n - dim (D i)) ≤ 8 * s / δ := by
      rw [e, div_le_iff₀ (by positivity)] at hi
      rw [le_div_iff₀ hδ]
      have h2 : 2 ^ (n - dim (D i)) * δ * 2 ^ dim (D i) ≤ 8 * s * 2 ^ dim (D i) := by
        linarith
      exact le_of_mul_le_mul_right h2 hp
    have hlog : ((n - dim (D i) : ℕ) : ℝ) ≤ logb 2 (8 * s / δ) := by
      have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) key
      rwa [logb_pow, logb_self_eq_one (by norm_num), mul_one] at this
    have hnat : dim (perp (hpre U (D i))) ≤ n - dim (D i) := by omega
    calc (dim (perp (hpre U (D i))) : ℝ) ≤ ((n - dim (D i) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ logb 2 (8 * s / δ) := hlog
      _ ≤ w := Nat.le_ceil _
  -- good points
  let ret : Fin s → Prop := fun i => δ * 2 ^ n / (8 * s) ≤ (2 : ℝ) ^ dim (D i)
  let uu : Fin s → ℝ := fun i => (dim (perp (hpre U (D i))) : ℝ)
  let Good : Cube n → Prop := fun z => ∃ x ∈ X, x + z ∈ Y ∧ ret (o x) ∧
      δ / 8 * 2 ^ dim U ≤ ((cell Y U (x + z)).card : ℝ) ∧
      diverge Y U (D (o x)) (x + z) ≤ T * (lam * uu (o x))
  set G := w + logb 2 (16 * r * L / δ) + 2 + 5 * T * lam * w * L with hG
  have hgood : ∀ z, Good z → spectralEntropy (slice f U z) ≤ G := by
    rintro z ⟨x, hx, hy, hret, hcell, hdiv⟩
    exact good_slice f bit X Y D a pieces U (ho x hx) hy hδ hlam hT (hu _ hret) hcell hdiv
      le_rfl hr1 rfl hL1
  have hG0 : 0 ≤ G := by
    have h16 : 0 ≤ logb 2 (16 * r * L / δ) := by
      apply logb_nonneg (by norm_num)
      rw [le_div_iff₀ hδ, one_mul]
      nlinarith
    have h5 : 0 ≤ 5 * T * lam * w * L :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) hlam.le) hw0) hL0
    linarith
  -- Step 2: the bad points
  have hbad := bad_fraction X Y hδ hT floor Good (X.filter fun x => ¬ ret (o x))
    (Y.filter fun y => ((cell Y U y).card : ℝ) < δ / 8 * 2 ^ dim U)
    (fun x y => T * (lam * uu (o x)) < diverge Y U (D (o x)) y) ?_ ?_ ?_ ?_
  rotate_left
  · intro z hz x hx hy
    by_contra hcon
    simp only [mem_filter, not_or, not_and, not_not, not_lt] at hcon
    exact hz ⟨x, hx, hy, hcon.1 hx, hcon.2.1 hy, hcon.2.2⟩
  · have h := discarded_rows X D a o ho hδ
    have e : (X.filter fun x => ¬ ret (o x)) =
        X.filter fun x => (2 : ℝ) ^ dim (D (o x)) < δ * 2 ^ n / (8 * s) := by
      ext x; simp [ret, not_le]
    rw [e]; exact h
  · have h := low_columns Y U (c := δ / 8) (by positivity)
    rw [show δ / 8 * (2 : ℝ) ^ n = δ * 2 ^ n / 8 by ring] at h
    exact h
  · intro x _
    exact bad_columns Y (diverge Y U (D (o x))) (fun y hy => diverge_nonneg U _ hy)
      (mul_nonneg hlam.le (Nat.cast_nonneg _)) hT (hWdiv (D (o x)))
  -- per-point bound and averaging
  have hpt : ∀ z, spectralEntropy (slice f U z) ≤ G + (if Good z then 0 else L) := by
    intro z
    by_cases hz : Good z
    · rw [ite_eq_left hz, add_zero]; exact hgood z hz
    · rw [ite_eq_right hz]
      have gbit := slice_sign bit U z
      have hcap := (spectral_cap (slice f U z) (sign_ne_zero gbit)).1
      have hsp : sp (slice f U z) ≤ sp f := sp_affine f (inc U) z
      have hsp1 : 1 ≤ sp (slice f U z) :=
        Nat.one_le_iff_ne_zero.mpr fun e => sign_ne_zero gbit (zero_of_sp e)
      have hlk : logb 2 (sp (slice f U z)) ≤ L := by
        apply logb_le_logb_of_le (by norm_num) (by exact_mod_cast hsp1)
        have : (sp (slice f U z) : ℝ) ≤ sp f := by exact_mod_cast hsp
        linarith
      linarith
  have havg : (∑ z, spectralEntropy (slice f U z)) / 2 ^ n ≤
      G + ((univ.filter fun z => ¬ Good z).card : ℝ) / 2 ^ n * L := by
    rw [div_le_iff₀ hN]
    calc ∑ z, spectralEntropy (slice f U z) ≤ ∑ z, (G + if Good z then 0 else L) :=
          sum_le_sum fun z _ => hpt z
      _ = 2 ^ n * G + ((univ.filter fun z => ¬ Good z).card : ℝ) * L := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube, sum_ite,
            sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      _ = (G + ((univ.filter fun z => ¬ Good z).card : ℝ) / 2 ^ n * L) * 2 ^ n := by
          field_simp
  -- Step 4: assembly
  have hent := entropy_slices bit U
  rw [hWU] at hent
  have hA : A = logb 2 (2 ^ n / Y.card) := by
    show logb 2 (1 / (Y.card / 2 ^ n)) = _
    rw [one_div_div]
  have hdW : 2 * (dim W : ℝ) ≤ 2 * A / lam := by
    rw [hA, le_div_iff₀ hlam]; linarith
  have hbL : ((univ.filter fun z => ¬ Good z).card : ℝ) / 2 ^ n * L ≤
      4 * β / (3 * T * δ) * L := mul_le_mul_of_nonneg_right hbad hL0
  linarith

/-- The hypotheses of `entropy_general` are satisfiable (a witness on one bit: the constant
label, one piece equal to the whole cube, `X = Y` the whole cube, `δ = 1`). -/
theorem entropy_general_hypotheses :
    let f : Cube 1 → ℝ := fun _ => 1
    let D : Fin 1 → Space 1 := fun _ => ⊤
    let a : Fin 1 → Cube 1 := fun _ => 0
    (∀ z, f z = 1 ∨ f z = -1) ∧ (∀ x, x ∈ (univ : Finset (Cube 1)) ↔ ∃ i, x + a i ∈ D i) ∧
      (∀ z, (1 : ℝ) * 2 ^ 1 ≤
        (((univ : Finset (Cube 1)).filter fun x => x + z ∈ (univ : Finset (Cube 1))).card : ℝ)) := by
  intro f D a
  refine ⟨fun _ => Or.inl rfl, fun x => ⟨fun _ => ⟨0, Submodule.mem_top⟩, fun _ => mem_univ _⟩,
    fun z => ?_⟩
  rw [filter_true_of_mem (fun _ _ => mem_univ _), card_univ]
  have := card_cube (d := 1)
  rw [this]; norm_num

end
end AffineCoverRank.Flats

#print axioms AffineCoverRank.Flats.entropy_general
#print axioms AffineCoverRank.Flats.energy_rank
#print axioms AffineCoverRank.Flats.heavy_list
#print axioms AffineCoverRank.Flats.entropy_slices
#print axioms AffineCoverRank.Flats.diverge_sum
#print axioms AffineCoverRank.Flats.entropy_general_hypotheses

module

public import AdjacentReversal.UnorderedProbes
public import AdjacentReversalAsymptotic

@[expose] public section
namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical Filter Asymptotics

attribute [local instance] tableEq

def probeExtra (n : ℕ) : Bool := decide (n % 4 = 2)
def probeRows (n : ℕ) := (n - if probeExtra n then 6 else 0) / 4
def probeExp (n : ℕ) := leastGridExp (probeRows n)
def probeWidth (n : ℕ) := 6 * probeExp n + 4

/-- A single budget covers both directions or the one-direction unordered merge. -/
def histogramBudget (n p overhead : ℕ) :=
  overhead + 4 ^ p * ((1 + 2 * (6396 * 4 ^ probeExp n)) * (100 * (probeWidth n + 1) ^ 2)) +
    (2 ^ p).choose 2 * (11 * probeWidth n + 2)

/-- The processor may reuse generated tables. It is charged together with generation,
    and sees all bins simultaneously, including bins of count zero. -/
def SupportsHistograms {r m : ℕ} {η : Bool} (cell : Vertex r η → Grid m)
    (G : Finset (Finset (Vertex r η))) (p k overhead budget : ℕ) : Prop :=
  ∀ {D : Type} {gen : ℕ} (A : ColourArrays m p D) (U : Finset (Table D)),
    FitsExt ∅ U gen → (∀ c t x i, Has U (A c t x i)) →
    (∀ (swap : Fin 4 → Fin 4 → Bool) (dirs : Finset Bool),
      ∃ out : Finset (Bool × Fin p) → Word D k,
        (∀ s b R, wordNat (out s) b R =
          #{e ∈ dirs ×ˢ G | probeSupport (orientedBits A cell swap) b R e = s}) ∧
        ∀ (T : Finset (Table D)) (post : ℕ), gen + post ≤ overhead →
          FitsExt (U ∪ univ.biUnion fun s => wordSet (out s)) T post → Fits T budget) ∧
    (∃ out : Sym2 (Finset (Fin p)) → Word D k,
      (∀ z b R, wordNat (out z) b R =
        #{e ∈ G | e.image (vertexSupport A cell b R) = z.toFinset}) ∧
      ∀ (T : Finset (Table D)) (post : ℕ), gen + post ≤ overhead →
        FitsExt (U ∪ univ.biUnion fun z => wordSet (out z)) T post → Fits T budget)

private theorem probe_params {n : ℕ} (he : Even n) (hn : 1100 ≤ n) :
    4 * probeRows n + (if probeExtra n then 6 else 0) = n ∧
    2 ≤ probeExp n ∧ 4 * 4 ^ probeExp n ≤ probeRows n ∧
    probeRows n + 6 ≤ 4 ^ probeExp n * 4 ^ probeExp n ∧
    4 ^ probeExp n * 4 ^ probeExp n < 16 * n ∧
    n ≤ 2 ^ probeWidth n ∧ 3 * n / 2 < 2 ^ probeWidth n := by
  have hmod := Nat.even_iff.mp he
  have hrow : 4 * probeRows n + (if probeExtra n then 6 else 0) = n := by
    unfold probeRows probeExtra
    by_cases h : n % 4 = 2 <;> simp [h] <;> omega
  have h6 : (if probeExtra n then 6 else 0) ≤ 6 := by split <;> omega
  have hr : 262 ≤ probeRows n := by omega
  have hm : 2 ≤ probeExp n := leastGridExp_ge_two (by omega)
  have hsq := leastGridExp_spec (probeRows n)
  have hu := leastGridExp_sq_lt (probeRows n) (by change 1 ≤ probeExp n; omega)
  have hw : 16 * (4 ^ probeExp n * 4 ^ probeExp n) ≤ 2 ^ probeWidth n := by
    rw [four_pow_eq_two_pow, ← pow_add, mul_comm]
    change 2 ^ _ * 2 ^ 4 ≤ 2 ^ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold probeWidth; omega)
  change probeRows n + 6 ≤ 4 ^ probeExp n * 4 ^ probeExp n at hsq
  exact ⟨hrow, hm, leastGridExp_four_mul_le hr, hsq,
    hu.trans_le (Nat.mul_le_mul_left _ (by omega)), by omega, by omega⟩

private theorem extend_budget {D : Type} {T : Finset (Table D)} {a b : ℕ}
    (h : Fits T a) (hab : a ≤ b) : Fits T b := by
  obtain ⟨l, hl, hs, ht⟩ := h
  exact ⟨l, hl, hs.trans hab, ht⟩

/-- The cells precede the choice of level, and the graph precedes even the probe
    count and overhead allowance. All conventions use the very same graph. -/
def HistogramConstruction (n : ℕ) : Prop :=
  let r := probeRows n
  let η := probeExtra n
  let m := probeExp n
  ∃ cell : Vertex r η → Grid m, ValidCells cell ∧
    Fintype.card (Vertex r η) = n ∧
    2 * n ≤ (auxGrid cell).card ∧ (auxGrid cell).card ≤ 2 * n + 6144 * 4 ^ m ∧
    ∀ d < n / 6, let l := n / 2 + d
      let threshold := (auxGrid cell).card + 3 * n / 2 + l
      ∃ G : Finset (Finset (Vertex r η)),
        Graph G ∧ Prism.Connected G ∧ Proper G ∧
        (∀ v : Vertex r η, #{e ∈ G | v ∈ e} = 3) ∧ G.card = 3 * n / 2 ∧
        ExactCover G (l + 1) ∧ ¬ Fits (Multi.targets (label cell) (auxGrid cell) G) threshold ∧
        (∀ H ∈ familyY r η d, Fits (Multi.targets (label cell) (auxGrid cell) H) threshold) ∧
        ∀ p overhead : ℕ, 4 ^ p ≤ n → SupportsHistograms cell G p (probeWidth n) overhead
          (histogramBudget n p overhead)

theorem histogram_construction {n : ℕ} (he : Even n) (hn : 1100 ≤ n) :
    HistogramConstruction n := by
  obtain ⟨hnr, hm, hrlo, hr, _, hwidth, hcard⟩ := probe_params he hn
  obtain ⟨cell, hv, hlevel⟩ := theorem_11_probe_graph (probeExtra n) hm hrlo hr
  have hvn : Fintype.card (Vertex (probeRows n) (probeExtra n)) = n := (card_vertex _ _).trans hnr
  refine ⟨cell, hv, hvn, by simpa only [hvn] using auxGrid_card_ge hv, ?_, ?_⟩
  · simpa only [hvn] using auxGrid_card_le (by omega) cell
  intro d hd l threshold
  obtain ⟨G, hg, hc, hp, hdeg, hcov, hno, hyes, hh⟩ := hlevel d (by rw [hnr]; exact hd)
  have hsize := (cubic_edge_card hg hdeg).trans (by rw [hnr])
  have hl : 2 * probeRows n + (if probeExtra n then 3 else 0) + d = l := by
    unfold l
    cases hx : probeExtra n <;> simp [hx] at hnr ⊢ <;> omega
  refine ⟨G, hg, hc, hp, hdeg, hsize, hl ▸ hcov, ?_, ?_, ?_⟩
  · rw [hno, hsize, hl]; unfold threshold; omega
  · intro H hH
    obtain ⟨hg', _, _, hd', _⟩ := (mem_filter.mp hH).2
    rw [hyes H hH, cubic_edge_card hg' hd', hnr, hl]
  intro p overhead hpn D gen A U hu ha
  have hpk : p ≤ probeWidth n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) p).trans (hpn.trans hwidth))
  constructor
  · intro swap dirs
    obtain ⟨out, ho, hf⟩ := hh (k := probeWidth n) le_rfl hpk A swap dirs U hu ha
    refine ⟨out, ho, ?_⟩
    intro T post hover ht
    apply extend_budget (hf T post ht)
    have hd2 : dirs.card ≤ 2 := by simpa using card_le_univ dirs
    unfold histogramBudget
    rw [add_right_comm gen]
    exact le_trans (by gcongr) (Nat.le_add_right _ _)
  · obtain ⟨ord, eo, hf⟩ := hh (k := probeWidth n) le_rfl hpk A (fun _ _ => false) {false} U hu ha
    let V := U ∪ univ.biUnion fun s => wordSet (ord s)
    have hav (s i) : Has V (ord s i) := .inr (mem_union_right _
      (mem_biUnion.mpr ⟨s, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩))
    obtain ⟨out, ho, eh⟩ := unordered_probe_histogram_fits A cell (fun _ _ => false) false
      hg hp (hsize.trans_lt hcard) ord hav eo
    refine ⟨out, eh, ?_⟩
    intro T post hover ht
    have hmrg := ho.mono_len (Nat.mul_le_mul_left _ (show
      (if G.card = 0 then 0 else 11 * probeWidth n + 2) ≤ 11 * probeWidth n + 2 by split <;> omega))
    apply extend_budget (hf T _ (hmrg.trans' (ht.mono_base
      (union_subset_union subset_union_left (Subset.refl _)))))
    unfold histogramBudget
    rw [card_singleton, ← add_assoc, add_right_comm _ _ post, add_right_comm gen]
    gcongr; omega

private theorem budget_nat_le (n p overhead : ℕ) :
    histogramBudget n p overhead ≤
      overhead + 1300000 * 4 ^ p * 4 ^ probeExp n * (probeWidth n + 1) ^ 2 := by
  have hchoose : (2 ^ p).choose 2 ≤ 4 ^ p := by
    apply (Nat.choose_le_pow _ _).trans
    rw [← pow_mul, mul_comm p, ← four_pow_eq_two_pow]
  have hq : 1 ≤ 4 ^ probeExp n := Nat.one_le_pow _ _ (by decide)
  have hk : 11 * probeWidth n + 2 ≤ 13 * (probeWidth n + 1) ^ 2 := by nlinarith
  unfold histogramBudget
  rw [add_assoc]
  apply Nat.add_le_add_left
  calc
    _ ≤ 4 ^ p * ((4 ^ probeExp n + 2 * (6396 * 4 ^ probeExp n)) *
          (100 * (probeWidth n + 1) ^ 2)) + 4 ^ p * (13 * (probeWidth n + 1) ^ 2) := by gcongr
    _ ≤ 4 ^ p * ((4 ^ probeExp n + 2 * (6396 * 4 ^ probeExp n)) *
          (100 * (probeWidth n + 1) ^ 2)) +
          4 ^ p * (20700 * 4 ^ probeExp n * (probeWidth n + 1) ^ 2) := by gcongr; omega
    _ = _ := by ring

def probeScale (n p : ℕ) : ℝ := 4 ^ p * Real.sqrt n * (Real.logb 2 n) ^ 2

private theorem scale_bounds {n : ℕ} (he : Even n) (hn : 1100 ≤ n) (p overhead : ℕ) :
    (4 : ℝ) ^ p ≤ probeScale n p ∧
    (histogramBudget n p overhead : ℝ) ≤ overhead + 629200000 * probeScale n p := by
  obtain ⟨hr, hm, hq, _, hsq, _⟩ := probe_params he hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by simpa using hn')
  have hlog : (probeExp n : ℝ) ≤ Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) (probeExp n)).trans
      (show 4 ^ probeExp n ≤ n by omega))
  have hm' : (2 : ℝ) ≤ probeExp n := by exact_mod_cast hm
  have hlog1 : 1 ≤ Real.logb 2 n := by linarith
  have hside : (4 : ℝ) ^ probeExp n ≤ 4 * Real.sqrt n := by
    have hs' : ((4 : ℝ) ^ probeExp n) ^ 2 < 16 * n := by rw [sq]; exact_mod_cast hsq
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity), Real.sqrt_nonneg (n : ℝ)]
  have hbits : (probeWidth n : ℝ) + 1 ≤ 11 * Real.logb 2 n := by
    unfold probeWidth; push_cast; linarith
  unfold probeScale
  constructor
  · calc
      _ = (4 : ℝ) ^ p * 1 * 1 ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have hb := Nat.cast_le (α := ℝ) |>.mpr (budget_nat_le n p overhead)
    push_cast at hb
    apply hb.trans
    calc
      _ ≤ (overhead : ℝ) + 1300000 * 4 ^ p * (4 * Real.sqrt n) *
          (11 * Real.logb 2 n) ^ 2 := by gcongr
      _ = _ := by ring

/-- Along any schedule of growing even sizes (including repeated sizes for
    different levels), the two paper hypotheses suffice. Neither a bit-width
    hypothesis nor an extra bound on the unordered merge is needed. -/
theorem theorem_11_histogram_transfer {ι : Type*} {l : Filter ι}
    {n p overhead : ι → ℕ} (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hp : (fun i => probeScale (n i) (p i)) =o[l] (fun i => (n i : ℝ)))
    (ho : (fun i => (overhead i : ℝ)) =o[l] (fun i => (n i : ℝ))) :
    (fun i => (histogramBudget (n i) (p i) (overhead i) : ℝ)) =o[l] (fun i => (n i : ℝ)) ∧
    ∀ᶠ i in l, HistogramConstruction (n i) ∧ 4 ^ p i ≤ n i := by
  have hlarge := hn.eventually (eventually_ge_atTop 1100)
  constructor
  · apply IsBigO.trans_isLittleO _ (ho.add (hp.const_mul_left 629200000))
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [he, hlarge] with i hei hni
    simp only [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (scale_bounds hei hni (p i) (overhead i)).2.trans (Real.le_norm_self _)
  · filter_upwards [he, hlarge, hp.bound (by norm_num : (0 : ℝ) < 1)] with i hei hni hi
    simp only [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
    refine ⟨histogram_construction hei hni, ?_⟩
    exact_mod_cast ((scale_bounds hei hni (p i) (overhead i)).1.trans
      ((Real.le_norm_self _).trans hi))

/-- The quarter-log schedule in the paper implies the scale hypothesis,
    with an arbitrary fixed positive gap. -/
theorem probeScale_of_log_gap {ι : Type*} {l : Filter ι} {n p : ι → ℕ}
    (hn : Tendsto n l atTop) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ i in l, (p i : ℝ) ≤ (1 / 4 - ε) * Real.logb 2 (n i)) :
    (fun i => probeScale (n i) (p i)) =o[l] (fun i => (n i : ℝ)) := by
  have ht : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hl : (fun i => Real.logb 2 (n i)) =o[l] (fun i => (n i : ℝ) ^ ε) := by
    simpa only [Real.logb, Function.comp_def, div_eq_inv_mul] using
      ((isLittleO_log_rpow_atTop hε).comp_tendsto ht).const_mul_left (Real.log 2)⁻¹
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h, ht.eventually (eventually_gt_atTop 0),
    (hl.pow (by decide : 0 < 2)).bound hc] with i hi hni hlog
  have hpow : (4 : ℝ) ^ p i ≤ (n i : ℝ) ^ (1 / 2 - 2 * ε) := by
    calc
      _ = (2 : ℝ) ^ (2 * (p i : ℝ)) := by
        rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
          pow_mul]; norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (n i) * (1 / 2 - 2 * ε)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
      _ = _ := by rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hni]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hlog
  unfold probeScale
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hni.le]
  calc
    _ ≤ (n i : ℝ) ^ (1 / 2 - 2 * ε) * Real.sqrt (n i) * (c * ((n i : ℝ) ^ ε) ^ 2) := by
      gcongr
    _ = c * ((n i : ℝ) ^ (1 / 2 - 2 * ε) * (n i : ℝ) ^ (1 / 2 : ℝ) *
        (n i : ℝ) ^ (ε * (2 : ℕ))) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_mul_natCast hni.le]; ring
    _ = _ := by
      rw [← Real.rpow_add hni, ← Real.rpow_add hni,
        show (1 / 2 - 2 * ε) + 1 / 2 + ε * (↑(2 : ℕ) : ℝ) = 1 by norm_num; ring,
        Real.rpow_one]


end
end Multi.AdjacentReversal.Histogram

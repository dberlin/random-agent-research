module

public import AdjacentReversal.FibreTail

/-! Theorem 11: range of successful graph-dependent thresholds. The choice
of the cheap graph is uniform in the encoding, probes and bin convention. -/

@[expose] public section
namespace Multi.AdjacentReversal.Histogram
noncomputable section
open Finset Classical Filter Asymptotics
attribute [local instance] tableEq

variable {r m p k overhead : ℕ} {η : Bool} {D : Type}

/-- The output can be computed from exact bins. The postprocessor is charged
on top of the generated arrays, without assuming a cost for the bins themselves. -/
def FromBins (cell : Vertex r η → Grid m) (H : Finset (Finset (Vertex r η)))
    (p k overhead : ℕ) (t : Table D) : Prop :=
  ∃ (A : ColourArrays m p D) (U : Finset (Table D)) (gen post : ℕ),
    FitsExt ∅ U gen ∧ (∀ c j x i, Has U (A c j x i)) ∧ gen + post ≤ overhead ∧
    ((∃ (swap : Fin 4 → Fin 4 → Bool) (dirs : Finset Bool),
      ∀ out : Finset (Bool × Fin p) → Word D k,
        (∀ s b R, wordNat (out s) b R =
          #{e ∈ dirs ×ˢ H | probeSupport (orientedBits A cell swap) b R e = s}) →
        FitsExt (U ∪ univ.biUnion fun s => wordSet (out s)) {t} post) ∨
    (∀ out : Sym2 (Finset (Fin p)) → Word D k,
      (∀ z b R, wordNat (out z) b R =
        #{e ∈ H | e.image (vertexSupport A cell b R) = z.toFinset}) →
      FitsExt (U ∪ univ.biUnion fun z => wordSet (out z)) {t} post))

theorem FromBins.fits {cell : Vertex r η → Grid m} {H : Finset (Finset (Vertex r η))}
    {t : Table D} {budget : ℕ} (ht : FromBins cell H p k overhead t)
    (hs : SupportsHistograms cell H p k overhead budget) : Fits {t} budget := by
  obtain ⟨A, U, gen, post, hg, ha, hc, how⟩ := ht
  obtain ⟨ordered, unordered⟩ := hs A U hg ha
  rcases how with ⟨swap, dirs, hp⟩ | hp
  · obtain ⟨out, ho, hf⟩ := ordered swap dirs
    exact hf {t} post hc (hp out ho)
  · obtain ⟨out, ho, hf⟩ := unordered
    exact hf {t} post hc (hp out ho)

/-- The comparison uses the joint decision on actual simple connected properly
coloured cubic graphs, not recovery of the graph from the scalar encoding. -/
def RangeAt (n u p overhead : ℕ) (loss : ℝ) : Prop :=
  let r := probeRows n
  let η := probeExtra n
  ∃ cell : Vertex r η → Grid (probeExp n), ValidCells cell ∧
    Fintype.card (Vertex r η) = n ∧ ∀ d < n / 6,
    let joint := (auxGrid cell).card + 3 * n / 2 + (n / 2 + d)
    ∃ H : Finset (Finset (Vertex r η)), Graph H ∧ Prism.Connected H ∧ Proper H ∧
      (∀ v : Vertex r η, #{e ∈ H | v ∈ e} = 3) ∧ ExactCover H (n / 2 + d + 1) ∧
      ¬ Fits (Multi.targets (label cell) (auxGrid cell) H) joint ∧
      ∀ {D : Type} [Fintype D], Fintype.card D + 1 ≤ u →
      ∀ (f : Finset (Finset (Vertex r η)) → Table D) (ρ : ℝ), 0 ≤ ρ →
      (∀ t, (#{G ∈ familyY r η d | f G = t} : ℝ) ≤ (2 : ℝ) ^ (ρ * n * Real.logb 2 n)) →
      FromBins cell H p (probeWidth n) overhead (f H) →
      ∀ T : Finset (Finset (Vertex r η)) → ℕ,
      (∀ J, Graph J → Prism.Connected J → Proper J → (∀ v, #{e ∈ J | v ∈ e} = 3) →
        (Fits {f J} (T J) ↔ Fits (Multi.targets (label cell) (auxGrid cell) J) joint)) →
      ∃ G ∈ familyY r η d, B_bound n d - ρ * n - loss < (T G : ℝ) - T H

def rangeLoss (n p overhead : ℕ) : ℝ :=
  80081 * n / Real.logb 2 n + histogramBudget n p overhead

theorem range_finite {n u : ℕ} (hc : HistogramConstruction n) (hn : 1100 ≤ n)
    (hu : u ≤ 2 * n) (hp : 4 ^ p ≤ n) : RangeAt n u p overhead (rangeLoss n p overhead) := by
  obtain ⟨cell, hv, hn', _, _, levels⟩ := hc
  have eq := (card_vertex _ _).symm.trans hn'
  have hr : 4 ≤ probeRows n := by
    have h : (if probeExtra n then 6 else 0) ≤ 6 := by split <;> omega
    omega
  refine ⟨cell, hv, hn', ?_⟩
  intro d hd joint
  obtain ⟨H, hg, hconn, hcol, hdg, _, he, hno, hyes, hh⟩ := levels d hd
  refine ⟨H, hg, hconn, hcol, hdg, he, hno, ?_⟩
  intro D inst hD f ρ hρ hf bins T success
  have accepts : ∀ J ∈ familyY (probeRows n) (probeExtra n) d, Fits {f J} (T J) := by
    intro J hJ
    obtain ⟨g, c, a, b, _⟩ := (mem_filter.mp hJ).2
    exact (success J g c a b).mpr (hyes J hJ)
  have rejects := mt (success H hg hconn hcol hdg).mp hno
  obtain ⟨G, hG, gap⟩ := threshold_spread eq hr hd (hD.trans hu) f hρ hf T accepts H rejects
    (bins.fits (hh p overhead hp))
  refine ⟨G, hG, ?_⟩
  rw [rangeLoss, ← sub_sub]
  exact gap

/-- The loss is uniform over all levels and encodings. The guard bit counts
as one input, so the case of a single input uses an empty data alphabet. -/
theorem theorem_11_histogram_range {ι : Type*} {l : Filter ι} {n u p overhead : ι → ℕ}
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hu : (fun i => (u i : ℝ)) =O[l] (fun i => Real.logb 2 (n i)))
    (hp : (fun i => probeScale (n i) (p i)) =o[l] (fun i => (n i : ℝ)))
    (ho : (fun i => (overhead i : ℝ)) =o[l] (fun i => (n i : ℝ))) :
    (fun i => rangeLoss (n i) (p i) (overhead i)) =o[l] (fun i => (n i : ℝ)) ∧
    ∀ᶠ i in l, RangeAt (n i) (u i) (p i) (overhead i) (rangeLoss (n i) (p i) (overhead i)) := by
  obtain ⟨hb, hc⟩ := theorem_11_histogram_transfer hn he hp ho
  have ht : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlog : (fun i => Real.logb 2 (n i)) =o[l] (fun i => (n i : ℝ)) := by
    simpa only [Real.logb, Function.comp_def, id_eq, div_eq_inv_mul] using
      (Real.isLittleO_log_id_atTop.comp_tendsto ht).const_mul_left (Real.log 2)⁻¹
  constructor
  · refine IsLittleO.add ?_ hb
    apply IsLittleO.of_bound
    intro c hpos
    have grow := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp ht
    filter_upwards [grow.eventually (eventually_ge_atTop (80081 / c))] with i hi
    change 80081 / c ≤ Real.logb 2 (n i) at hi
    have hL : 0 < Real.logb 2 (n i) := lt_of_lt_of_le (by positivity) hi
    change ‖80081 * (n i : ℝ) / Real.logb 2 (n i)‖ ≤ c * ‖(n i : ℝ)‖
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).mp hi) (Nat.cast_nonneg (α := ℝ) (n i))]
  · filter_upwards [hc, hn.eventually (eventually_ge_atTop 1100),
      (hu.trans_isLittleO hlog).bound (by norm_num : (0 : ℝ) < 2)] with i h hi hui
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hui
    exact range_finite h.1 hi (by exact_mod_cast hui) h.2

/-- It suffices for the encoding to determine a graph within the yes family.
The span bound only compares those graphs with the fixed cheap graph; in
particular it holds for a common threshold when `span = 0`. -/
def NoNarrow (n u p overhead : ℕ) (span : ℝ) : Prop :=
  let r := probeRows n
  let η := probeExtra n
  ∃ cell : Vertex r η → Grid (probeExp n), ValidCells cell ∧
    Fintype.card (Vertex r η) = n ∧ ∀ d < n / 6,
    let joint := (auxGrid cell).card + 3 * n / 2 + (n / 2 + d)
    ∃ H : Finset (Finset (Vertex r η)), Graph H ∧ Prism.Connected H ∧ Proper H ∧
      (∀ v : Vertex r η, #{e ∈ H | v ∈ e} = 3) ∧ ExactCover H (n / 2 + d + 1) ∧
      ¬ Fits (Multi.targets (label cell) (auxGrid cell) H) joint ∧
      ∀ {D : Type} [Fintype D], Fintype.card D + 1 ≤ u →
      ∀ f : Finset (Finset (Vertex r η)) → Table D, Set.InjOn f (familyY r η d) →
      FromBins cell H p (probeWidth n) overhead (f H) →
      ∀ T : Finset (Finset (Vertex r η)) → ℕ,
      (∀ G ∈ familyY r η d, (T G : ℝ) - T H ≤ span) →
      ¬ ∀ J, Graph J → Prism.Connected J → Proper J → (∀ v, #{e ∈ J | v ∈ e} = 3) →
        (Fits {f J} (T J) ↔ Fits (Multi.targets (label cell) (auxGrid cell) J) joint)

theorem RangeAt.noNarrow {n u : ℕ} {loss span : ℝ}
    (h : RangeAt n u p overhead loss) (small : loss + span ≤ 7 / 6 * (n : ℝ)) :
    NoNarrow n u p overhead span := by
  obtain ⟨cell, hv, hn, levels⟩ := h
  refine ⟨cell, hv, hn, ?_⟩
  intro d hd joint
  obtain ⟨H, hg, hconn, hcol, hdg, he, hno, gap⟩ := levels d hd
  refine ⟨H, hg, hconn, hcol, hdg, he, hno, ?_⟩
  intro D inst dim f inj bins T narrow success
  have hf : ∀ t, (#{G ∈ familyY (probeRows n) (probeExtra n) d | f G = t} : ℝ) ≤
      (2 : ℝ) ^ ((0 : ℝ) * n * Real.logb 2 n) := by
    intro t
    rw [zero_mul, zero_mul, Real.rpow_zero]
    norm_cast
    apply card_le_one.mpr
    intro G hG J hJ
    obtain ⟨a,b⟩ := mem_filter.mp hG
    obtain ⟨c,e⟩ := mem_filter.mp hJ
    exact inj a c (b.trans e.symm)
  obtain ⟨G, hG, hgt⟩ := gap dim f 0 le_rfl hf bins T success
  linarith [narrow G hG, B_bound_ge_seven_sixths hd]

/-- Uniform impossibility of an `o(n)` span, with arbitrary growing even
sizes, levels, encodings and graph-dependent thresholds. -/
theorem theorem_11_no_narrow {ι : Type*} {l : Filter ι} {n u p overhead : ι → ℕ} {span : ι → ℝ}
    (hn : Tendsto n l atTop) (he : ∀ᶠ i in l, Even (n i))
    (hu : (fun i => (u i : ℝ)) =O[l] (fun i => Real.logb 2 (n i)))
    (hp : (fun i => probeScale (n i) (p i)) =o[l] (fun i => (n i : ℝ)))
    (ho : (fun i => (overhead i : ℝ)) =o[l] (fun i => (n i : ℝ)))
    (hs : span =o[l] (fun i => (n i : ℝ))) :
    ∀ᶠ i in l, NoNarrow (n i) (u i) (p i) (overhead i) (span i) := by
  obtain ⟨loss, ranges⟩ := theorem_11_histogram_range hn he hu hp ho
  filter_upwards [ranges, (loss.add hs).bound (by norm_num : (0 : ℝ) < 7 / 6)] with i h bound
  simp only [Real.norm_eq_abs, Nat.abs_cast] at bound
  exact h.noNarrow ((le_abs_self _).trans bound)

#print axioms FromBins.fits
#print axioms range_finite
#print axioms theorem_11_no_narrow
#check theorem_11_histogram_range
#print axioms theorem_11_histogram_range
end
end Multi.AdjacentReversal.Histogram

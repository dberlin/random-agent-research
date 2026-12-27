module

public import PachSimultaneous

/-! # Forced rows for the clipped determinant estimate, including no forced rows -/

@[expose] public section
namespace PachSelection

open Matrix Finset Module MeasureTheory Metric Real WithLp
open scoped InnerProductSpace Pointwise ENNReal

variable {d : ℕ} {x : ℝ}

/-- No dimension-dependent or positive-codimension assumption is needed when
    projecting away the zero subspace. -/
theorem projectedLog_empty (hd : 0 < d) (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1) :
    log (∏ i, enlargedRadius (K i) x) ≤ projectedLog K x ∅ ⊥ := by
  have hkd := ballKappa_pos hd
  have hzero : ballKappa 0 ≤ 1 := by
    have h := ballKappa_prod_le 0 d (r := 0) (s := 1) (R := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply le_of_mul_le_mul_right _ hkd
    simpa using h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Real.log_prod (fun i _ => (enlargedRadius_pos hd (hc i) (hn i) x).ne'), projectedLog]
  simp only [card_empty, Nat.cast_zero, sub_zero, Nat.sub_zero, sdiff_empty]
  rw [le_div_iff₀ hd', Finset.sum_mul]
  apply sum_le_sum
  intro i _
  let D := K i + closedBall 0 (exp (-x))
  have hb : ∀ y ∈ D, ‖y‖ ≤ 1 + exp (-x) := by
    rintro _ ⟨y, hy, z, hz, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz
    exact (norm_add_le _ _).trans (add_le_add (hK i _ hy) hz)
  have hv := (projection_volume_bounds ⊥ D (by positivity) hb).1
  rw [finrank_bot, pow_zero, mul_one] at hv
  have hpos : 0 < volume.real D / ballKappa d := by
    refine lt_of_le_of_ne (div_nonneg measureReal_nonneg hkd.le) ?_
    intro hz
    have h := enlargedRadius_pos hd (hc i) (hn i) x
    change 0 < (volume.real D / ballKappa d) ^ (1 / (d : ℝ)) at h
    rw [← hz, Real.zero_rpow (by positivity)] at h
    exact lt_irrefl _ h
  rw [enlargedRadius, log_rpow hpos, mul_right_comm, one_div, inv_mul_cancel₀ hd'.ne', one_mul]
  exact Real.log_le_log hpos (div_le_div_of_nonneg_right
    (hv.trans (mul_le_of_le_one_left measureReal_nonneg hzero)) hkd.le)

/-- A single choice of spectral optimizers works for the forcing gain, the
    clipping room and the later capacity problem. The determinant of the
    selected Gram matrix is strictly positive even for the empty selection. -/
theorem exists_forcing_gain {ι : Fin d → Type*} [∀ i, Fintype (ι i)]
    {w : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {ε : ℝ}
    (hd : 0 < d) (hx : 10000000000 ≤ x)
    (K : Fin d → Set (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (hK : ∀ i, ∀ y ∈ K i, ‖y‖ ≤ 1)
    (hF : -(d : ℝ) ≤ log (∏ i, enlargedRadius (K i) x))
    (hw : ∀ i r, 0 ≤ w i r) (hmass : ∀ i, ∑ r, w i r ≤ 1)
    (hv : ∀ i r, 0 < w i r → toLp 2 (v i r) ∈ K i)
    (hsum : (1 - ∑ i, rowMoment w v i).PosSemidef)
    (htotal : ↑d - ε ≤ ∑ i, (rowMoment w v i).trace) (hε : ε ≤ 1 / 32) :
    let b := exp (-x / 8) / d
    let s := x / 1000000000
    ∃ H : Fin d → Matrix (Fin d) (Fin d) ℝ, ∃ hH : ∀ i, (H i).PosSemidef,
      let E := univ.filter fun i => (d : ℝ) / 16 < weakCount (hH i).isHermitian b
      let P := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian b
      ∃ hP : P.IsHermitian,
        let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
        let p := max E.card ℓ
        (∀ i, H i ∈ convexHull ℝ ((fun y : EuclideanSpace ℝ (Fin d) =>
          vecMulVec y.ofLp y.ofLp) '' K i)) ∧
        (d : ℝ) * exp (-s) ≤ (d : ℝ) - E.card ∧
        ∃ (S : Finset (Fin d)) (y : Fin d → EuclideanSpace ℝ (Fin d)) (g : ℝ),
          S.card < d ∧ (∀ i ∈ S, y i ∈ K i) ∧ finrank ℝ (sp y S) = S.card ∧
          0 < (gramOn y S).det ∧ 0 ≤ g ∧ ((d : ℝ) * exp (-s) ≤ p → 3 * s * p ≤ 2 * g) ∧
          log (∏ i, enlargedRadius (K i) x) + g ≤
            log (√(gramOn y S).det) + projectedLog K x S (sp y S) := by
  intro b s
  have hdata := exists_narrow_forcing_gain hd (by linarith only [hx]) K hc hn hK hF
    hw hmass hv hsum htotal hε
  unfold HasNarrowGain at hdata
  obtain ⟨H, hH, hP, hopt, _, hp, hroom, hnar⟩ := hdata
  refine ⟨H, hH, hP, fun i => (hopt i).1, hroom (by linarith only [hx]), ?_⟩
  let E := univ.filter fun i => (d : ℝ) / 16 < weakCount (hH i).isHermitian b
  let ℓ := (univ.filter fun i => 1 / 8 ≤ hP.eigenvalues (Tuple.sort hP.eigenvalues i)).card
  let p := max E.card ℓ
  by_cases hlarge : (d : ℝ) * exp (-s) ≤ p
  · have hpos : 0 ≤ x := by linarith only [hx]
    have hp' : x * p ≤ 768 * d := hp
    have hpaid : 3 * s * p ≤ 2 * (p * x / 10000000) := by
      unfold s
      linarith only [mul_nonneg hpos (Nat.cast_nonneg (α := ℝ) p)]
    have hlt : ⌈(p : ℝ) / 64⌉₊ < d := by
      obtain ⟨h, _, h2, _⟩ := forcing_count_bounds hd (by linarith only [hx]) hp' hlarge rfl
      omega
    have hsel (y : Fin d → EuclideanSpace ℝ (Fin d)) (i) (hi : ∃ r, 0 < w i r ∧
        y i = toLp 2 (v i r)) : y i ∈ K i := by
      obtain ⟨r, hr, he⟩ := hi
      exact he.symm ▸ hv i r hr
    rcases max_choice E.card ℓ with he | he
    · obtain ⟨S, _, hs, y, hy, hdim, hg, hgain⟩ := hnar he hlarge
      refine ⟨S, y, p * x / 10000000, hs.trans_lt hlt, fun i hi => hsel y i (hy i hi),
        hdim.trans hs.symm, lt_of_lt_of_le (by positivity) hg, by positivity,
        fun _ => hpaid, hgain⟩
    · change p = ℓ at he
      obtain ⟨_, S, W, a, hf, hs, _⟩ := exists_simultaneous_forced_rows hd w v hw hmass
        (fun i r hr => hK i _ (hv i r hr)) hsum htotal hε H hH b
      have hs' : S.card = ⌈(p : ℝ) / 64⌉₊ := by rw [he]; exact hs
      rw [he] at hp' hlarge
      obtain ⟨y, hy, hdim, hg, hgain⟩ := simultaneous_forcing_bonus hd hx K hc hn hF hp'
        hlarge hH (fun i => (hopt i).2.2) hf hs
      rw [← he] at hgain
      exact ⟨S, y, p * x / 10000000, hs'.trans_lt hlt, fun i hi => hsel y i (hy i hi),
        hdim, hg, by positivity, fun _ => hpaid, hgain⟩
  · have hspan : sp (0 : Fin d → EuclideanSpace ℝ (Fin d)) ∅ = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Submodule.zero_mem _
    refine ⟨∅, 0, 0, hd, by simp, by simp [hspan], by simp [gramOn], le_rfl,
      fun h => (hlarge h).elim, ?_⟩
    simpa [hspan, gramOn] using projectedLog_empty (x := x) hd K hc hn hK

end PachSelection

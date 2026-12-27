module

public import Thm5_Ient

/-!
# Theorem 5: the optimizer

Existence of a maximizer of `∏ m_i(z)` on `{z ∈ [0,1]^A : J(z) ≤ D}` and, when
the table on the support does not fit into the budget, the stationarity
identities `v_u = θ ∑_i p_i(u)/m_i`, `J = D` at the maximizer. The paper
obtains these from the penalized problems and a continuity argument in `θ`;
here the multiplier `θ` comes directly from the constrained maximizer.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset Set Filter Topology
open scoped Classical

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

/-- Words that some address can take. -/
def supp (p : I → A → ℝ) : Finset A := univ.filter fun a => ∃ i, 0 < p i a

theorem mem_supp {p : I → A → ℝ} {a : A} : a ∈ supp p ↔ ∃ i, 0 < p i a := by
  simp [supp]

def prodMean (p : I → A → ℝ) (z : A → ℝ) : ℝ := ∏ i, rowMean p z i

theorem continuous_prodMean (p : I → A → ℝ) : Continuous (prodMean p) :=
  continuous_finsetProd _ fun i _ => continuous_rowMean p i

theorem prodMean_nonneg {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {z : A → ℝ}
    (hz : ∀ a, 0 ≤ z a) : 0 ≤ prodMean p z := prod_nonneg fun i _ => rowMean_nonneg hp hz i

theorem prodMean_le_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    {z : A → ℝ} (hz0 : ∀ a, 0 ≤ z a) (hz : ∀ a, z a ≤ 1) : prodMean p z ≤ 1 :=
  prod_le_one₀ (fun i _ => rowMean_nonneg hp hz0 i) fun i _ => rowMean_le_one hp hsum hz i

theorem isCompact_feasible (D : ℝ) : IsCompact (feasible A D) := by
  have h : feasible A D = (Set.pi Set.univ fun _ : A => Icc (0 : ℝ) 1) ∩ Jcost ⁻¹' Iic D := by
    ext z
    exact ⟨fun h => ⟨fun a _ => h.1 a, h.2⟩, fun h => ⟨fun a => h.1 a trivial, h.2⟩⟩
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_Iic.preimage continuous_Jcost)

theorem zero_mem_feasible {D : ℝ} (hD : 0 ≤ D) : (0 : A → ℝ) ∈ feasible A D :=
  ⟨fun a => ⟨le_rfl, zero_le_one⟩, by simpa [Jcost] using hD⟩

theorem exists_max (p : I → A → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ z ∈ feasible A D, ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_feasible D).exists_isMaxOn ⟨0, zero_mem_feasible hD⟩
    (continuous_prodMean p).continuousOn
  exact ⟨z, hz, fun z' hz' => hmax hz'⟩

theorem Urate_eq_of_max {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} {z : A → ℝ}
    (hz : z ∈ feasible A D) (hmax : ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z) :
    Urate p D = prodMean p z ^ (1 / (Fintype.card I : ℝ)) := by
  have hg : IsGreatest (rateValue p '' feasible A D) (rateValue p z) := by
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    exact rpow_le_rpow (prodMean_nonneg hp fun a => (hz'.1 a).1) (hmax z' hz') (by positivity)
  exact hg.csSup_eq

theorem Jcost_update (z : A → ℝ) (u : A) (t : ℝ) :
    Jcost (Function.update z u t) = Jcost z - Ient (z u) + Ient t := by
  have h1 : ∑ a ∈ univ.erase u, Ient (Function.update z u t a) =
      ∑ a ∈ univ.erase u, Ient (z a) :=
    sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
  unfold Jcost
  rw [← add_sum_erase univ _ (mem_univ u), ← add_sum_erase univ (fun a => Ient (z a)) (mem_univ u),
    h1, Function.update_self]
  ring

omit [Fintype I] in
theorem rowMean_update (p : I → A → ℝ) (z : A → ℝ) (u : A) (t : ℝ) (i : I) :
    rowMean p (Function.update z u t) i = rowMean p z i + p i u * (t - z u) := by
  have h1 : ∑ a ∈ univ.erase u, p i a * Function.update z u t a =
      ∑ a ∈ univ.erase u, p i a * z a :=
    sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]
  unfold rowMean
  rw [← add_sum_erase univ _ (mem_univ u),
    ← add_sum_erase univ (fun a => p i a * z a) (mem_univ u), h1, Function.update_self]
  ring

theorem p_eq_zero_of_notMem_supp {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {a : A}
    (ha : a ∉ supp p) (i : I) : p i a = 0 := by
  by_contra h
  exact ha (mem_supp.mpr ⟨i, lt_of_le_of_ne (hp i a) (Ne.symm h)⟩)

theorem exists_max_supp (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} (hD : 0 ≤ D) :
    ∃ z ∈ feasible A D, (∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z) ∧
      ∀ a, a ∉ supp p → z a = 0 := by
  obtain ⟨z0, hz0, hmax⟩ := exists_max p hD
  let z : A → ℝ := fun a => if a ∈ supp p then z0 a else 0
  have hrow : ∀ i, rowMean p z i = rowMean p z0 i := fun i => sum_congr rfl fun a _ => by
    by_cases ha : a ∈ supp p
    · simp [z, ha]
    · simp [z, ha, p_eq_zero_of_notMem_supp hp ha i]
  have hprod : prodMean p z = prodMean p z0 := prod_congr rfl fun i _ => hrow i
  refine ⟨z, ⟨fun a => ?_, ?_⟩, fun z' hz' => hprod ▸ hmax z' hz', fun a ha => by simp [z, ha]⟩
  · by_cases ha : a ∈ supp p
    · simpa [z, ha] using hz0.1 a
    · simp [z, ha]
  · refine le_trans (sum_le_sum fun a _ => ?_) hz0.2
    by_cases ha : a ∈ supp p
    · simp [z, ha]
    · simp [z, ha, Ient_nonneg]

omit [Fintype I] in
theorem exists_pos_feasible (p : I → A → ℝ) (hsum : ∀ i, ∑ a, p i a = 1) {D : ℝ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (fun _ : A => c) ∈ feasible A D ∧
      ∀ i, rowMean p (fun _ => c) i = c := by
  have hn : (0 : ℝ) < Fintype.card A + 1 := by positivity
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), Ient c < D / (Fintype.card A + 1) :=
    ((continuous_Ient.tendsto 0).eventually
      (gt_mem_nhds (by rw [Ient_zero]; positivity))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨c, hc1, hc2⟩ := (h1.and h2).exists
  refine ⟨c, hc2.1, hc2.2, ⟨fun _ => ⟨hc2.1.le, hc2.2.le⟩, ?_⟩, fun i => ?_⟩
  · simp only [Jcost, sum_const, card_univ, nsmul_eq_mul]
    have h3 : (Fintype.card A : ℝ) * Ient c ≤ Fintype.card A * (D / (Fintype.card A + 1)) :=
      mul_le_mul_of_nonneg_left hc1.le (by positivity)
    have h4 : (Fintype.card A : ℝ) * (D / (Fintype.card A + 1)) ≤ D := by
      rw [← mul_div_assoc, div_le_iff₀ hn]
      nlinarith
    exact h3.trans h4
  · unfold rowMean
    rw [← sum_mul, hsum, one_mul]

theorem opt_rowMean_pos {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    {D : ℝ} (hD : 0 < D) {z : A → ℝ} (hz : z ∈ feasible A D)
    (hmax : ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z) (i : I) :
    0 < rowMean p z i := by
  obtain ⟨c, hc0, -, hcf, hcm⟩ := exists_pos_feasible p hsum hD
  have h1 : 0 < prodMean p (fun _ : A => c) := prod_pos fun i _ => by rw [hcm]; exact hc0
  have h2 : 0 < prodMean p z := h1.trans_le (hmax _ hcf)
  refine lt_of_le_of_ne (rowMean_nonneg hp (fun a => (hz.1 a).1) i) fun h => ?_
  exact h2.ne' (prod_eq_zero (mem_univ i) h.symm)

theorem exists_supp_lt_one {p : I → A → ℝ} {D : ℝ} {z : A → ℝ} (hz : z ∈ feasible A D)
    (hS : D < (supp p).card * log 2) : ∃ u ∈ supp p, z u < 1 := by
  by_contra h
  push Not at h
  have h1 : ((supp p).card : ℝ) * log 2 ≤ Jcost z := by
    calc ((supp p).card : ℝ) * log 2 = ∑ a ∈ supp p, Ient (z a) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine sum_congr rfl fun a ha => ?_
          rw [le_antisymm (hz.1 a).2 (h a ha), Ient_one]
      _ ≤ Jcost z := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Ient_nonneg _
  linarith [hz.2]

theorem opt_Jcost_eq {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    {D : ℝ} (hS : D < (supp p).card * log 2) {z : A → ℝ} (hz : z ∈ feasible A D)
    (hmax : ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z)
    (hm : ∀ i, 0 < rowMean p z i) : Jcost z = D := by
  by_contra hne
  have hlt : Jcost z < D := lt_of_le_of_ne hz.2 hne
  obtain ⟨u, hu, hu1⟩ := exists_supp_lt_one hz hS
  have ev1 : ∀ᶠ t in 𝓝[>] (z u), Ient t < Ient (z u) + (D - Jcost z) :=
    ((continuous_Ient.tendsto (z u)).eventually
      (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ t in 𝓝[>] (z u), t ∈ Ioo (z u) 1 := Ioo_mem_nhdsGT hu1
  obtain ⟨t, ht1, ht2⟩ := (ev1.and ev2).exists
  have hz' : Function.update z u t ∈ feasible A D := by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a = u
      · rw [ha, Function.update_self]
        exact ⟨(hz.1 u).1.trans ht2.1.le, ht2.2.le⟩
      · rw [Function.update_of_ne ha]
        exact hz.1 a
    · rw [Jcost_update]
      linarith
  have hlt' : prodMean p z < prodMean p (Function.update z u t) := by
    obtain ⟨i0, hi0⟩ := mem_supp.mp hu
    refine prod_lt_prod₀ (fun i _ => hm i) (fun i _ => ?_) ⟨i0, mem_univ _, ?_⟩
    · rw [rowMean_update]
      linarith [mul_nonneg (hp i u) (sub_nonneg.mpr ht2.1.le)]
    · rw [rowMean_update]
      linarith [mul_pos hi0 (sub_pos.mpr ht2.1)]
  exact absurd (hmax _ hz') (not_le.mpr hlt')

theorem opt_lt_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    {D : ℝ} (hS : D < (supp p).card * log 2) {z : A → ℝ} (hz : z ∈ feasible A D)
    (hmax : ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z)
    (hm : ∀ i, 0 < rowMean p z i) (w : A) : z w < 1 := by
  by_contra hw
  have hw1 : z w = 1 := le_antisymm (hz.1 w).2 (not_lt.mp hw)
  obtain ⟨u, hu, hu1⟩ := exists_supp_lt_one hz hS
  have huw : u ≠ w := fun h => by rw [h, hw1] at hu1; exact lt_irrefl _ hu1
  have hzu0 := (hz.1 u).1
  obtain ⟨i0, hi0⟩ := mem_supp.mp hu
  have hgu : 0 < ∑ i, p i u / rowMean p z i :=
    sum_pos' (fun i _ => div_nonneg (hp i u) (hm i).le) ⟨i0, mem_univ _, div_pos hi0 (hm i0)⟩
  have hgw : 0 ≤ ∑ i, p i w / rowMean p z i :=
    sum_nonneg fun i _ => div_nonneg (hp i w) (hm i).le
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ((∑ i, p i w / rowMean p z i) + 1) /
      ∑ i, p i u / rowMean p z i := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = artanh ((1 + z u) / 2) := ⟨_, rfl⟩
  obtain ⟨ε1, hε1def⟩ : ∃ ε1 : ℝ,
      ε1 = min (min ((1 - z u) / (2 * C)) (1 - tanh (C * B))) (1 / 2) := ⟨_, rfl⟩
  have hε1 : 0 < ε1 := by
    rw [hε1def]
    exact lt_min (lt_min (div_pos (sub_pos.mpr hu1) (by positivity))
      (sub_pos.mpr (tanh_lt_one _))) (by norm_num)
  have hεa : ε1 ≤ (1 - z u) / (2 * C) := by
    rw [hε1def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε1 ≤ 1 - tanh (C * B) := by
    rw [hε1def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε1 ≤ 1 / 2 := by rw [hε1def]; exact min_le_right _ _
  have hCε : ∀ ε, ε ≤ ε1 → C * ε ≤ (1 - z u) / 2 := by
    intro ε hε
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp (hε.trans hεa)
    linarith
  let zε (ε : ℝ) : A → ℝ := Function.update (Function.update z w (1 - ε)) u (z u + C * ε)
  have hrowε : ∀ ε i, rowMean p (zε ε) i = rowMean p z i + ε * (C * p i u - p i w) := by
    intro ε i
    simp only [zε]
    rw [rowMean_update, rowMean_update, Function.update_of_ne huw, hw1]
    ring
  have hJε : ∀ ε, Jcost (zε ε) =
      Jcost z - (Ient 1 + Ient (z u)) + (Ient (1 - ε) + Ient (z u + C * ε)) := by
    intro ε
    simp only [zε]
    rw [Jcost_update, Jcost_update, Function.update_of_ne huw, hw1]
    ring
  let hfun : ℝ → ℝ := fun ε => Ient (1 - ε) + Ient (z u + C * ε)
  have hd : ∀ ε ∈ Ioo (0 : ℝ) ε1,
      HasDerivAt hfun (artanh (1 - ε) * (-1) + artanh (z u + C * ε) * (C * 1)) ε := by
    intro ε hε
    have hc := hCε ε hε.2.le
    have hpos : 0 < C * ε := mul_pos hC hε.1
    have d1 : HasDerivAt (fun ε : ℝ => Ient (1 - ε)) (artanh (1 - ε) * (-1)) ε :=
      (hasDerivAt_Ient (z := 1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩).comp ε
        ((hasDerivAt_id ε).const_sub 1)
    have d2 : HasDerivAt (fun ε : ℝ => Ient (z u + C * ε))
        (artanh (z u + C * ε) * (C * 1)) ε := by
      have inner : HasDerivAt (fun ε : ℝ => z u + C * ε) (C * 1) ε :=
        ((hasDerivAt_id' ε).const_mul C).const_add (z u)
      have outer : HasDerivAt Ient (artanh (z u + C * ε)) (z u + C * ε) :=
        hasDerivAt_Ient ⟨by linarith, by linarith⟩
      exact outer.comp ε inner
    exact d1.add d2
  have hanti : AntitoneOn hfun (Icc 0 ε1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ε1) ?_ ?_ ?_
    · exact ((continuous_Ient.comp (continuous_const.sub continuous_id)).add
        (continuous_Ient.comp (continuous_const.add
          (continuous_const.mul continuous_id)))).continuousOn
    · intro ε hε
      rw [interior_Icc] at hε
      exact (hd ε hε).differentiableAt.differentiableWithinAt
    · intro ε hε
      rw [interior_Icc] at hε
      rw [(hd ε hε).deriv]
      have hc := hCε ε hε.2.le
      have hpos : 0 < C * ε := mul_pos hC hε.1
      have b1 : artanh (z u + C * ε) ≤ B := by
        rw [hBdef]
        exact artanh_le_artanh (by linarith) (by linarith) (by linarith)
      have b2 : C * B ≤ artanh (1 - ε) := by
        rw [← artanh_tanh (C * B)]
        exact artanh_le_artanh (neg_one_lt_tanh _) (by linarith [hε.1])
          (by linarith [hε.2, hεb])
      have b3 := mul_le_mul_of_nonneg_right b1 hC.le
      linarith
  -- the objective strictly increases along the path
  let F : ℝ → ℝ := fun ε => ∑ i, log (rowMean p z i + ε * (C * p i u - p i w))
  have hF : HasDerivAt F (∑ i, (C * p i u - p i w) / rowMean p z i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (C * p i u - p i w)).const_add
      (rowMean p z i)).log (by simpa using (hm i).ne')
    convert h using 1
    rw [one_mul, zero_mul, add_zero]
  have hsumδ : ∑ i, (C * p i u - p i w) / rowMean p z i = 1 := by
    simp only [sub_div, sum_sub_distrib, mul_div_assoc, ← mul_sum]
    rw [hCdef, div_mul_cancel₀ _ hgu.ne']
    ring
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F 0 < F ε :=
    eventually_gt_of_hasDerivAt_pos hF (by rw [hsumδ]; exact one_pos)
  have evpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < rowMean p z i + ε * (C * p i u - p i w) := by
    refine (eventually_all.mpr fun i => ?_).filter_mono nhdsWithin_le_nhds
    have hc : Continuous fun ε : ℝ => rowMean p z i + ε * (C * p i u - p i w) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hm i))
  have evI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 ε1 := Ioc_mem_nhdsGT hε1
  obtain ⟨ε, ⟨hFε, hposε⟩, hεI⟩ := ((ev.and evpos).and evI).exists
  have hfeas : zε ε ∈ feasible A D := by
    refine ⟨fun a => ?_, ?_⟩
    · have hc := hCε ε hεI.2
      have hpos : 0 < C * ε := mul_pos hC hεI.1
      by_cases ha : a = u
      · simp only [zε]
        rw [ha, Function.update_self]
        exact ⟨by linarith, by linarith⟩
      · by_cases ha' : a = w
        · simp only [zε]
          rw [Function.update_of_ne ha, ha', Function.update_self]
          exact ⟨by linarith [hεI.2], by linarith [hεI.1]⟩
        · simp only [zε]
          rw [Function.update_of_ne ha, Function.update_of_ne ha']
          exact hz.1 a
    · have h := hanti (left_mem_Icc.mpr hε1.le) ⟨hεI.1.le, hεI.2⟩ hεI.1.le
      simp only [hfun, sub_zero, mul_zero, add_zero] at h
      rw [hJε]
      linarith [hz.2]
  have hgt : prodMean p z < prodMean p (zε ε) := by
    have hp1 : 0 < prodMean p z := prod_pos fun i _ => hm i
    have hp2 : 0 < prodMean p (zε ε) := prod_pos fun i _ => by rw [hrowε]; exact hposε i
    rw [← log_lt_log_iff hp1 hp2]
    unfold prodMean
    rw [log_prod fun i _ => (hm i).ne', log_prod fun i _ => by rw [hrowε]; exact (hposε i).ne']
    simp only [hrowε]
    simpa [F] using hFε
  exact absurd (hmax _ hfeas) (not_le.mpr hgt)

/-- Lagrange multiplier at an interior constrained maximizer. -/
theorem opt_multiplier [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    {D : ℝ} {z : A → ℝ} (hz : z ∈ feasible A D)
    (hmax : ∀ z' ∈ feasible A D, prodMean p z' ≤ prodMean p z)
    (hm : ∀ i, 0 < rowMean p z i) (hJ : Jcost z = D) (hlt : ∀ a, z a < 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ u, artanh (z u) = θ * ∑ i, p i u / rowMean p z i := by
  have hzI : ∀ a, z a ∈ Ioo (-1 : ℝ) 1 := fun a => ⟨by linarith [(hz.1 a).1], hlt a⟩
  let φ : (A → ℝ) → ℝ := fun y => ∑ i, log (rowMean p y i)
  let J' : (A → ℝ) →L[ℝ] ℝ := ∑ a, artanh (z a) • ContinuousLinearMap.proj a
  let φ' : (A → ℝ) →L[ℝ] ℝ :=
    ∑ i, (rowMean p z i)⁻¹ • ∑ a, p i a • ContinuousLinearMap.proj a
  have hJ' : HasStrictFDerivAt (Jcost : (A → ℝ) → ℝ) J' z := by
    refine HasStrictFDerivAt.fun_sum fun a _ => ?_
    exact (hasStrictDerivAt_Ient (hzI a)).comp_hasStrictFDerivAt z (hasStrictFDerivAt_apply (𝕜 := ℝ) a z)
  have hφ' : HasStrictFDerivAt φ φ' z := by
    refine HasStrictFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasStrictFDerivAt (fun y : A → ℝ => rowMean p y i)
        (∑ a, p i a • ContinuousLinearMap.proj a) z :=
      HasStrictFDerivAt.fun_sum fun a _ => (hasStrictFDerivAt_apply (𝕜 := ℝ) a z).const_mul (p i a)
    exact h1.log (hm i).ne'
  have hext : IsLocalExtrOn φ {y | Jcost y = Jcost z} z := by
    refine Or.inr ?_
    have e1 : ∀ᶠ y in 𝓝 z, ∀ a, y a ∈ Ioo (-1 : ℝ) 1 := eventually_all.mpr fun a =>
      ((continuous_apply a).tendsto z).eventually (Ioo_mem_nhds (hzI a).1 (hzI a).2)
    have e2 : ∀ᶠ y in 𝓝 z, ∀ i, 0 < rowMean p y i := eventually_all.mpr fun i =>
      ((continuous_rowMean p i).tendsto z).eventually (lt_mem_nhds (hm i))
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [e1, e2] with y hy1 hy2 hyJ
    have hy' : (fun a => |y a|) ∈ feasible A D := by
      refine ⟨fun a => ⟨abs_nonneg _, abs_le.mpr ⟨(hy1 a).1.le, (hy1 a).2.le⟩⟩, ?_⟩
      have : Jcost (fun a => |y a|) = Jcost y := sum_congr rfl fun a _ => Ient_abs (y a)
      rw [this, hyJ, hJ]
    have h1 := hmax _ hy'
    have h2 : ∀ i, rowMean p y i ≤ rowMean p (fun a => |y a|) i :=
      rowMean_mono hp fun a => le_abs_self _
    have h3 : ∀ i, 0 < rowMean p (fun a => |y a|) i := fun i => (hy2 i).trans_le (h2 i)
    calc φ y ≤ ∑ i, log (rowMean p (fun a => |y a|) i) :=
          sum_le_sum fun i _ => log_le_log (hy2 i) (h2 i)
      _ = log (prodMean p fun a => |y a|) := (log_prod fun i _ => (h3 i).ne').symm
      _ ≤ log (prodMean p z) := log_le_log (prod_pos fun i _ => h3 i) h1
      _ = φ z := log_prod fun i _ => (hm i).ne'
  obtain ⟨a, b, hab, h0⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hJ' hφ'
  have key : ∀ u, a * artanh (z u) + b * ∑ i, p i u / rowMean p z i = 0 := by
    intro u
    have h := congrArg (fun L : (A → ℝ) →L[ℝ] ℝ => L (Pi.single u 1)) h0
    simp [J', φ', Pi.single_apply] at h
    have e : ∑ i, p i u / rowMean p z i = ∑ i, (rowMean p z i)⁻¹ * p i u :=
      sum_congr rfl fun i _ => div_eq_inv_mul _ _
    rw [e]
    exact h
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hex : ∃ a1, 0 < p i0 a1 ∧ 0 < z a1 := by
    by_contra hcon
    push Not at hcon
    have : rowMean p z i0 ≤ 0 := sum_nonpos fun a _ => by
      rcases (hp i0 a).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (hcon a h)
    exact absurd (hm i0) (not_lt.mpr this)
  obtain ⟨a1, ha1p, ha1z⟩ := hex
  have hg1 : 0 < ∑ i, p i a1 / rowMean p z i :=
    sum_pos' (fun i _ => div_nonneg (hp i a1) (hm i).le) ⟨i0, mem_univ _, div_pos ha1p (hm i0)⟩
  have hat1 : 0 < artanh (z a1) := artanh_pos ⟨ha1z, hlt a1⟩
  have ha : a ≠ 0 := by
    intro ha
    have hb : b ≠ 0 := fun hb => hab (by rw [ha, hb]; rfl)
    have := key a1
    rw [ha, zero_mul, zero_add] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact hg1.ne' h
  have hθ : ∀ u, artanh (z u) = (-b / a) * ∑ i, p i u / rowMean p z i := by
    intro u
    have := key u
    field_simp
    linarith
  refine ⟨-b / a, ?_, hθ⟩
  have h1 := hθ a1
  by_contra hneg
  have : (-b / a) * ∑ i, p i a1 / rowMean p z i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hg1.le
  linarith

/-- Stationary data at budget `D`: the hypotheses of `stationary_budget` and
`partitionCorrelation_le_budget`, together with optimality. -/
structure Stationary (p : I → A → ℝ) (D : ℝ) (m : I → ℝ) (v : A → ℝ) (θ : ℝ) : Prop where
  θpos : 0 < θ
  mpos : ∀ i, 0 < m i
  hv : ∀ a, v a = θ * ∑ i, p i a / m i
  hrow : ∀ i, ∑ a, p i a * tanh (v a) = m i
  hD : ∑ a, (v a * tanh (v a) - log (cosh (v a))) = D
  hmax : ∀ z ∈ feasible A D, prodMean p z ≤ ∏ i, m i

theorem exists_stationary [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {D : ℝ} (hD : 0 < D) (hS : D < (supp p).card * log 2) :
    ∃ m v θ, Stationary p D m v θ := by
  obtain ⟨z, hz, hmax, -⟩ := exists_max_supp p hp hD.le
  have hm := opt_rowMean_pos hp hsum hD hz hmax
  have hJ := opt_Jcost_eq hp hS hz hmax hm
  have hlt := opt_lt_one hp hS hz hmax hm
  obtain ⟨θ, hθ, hv⟩ := opt_multiplier hp hz hmax hm hJ hlt
  have ht : ∀ a, tanh (artanh (z a)) = z a := fun a =>
    tanh_artanh ⟨by linarith [(hz.1 a).1], hlt a⟩
  refine ⟨fun i => rowMean p z i, fun a => artanh (z a), θ, hθ, hm, hv, fun i => ?_, ?_, hmax⟩
  · simp only [ht]
    rfl
  · rw [← hJ]
    exact sum_congr rfl fun a _ => by rw [← Ient_tanh, ht]

theorem Stationary.v_nonneg {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (h : Stationary p D m v θ) (a : A) : 0 ≤ v a := by
  rw [h.hv]
  exact mul_nonneg h.θpos.le (sum_nonneg fun i _ => div_nonneg (hp i a) (h.mpos i).le)

theorem Stationary.feasible {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (h : Stationary p D m v θ) : (fun a => tanh (v a)) ∈ feasible A D := by
  refine ⟨fun a => ⟨tanh_nonneg' (h.v_nonneg hp a), (tanh_lt_one _).le⟩, le_of_eq ?_⟩
  rw [← h.hD]
  exact sum_congr rfl fun a _ => Ient_tanh (v a)

theorem Stationary.prod_eq {p : I → A → ℝ} {D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (h : Stationary p D m v θ) :
    prodMean p (fun a => tanh (v a)) = ∏ i, m i :=
  prod_congr rfl fun i _ => h.hrow i

theorem Stationary.Urate_eq {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (h : Stationary p D m v θ) :
    Urate p D = (∏ i, m i) ^ (1 / (Fintype.card I : ℝ)) := by
  rw [Urate_eq_of_max hp (h.feasible hp) fun z' hz' => h.prod_eq ▸ h.hmax z' hz', h.prod_eq]

end

end SelectiveLookup

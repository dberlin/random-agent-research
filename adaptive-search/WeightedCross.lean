module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace AdaptiveSearch

open Real

/-- The one-sided exponent used at first crossings. Its second argument is
positive whenever the crossing has positive mass. -/
noncomputable def psi (s f : ℝ) : ℝ := s * log (s / f) - s + f

/-- Binary relative entropy, used with reference mean strictly between zero
and one. Lean's real logarithm gives zero summands at zero numerator. -/
noncomputable def binaryKL (q g : ℝ) : ℝ :=
  q * log (q / g) + (1 - q) * log ((1 - q) / (1 - g))

private theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using hy.le
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) hx
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, log_div hy.ne' h.ne'] at hlog
  rw [log_div h.ne' hy.ne']
  linarith only [hlog]

/-- The comparison before summing: the improvement is logarithmic in the
ratio of the common cap to the individual mean. -/
theorem psi_comparison {s a f : ℝ} (hf : 0 < f) (hfa : f ≤ a) (has : a < s) :
    psi s a + (s - a) * log (a / f) ≤ psi s f := by
  have ha := hf.trans_le hfa
  have hs := ha.trans has
  have h := sub_le_mul_log_div ha.le hf
  unfold psi
  rw [log_div hs.ne' ha.ne', log_div hs.ne' hf.ne', log_div ha.ne' hf.ne']
  rw [log_div ha.ne' hf.ne'] at h
  linarith only [h]

private theorem klTerm_tangent {x y g : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hg : 0 < g) :
    x * log y + x - g * y ≤ x * log (x / g) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using (mul_pos hg hy).le
  have hgy := mul_pos hg hy
  have ht := sub_le_mul_log_div hx hgy
  rw [log_div h.ne' hgy.ne', log_mul hg.ne' hy.ne'] at ht
  rw [log_div h.ne' hg.ne']
  linarith only [ht]

/-- Simultaneously increase the acceptance and decrease the product mean.
The actual acceptance `q` can equal one, even when the threshold `s` is one. -/
theorem binaryKL_mono {s f q g : ℝ} (hg : 0 < g) (hgf : g ≤ f) (hfs : f < s)
    (hsq : s ≤ q) (hq : q ≤ 1) : binaryKL s f ≤ binaryKL q g := by
  have hf := hg.trans_le hgf
  have hs := hf.trans hfs
  have hs1 := hsq.trans hq
  have hf1 := hfs.trans_le hs1
  have hg1 := hgf.trans_lt hf1
  rcases hs1.eq_or_lt with h | h
  · have hq1 := hq.antisymm (h ▸ hsq)
    subst s q
    simp only [binaryKL, sub_self, zero_mul, add_zero, one_mul, one_div, log_inv]
    exact neg_le_neg (log_le_log hg hgf)
  have hu := div_pos hs hf
  have hv := div_pos (sub_pos.mpr h) (sub_pos.mpr hf1)
  have hvu : (1 - s) / (1 - f) ≤ s / f :=
    ((div_le_one (sub_pos.mpr hf1)).2 (sub_le_sub_left hfs.le 1)).trans
      ((one_le_div hf).2 hfs.le)
  have h1 := klTerm_tangent (hs.trans_le hsq).le hu hg
  have h0 := klTerm_tangent (sub_nonneg.mpr hq) hv (sub_pos.mpr hg1)
  have hacc := mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr (log_le_log hv hvu))
  have hmean := mul_nonneg (sub_nonneg.mpr hgf) (sub_nonneg.mpr hvu)
  unfold binaryKL
  linarith only [h1, h0, hacc, hmean, mul_div_cancel₀ s hf.ne',
    mul_div_cancel₀ (1 - s) (sub_pos.mpr hf1).ne']

/-- `g` is the actual product mean; `f` may be just an upper bound. -/
theorem psi_le_binaryKL {s f q g : ℝ} (hg : 0 < g) (hgf : g ≤ f) (hfs : f < s)
    (hsq : s ≤ q) (hq : q ≤ 1) : psi s f ≤ binaryKL q g := by
  refine le_trans ?_ (binaryKL_mono hg hgf hfs hsq hq)
  have hf1 := hfs.trans_le (hsq.trans hq)
  have h := sub_le_mul_log_div (sub_nonneg.mpr (hsq.trans hq)) (sub_pos.mpr hf1)
  unfold psi binaryKL
  linarith only [h]

/-- The bound for one crossing, including the correction `B`. The divergence
hypothesis only applies to positive-mass events, so no logarithm of zero is
required and a zero mean bound forces a null event. -/
theorem weightedCrossing_le {s a f p C B : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hgap : C ≤ s - a) (hf : 0 ≤ f) (hfa : f ≤ a)
    (hbound : 0 < p → 0 < f ∧ psi s f ≤ C * (log (1 / p) + B)) :
    p ≤ f / a * exp (B - psi s a / C) := by
  rcases le_or_gt p 0 with hp | hp
  · exact hp.trans (mul_nonneg (div_nonneg hf ha.le) (exp_pos _).le)
  obtain ⟨hf', hψ⟩ := hbound hp
  have hlog := log_nonneg ((one_le_div hf').2 hfa)
  have h := (add_le_add_right (mul_le_mul_of_nonneg_right hgap hlog) (psi s a)).trans
    (psi_comparison hf' hfa (sub_pos.mp (hC.trans_le hgap)))
  apply (log_le_log_iff hp (mul_pos (div_pos hf' ha) (exp_pos _))).mp
  rw [log_mul (div_pos hf' ha).ne' (exp_pos _).ne', log_exp, log_div hf'.ne' ha.ne']
  rw [one_div, log_inv] at hψ
  rw [log_div ha.ne' hf'.ne'] at h
  apply le_of_mul_le_mul_left _ hC
  rw [mul_add, mul_sub C B, mul_div_cancel₀ _ hC.ne']
  linarith only [h, hψ]

/-- Sum of the event masses, stronger than the mass of their union. There is
no cardinality factor and the index type may be empty. -/
theorem weightedCrossing {ι : Type*} [Fintype ι] {s a R C B : ℝ} {f p : ι → ℝ}
    (ha : 0 < a) (hC : 0 < C) (hgap : C ≤ s - a)
    (hf : ∀ i, 0 ≤ f i) (hfa : ∀ i, f i ≤ a) (hsum : ∑ i, f i ≤ R * a)
    (hbound : ∀ i, 0 < p i → 0 < f i ∧ psi s (f i) ≤ C * (log (1 / p i) + B)) :
    ∑ i, p i ≤ R * exp (B - psi s a / C) := by
  calc
    _ ≤ ∑ i, f i / a * exp (B - psi s a / C) :=
      Finset.sum_le_sum fun i _ => weightedCrossing_le ha hC hgap (hf i) (hfa i) (hbound i)
    _ = ((∑ i, f i) / a) * exp (B - psi s a / C) := by
      rw [← Finset.sum_mul]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).2 hsum) (exp_pos _).le

section Events

variable {Ω ι : Type*}

/-- The product-law mean of a randomized test, after averaging over seeds. -/
noncomputable def testMean [Fintype Ω] (P t : Ω → ℝ) : ℝ := ∑ x, P x * t x

/-- Acceptance under the event-conditioned law, only needed for non-null events. -/
noncomputable def eventAcceptance (Q t : Ω → ℝ) (E : Finset Ω) : ℝ :=
  (∑ x ∈ E, Q x * t x) / ∑ x ∈ E, Q x

/-- Under absolute continuity a positive-mass crossing forces positive
reference mean. This also covers a slice law `Q` with smaller support. -/
theorem testMean_pos_of_crossing [Fintype Ω] {P Q t : Ω → ℝ} {E : Finset Ω} {s : ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (hac : ∀ x, 0 < Q x → 0 < P x)
    (ht : ∀ x, 0 ≤ t x) (hs : 0 < s) (hE : ∀ x ∈ E, s ≤ t x)
    (hp : 0 < ∑ x ∈ E, Q x) : 0 < testMean P t := by
  obtain ⟨x, hx, hxQ⟩ := (Finset.sum_pos_iff_of_nonneg (fun y _ => hQ y)).mp hp
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hP y) (ht y))
    ⟨x, Finset.mem_univ _, mul_pos (hac x hxQ) (hs.trans_le (hE x hx))⟩

private theorem eventAcceptance_bounds {Q t : Ω → ℝ} {E : Finset Ω} {s : ℝ}
    (hQ : ∀ x, 0 ≤ Q x) (ht : ∀ x, t x ≤ 1) (hE : ∀ x ∈ E, s ≤ t x)
    (hp : 0 < ∑ x ∈ E, Q x) : s ≤ eventAcceptance Q t E ∧ eventAcceptance Q t E ≤ 1 := by
  unfold eventAcceptance
  constructor
  · rw [le_div_iff₀ hp, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hE x hx) (hQ x)
  · rw [div_le_iff₀ hp, one_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hQ x) (ht x)

private theorem mass_biUnion_le [DecidableEq Ω] (Q : Ω → ℝ) (hQ : ∀ x, 0 ≤ Q x)
    (E : ι → Finset Ω) (I : Finset ι) :
    ∑ x ∈ I.biUnion E, Q x ≤ ∑ i ∈ I, ∑ x ∈ E i, Q x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih (∑ x ∈ E i, Q x))
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hQ x)

/-- Weighted union from the binary divergence estimate. `P` supplies test
means and `Q` measures events. Use `Q = P`, `B = 0` for product crossings,
or the absolutely continuous slice law and the transcript correction `B`.
Only non-null crossings with positive mean need a divergence estimate. -/
theorem weightedUnion [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {P Q : Ω → ℝ} {t : ι → Ω → ℝ} {E : ι → Finset Ω} {f : ι → ℝ} {s a R C B : ℝ}
    (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (hac : ∀ x, 0 < Q x → 0 < P x)
    (ht : ∀ i x, 0 ≤ t i x ∧ t i x ≤ 1) (hE : ∀ i, ∀ x ∈ E i, s ≤ t i x)
    (ha : 0 < a) (hC : 0 < C) (hgap : C ≤ s - a)
    (hmean : ∀ i, testMean P (t i) ≤ f i) (hfa : ∀ i, f i ≤ a)
    (hsum : ∑ i, f i ≤ R * a)
    (hKL : ∀ i, 0 < (∑ x ∈ E i, Q x) → 0 < testMean P (t i) →
      binaryKL (eventAcceptance Q (t i) (E i)) (testMean P (t i)) ≤
        C * (log (1 / ∑ x ∈ E i, Q x) + B)) :
    (∑ i, ∑ x ∈ E i, Q x) ≤ R * exp (B - psi s a / C) ∧
      (∑ x ∈ Finset.univ.biUnion E, Q x) ≤ R * exp (B - psi s a / C) := by
  have has := sub_pos.mp (hC.trans_le hgap)
  have hf : ∀ i, 0 ≤ f i := fun i =>
    (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (ht i x).1).trans (hmean i)
  suffices h : (∑ i, ∑ x ∈ E i, Q x) ≤ R * exp (B - psi s a / C) from
    ⟨h, (mass_biUnion_le Q hQ E Finset.univ).trans h⟩
  apply weightedCrossing ha hC hgap hf hfa hsum
  intro i hp
  have hg := testMean_pos_of_crossing hP hQ hac (fun x => (ht i x).1)
    (ha.trans has) (hE i) hp
  obtain ⟨hsq, hq⟩ := eventAcceptance_bounds hQ (fun x => (ht i x).2) (hE i) hp
  exact ⟨hg.trans_le (hmean i), (psi_le_binaryKL hg (hmean i)
    ((hfa i).trans_lt has) hsq hq).trans (hKL i hp hg)⟩

end Events

end AdaptiveSearch

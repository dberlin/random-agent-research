module

public import PachLightTail
public import PachUpperSimplex

/-! # The uncentered shift cell of Theorem 2′

The sum is in `[0,b/d]`, not a symmetric slack interval. The inner simplex and
coordinate caps therefore have different radii. Bounding each by a simplex of
exponentially smaller volume also covers cutoffs above the full radius. -/

@[expose] public section
namespace PachSelection.PlusCell

open Finset MeasureTheory WithLp Real Matrix
noncomputable section

variable {k : ℕ} {i i' : Fin (k+1)} {b L c : ℝ}

private theorem card_other (i : Fin (k+1)) : Fintype.card {j // j ≠ i} = k := by
  change Fintype.card {j : Fin (k+1) // ¬ j = i} = k
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  omega

/-- The cell on the coordinates other than `i`, written as a box cut by a slab. -/
def cell (i : Fin (k+1)) (b L : ℝ) : Set (ShiftSpace i) :=
  let a := b / ((k : ℝ) + 1)
  {z | (∀ j, z j ∈ Set.Icc (a - a * L) a) ∧ (∑ j, z j) ∈ Set.Icc 0 a}

/-- Equivalence with the `r`-coordinates of the paper, including both sum faces. -/
theorem mem_cell_iff (hb : 0 < b) (z : ShiftSpace i) :
    z ∈ cell i b L ↔ ∃ r : {j // j ≠ i} → ℝ,
      (∀ j, z j = b / ((k : ℝ) + 1) * (1 - r j)) ∧
      (∀ j, r j ∈ Set.Icc 0 L) ∧ (∑ j, r j) ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) := by
  let a := b / ((k : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have h (r : {j // j ≠ i} → ℝ) (hr : ∀ j, z j = a * (1 - r j)) :
      z ∈ cell i b L ↔ (∀ j, r j ∈ Set.Icc 0 L) ∧
        (∑ j, r j) ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) := by
    change ((∀ j, z j ∈ Set.Icc (a - a * L) a) ∧ (∑ j, z j) ∈ Set.Icc 0 a) ↔ _
    have hs : ∑ j, z j = a * ((k : ℝ) - ∑ j, r j) := by
      simp only [hr, ← mul_sum, sum_sub_distrib, sum_const, card_univ, card_other,
        nsmul_eq_mul, mul_one]
    rw [hs]
    refine and_congr (forall_congr' fun j => ?_) ?_
    · have hmul : a * r j ≤ a * L ↔ r j ≤ L := mul_le_mul_iff_right₀ ha
      rw [hr, Set.mem_Icc, Set.mem_Icc, mul_sub, mul_one,
        ← mul_nonneg_iff_of_pos_left ha, ← hmul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
    · rw [Set.mem_Icc, Set.mem_Icc, mul_nonneg_iff_of_pos_left ha,
        mul_le_iff_le_one_right ha, sub_nonneg, sub_le_comm]
      exact and_comm
  constructor
  · intro hz
    let r := fun j => 1 - z j / a
    have hr (j) : z j = a * (1 - r j) := by unfold r; field_simp; ring
    exact ⟨r, hr, (h r hr).mp hz⟩
  · rintro ⟨r, hr, hbox, hsum⟩
    exact (h r hr).mpr ⟨hbox, hsum⟩

theorem compact (i : Fin (k+1)) (b L : ℝ) : IsCompact (cell i b L) := by
  let a := b / ((k : ℝ) + 1)
  have h : IsCompact {z : ShiftSpace i | ∀ j, z j ∈ Set.Icc (a - a * L) a} := by
    let T := EuclideanSpace.equiv {j // j ≠ i} ℝ
    have hc := T.toHomeomorph.isClosedEmbedding.isCompact_preimage
      (isCompact_Icc (a := fun _ => a - a * L) (b := fun _ => a))
    refine hc.of_isClosed_subset ?_ ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_Icc.preimage (PiLp.continuous_apply _ _ j)
    · intro z hz
      exact ⟨fun j => (hz j).1, fun j => (hz j).2⟩
  have hs : Continuous (fun z : ShiftSpace i => ∑ j, z j) := by fun_prop
  exact h.inter_right (isClosed_Icc.preimage hs)

theorem convex (i : Fin (k+1)) (b L : ℝ) : Convex ℝ (cell i b L) := by
  intro x hx y hy p q hp hq hpq
  refine ⟨fun j => convex_Icc _ _ (hx.1 j) (hy.1 j) hp hq hpq, ?_⟩
  have h := convex_Icc (𝕜 := ℝ) _ _ hx.2 hy.2 hp hq hpq
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum] using h

theorem zero_mem (i : Fin (k+1)) (hb : 0 ≤ b) (hL : 1 ≤ L) : 0 ∈ cell i b L := by
  have ha : 0 ≤ b / ((k : ℝ) + 1) := by positivity
  exact ⟨fun _ => ⟨sub_nonpos.mpr (le_mul_of_one_le_right ha hL), ha⟩, by simp [ha]⟩

/-- Entry, swap-range and row-sum estimates, with the zero coordinate inserted. -/
theorem bounds (hb : 0 ≤ b) (hL : 1 ≤ L) {z : ShiftSpace i} (hz : z ∈ cell i b L) :
    (∀ j, |lightPad i z j| ≤ b * L / ((k : ℝ) + 1) ∧ lightPad i z j ≤ b / ((k : ℝ) + 1)) ∧
    (∀ j l, |lightPad i z j - lightPad i z l| ≤ b * L / ((k : ℝ) + 1)) ∧
    (∑ j, lightPad i z j) ∈ Set.Icc 0 (b / ((k : ℝ) + 1)) := by
  let a := b / ((k : ℝ) + 1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hle := le_mul_of_one_le_right ha hL
  have h (j) : lightPad i z j ∈ Set.Icc (a - a * L) a := by
    by_cases hj : j = i
    · subst j; rw [lightPad_self]; exact ⟨sub_nonpos.mpr hle, ha⟩
    · exact (lightPad_other i z ⟨j, hj⟩).symm ▸ hz.1 ⟨j, hj⟩
  rw [← div_mul_eq_mul_div, lightPad_sum]
  refine ⟨fun j => ⟨abs_le.mpr ⟨?_, (h j).2.trans hle⟩, (h j).2⟩, fun j l => ?_, hz.2⟩
  · change -(a * L) ≤ _
    linarith [(h j).1]
  · change |lightPad i z j - lightPad i z l| ≤ a * L
    exact abs_le.mpr ⟨by linarith [(h j).1, (h l).2], by linarith [(h j).2, (h l).1]⟩

section Reindex

variable (e : {j // j ≠ i'} ≃ {j // j ≠ i})

/-- Reindexing includes permutations of the `k` coordinates as the case `i' = i`. -/
theorem preimage_cell (b L : ℝ) :
    (fun z : ShiftSpace i => toLp 2 (fun j => z (e j))) ⁻¹' cell i' b L = cell i b L := by
  ext z
  simp only [Set.mem_preimage, cell, Set.mem_ofPred_eq, e.sum_comp]
  refine and_congr ⟨?_, fun h j => h (e j)⟩ Iff.rfl
  intro h j
  obtain ⟨l, rfl⟩ := e.surjective j
  exact h l

private theorem preserving : MeasurePreserving
    (fun z : ShiftSpace i => toLp 2 (fun j => z (e j))) := by
  have hr : MeasurePreserving (fun x : {j // j ≠ i} → ℝ => fun j => x (e j)) :=
    (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) e).symm
  exact (PiLp.volume_preserving_toLp _).comp (hr.comp (PiLp.volume_preserving_ofLp _))

theorem volume_eq (i i' : Fin (k+1)) (b L : ℝ) : volume (cell i b L) = volume (cell i' b L) := by
  let f := Fintype.equivOfCardEq ((card_other i').trans (card_other i).symm)
  have h := (preserving f).measure_preimage (compact i' b L).measurableSet.nullMeasurableSet
  rwa [preimage_cell] at h

/-- The actual uniform law used in `FiberChart.light` is invariant under permutations. -/
theorem preserving_cond (b L : ℝ) :
    MeasurePreserving (fun z : ShiftSpace i => toLp 2 (fun j => z (e j)))
      (ProbabilityTheory.cond volume (cell i b L)) (ProbabilityTheory.cond volume (cell i' b L)) := by
  have h := (preserving e).restrict_preimage (compact i' b L).measurableSet
  rw [preimage_cell] at h
  refine ⟨h.measurable, ?_⟩
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq, volume_eq i i']

end Reindex

/-- The compatibility trim with cutoff `c`, using the same zero padding and shift matrix
as `lightTrim`. -/
def trim (i : Fin (k+1)) (b L c : ℝ) (s : LightShifts (k+1)) : Set (ShiftSpace i) :=
  cell i b L ∩ {z | lightTrim c (lightPad i z) s}

theorem trim_update (b L c : ℝ) (s : LightShifts (k+1)) (w : ShiftSpace i) :
    trim i b L c (Function.update s i w) = trim i b L c s := by
  ext z
  exact and_congr_right fun _ => lightTrim_update s w (lightPad_self i z)

theorem trim_geometry (i : Fin (k+1)) (hb : 0 ≤ b) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (s : LightShifts (k+1)) :
    IsCompact (trim i b L c s) ∧ Convex ℝ (trim i b L c s) ∧ 0 ∈ trim i b L c s := by
  refine ⟨(compact i b L).inter_right
    (lightTrim_closed (lightPad i).continuous_of_finiteDimensional continuous_const),
    (convex i b L).inter ?_, zero_mem i hb hL, ?_⟩
  · intro x hx y hy p q hp hq hpq j
    have h := convex_Icc (𝕜 := ℝ) (-c) c (abs_le.mp (hx j)) (abs_le.mp (hy j)) hp hq hpq
    rw [map_add, map_smul, map_smul, add_vecMul, smul_vecMul, smul_vecMul]
    exact abs_le.mpr h
  · intro j; simp [hc]

private def simplex (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ r}

private theorem compact_simplex (k : ℕ) (r : ℝ) : IsCompact (simplex k r) := by
  have hn : IsClosed {x : Fin k → ℝ | ∀ j, 0 ≤ x j} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
  have hs : Continuous (fun x : Fin k → ℝ => ∑ j, x j) := by fun_prop
  refine (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := fun _ => r)).of_isClosed_subset
    (hn.inter (isClosed_le hs continuous_const)) ?_
  intro x hx
  exact ⟨hx.1, fun j => (single_le_sum (f := x) (fun l _ => hx.1 l) (mem_univ j)).trans hx.2⟩

/-- Volume after charging the inner simplex and the `k` coordinate caps separately.
A cap of height `a*t` fits inside a translated simplex of radius `k*a*exp(-t/k)`;
this comparison needs no sign condition on `k-t`. -/
theorem volume_exp (hk : 1 ≤ k) (i : Fin (k+1)) (hb : 0 ≤ b) (L : ℝ) :
    (b / ((k : ℝ) + 1)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) *
      (1 - exp (-1) - k * exp (-L)) ≤ volume.real (cell i b L) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let a := b / ((k : ℝ) + 1)
  let R := (k : ℝ) * a
  let r := fun t : ℝ => R * exp (-t / k)
  have ha : 0 ≤ a := by unfold a; positivity
  have hR : 0 ≤ R := mul_nonneg hk'.le ha
  have hr (t : ℝ) : R - a*t ≤ r t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_one_le_exp (-t / k)) hR)
    unfold R; field_simp; ring
  let U := fun t => simplex k (r t)
  have hu (t : ℝ) : volume.real (U t) = R ^ k / (k.factorial : ℝ) * exp (-t) := by
    have hrt : 0 ≤ r t := mul_nonneg hR (exp_pos _).le
    change volume.real {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ r t} = _
    rw [coeff_simplex_volume_scaled k (r t) hrt]
    unfold r
    rw [mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hk'.ne']
    ring
  let e := Fintype.equivFinOfCardEq (card_other i)
  let T := fun x : Fin k → ℝ => toLp 2 (fun j => a + -x (e j))
  let F := fun j : Fin k => (fun x : Fin k → ℝ => x - Pi.single j (a*L)) ⁻¹' U L
  have hT : MeasurePreserving T := by
    have he : MeasurePreserving (fun x : Fin k → ℝ => fun j => x (e j)) :=
      (measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure ℝ)) e).symm
    exact (PiLp.volume_preserving_toLp {j // j ≠ i}).comp
      ((measurePreserving_add_left volume (fun _ => a)).comp
        ((Measure.measurePreserving_neg volume).comp he))
  have hcover : simplex k R ⊆ (T ⁻¹' cell i b L) ∪ U 1 ∪ ⋃ j, F j := by
    intro x hx
    by_cases hinner : ∑ j, x j ≤ r 1
    · exact Or.inl (Or.inr ⟨hx.1, hinner⟩)
    by_cases hbox : ∀ j, x j ≤ a * L
    · left; left
      change T x ∈ cell i b L
      refine ⟨fun j => ?_, ?_⟩
      · change a + -x (e j) ∈ Set.Icc (a - a*L) a
        exact ⟨by linarith [hbox (e j)], by linarith [hx.1 (e j)]⟩
      · change (∑ j, (a + -x (e j))) ∈ Set.Icc 0 a
        rw [sum_add_distrib, sum_const, card_univ, card_other, nsmul_eq_mul, sum_neg_distrib,
          e.sum_comp x]
        change R + -(∑ j, x j) ∈ Set.Icc 0 a
        exact ⟨by linarith [hx.2], by linarith [hr 1]⟩
    · push Not at hbox
      obtain ⟨j, hj⟩ := hbox
      right
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change x - Pi.single j (a*L) ∈ U L
      constructor
      · intro l
        by_cases h : l = j
        · subst l; simpa using sub_nonneg.mpr hj.le
        · simpa [Pi.single_apply, h] using hx.1 l
      · simp only [Pi.sub_apply, sum_sub_distrib, Pi.single_apply, sum_ite_eq', mem_univ, ite_true]
        exact (sub_le_sub hx.2 le_rfl).trans (hr L)
  have hU (t) : IsCompact (U t) := compact_simplex _ _
  have hF : IsCompact (⋃ j, F j) := isCompact_iUnion fun j =>
    (Homeomorph.subRight (Pi.single j (a*L) : Fin k → ℝ)).isClosedEmbedding.isCompact_preimage (hU L)
  have hf (j) : volume.real (F j) = volume.real (U L) :=
    congrArg ENNReal.toReal ((measurePreserving_sub_right volume (Pi.single j (a*L))).measure_preimage
      (hU L).measurableSet.nullMeasurableSet)
  have he := hT.measure_preimage (compact i b L).measurableSet.nullMeasurableSet
  have hfin : volume (T ⁻¹' cell i b L) < ⊤ := by rw [he]; exact (compact i b L).measure_lt_top
  have hvol := measureReal_mono (μ := volume) hcover
    (measure_union_lt_top (measure_union_lt_top hfin (hU 1).measure_lt_top) hF.measure_lt_top).ne
  have hv := hvol.trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_iUnion_fintype_le F)))
  have hq : volume.real (T ⁻¹' cell i b L) = volume.real (cell i b L) := congrArg ENNReal.toReal he
  have hvR : volume.real (simplex k R) = R ^ k / (k.factorial : ℝ) :=
    coeff_simplex_volume_scaled k R hR
  simp only [hf, hq, hu, hvR, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  rw [show (b / ((k : ℝ) + 1)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) =
      R ^ k / (k.factorial : ℝ) by unfold R a; rw [mul_pow]; ring]
  linarith only [hv]

/-- The cutoff, trimming scale and displacement scale in Theorem 2′. -/
def cutoff (k : ℕ) := 4 * log ((k : ℝ) + 1)

def tau (k : ℕ) := cutoff k / k + 8 * cutoff k ^ 2 * √(log ((k : ℝ) + 1) / ((k : ℝ) + 1))

def scale (k : ℕ) := 1 / (1 + 4 * (1 + cutoff k) * tau k)

theorem parameters (hk : 1 ≤ k) : 1 ≤ cutoff k ∧ 0 ≤ tau k ∧ 0 < scale k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ cutoff k := by
    unfold cutoff
    linarith only [log_two_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ k + 1)]
  have h0 : 0 < cutoff k := zero_lt_one.trans_le hL
  have ht : 0 ≤ tau k := by unfold tau; positivity
  exact ⟨hL, ht, by unfold scale; positivity⟩

private theorem retained_fraction (hk : 1 ≤ k) :
    1 / 2 ≤ 1 - exp (-1) - k * exp (-cutoff k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let d := (k : ℝ) + 1
  have hd : 2 ≤ d := by unfold d; linarith
  have hd0 : 0 < d := by linarith
  have he : exp (-1) ≤ 3 / 8 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [exp_one_gt_d9]
  have ht : (k : ℝ) * exp (-cutoff k) ≤ 1 / 8 := by
    have heq : exp (cutoff k) = d ^ 4 := by
      change exp (4 * log d) = d ^ 4
      simpa only [Nat.cast_ofNat, exp_log hd0] using exp_nat_mul (log d) 4
    rw [Real.exp_neg, heq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have h3 : 8 ≤ d ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hd 3
    calc
      (k : ℝ) * 8 ≤ 8 * d := by unfold d; linarith
      _ ≤ d ^ 3 * d := mul_le_mul_of_nonneg_right h3 hd0.le
      _ = d ^ 4 := (pow_succ d 3).symm
  linarith

private theorem radius_power (hk : 1 ≤ k) :
    1 / exp 1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : ((k : ℝ) + 1) / k ≤ exp (1 / k) := by
    rw [add_div, div_self hk'.ne', add_comm]
    exact add_one_le_exp _
  have hpow := pow_le_pow_left₀ (by positivity) h k
  rw [← exp_nat_mul, mul_div_cancel₀ _ hk'.ne'] at hpow
  simpa only [one_div, ← inv_pow, inv_div] using one_div_le_one_div_of_le (by positivity) hpow

/-- Both numerical lower bounds in the paper hold uniformly for `k ≥ 1`. -/
theorem volume_lower (hk : 1 ≤ k) (i : Fin (k+1)) (hb : 0 ≤ b) :
    b ^ k / (2 * exp 1 * (k.factorial : ℝ)) ≤ volume.real (cell i b (cutoff k)) := by
  refine le_trans ?_ (volume_exp hk i hb (cutoff k))
  calc
    _ = (b ^ k / (k.factorial : ℝ)) * (1 / exp 1) * (1 / 2) := by ring
    _ ≤ (b ^ k / (k.factorial : ℝ)) * ((k : ℝ) / ((k : ℝ) + 1)) ^ k *
        (1 - exp (-1) - k * exp (-cutoff k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (radius_power hk) (by positivity))
        (retained_fraction hk) (by norm_num) (by positivity)
    _ = _ := by rw [div_pow, div_pow]; ring

/-- The paper's actual cells with no free scale or truncation hypotheses. -/
theorem theorem2_prime_cell (hk : 1 ≤ k) (i : Fin (k+1)) :
    let K := cell i (scale k) (cutoff k)
    IsCompact K ∧ Convex ℝ K ∧ 0 ∈ K ∧
    scale k ^ k / (2 * exp 1 * (k.factorial : ℝ)) ≤ volume.real K ∧
    IsProbabilityMeasure (ProbabilityTheory.cond volume K) := by
  obtain ⟨hL, _, hb⟩ := parameters hk
  have hv := volume_lower hk i hb.le
  have hp : 0 < volume.real (cell i (scale k) (cutoff k)) := lt_of_lt_of_le (by positivity) hv
  have hn : volume (cell i (scale k) (cutoff k)) ≠ 0 := by
    intro h
    simp [Measure.real_def, h] at hp
  exact ⟨compact _ _ _, convex _ _ _, zero_mem _ hb.le hL, hv,
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hn (compact _ _ _).measure_lt_top.ne⟩

#check theorem2_prime_cell
#check volume_exp
#check mem_cell_iff
#check bounds
#check preserving_cond
#print axioms mem_cell_iff
#print axioms compact
#print axioms convex
#print axioms zero_mem
#print axioms bounds
#print axioms preimage_cell
#print axioms volume_eq
#print axioms preserving_cond
#print axioms trim_update
#print axioms trim_geometry
#print axioms volume_exp
#print axioms parameters
#print axioms volume_lower
#print axioms theorem2_prime_cell

end
end PachSelection.PlusCell

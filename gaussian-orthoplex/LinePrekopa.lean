module

public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Pointwise

namespace GaussianOrthoplex
noncomputable section

private theorem compact_sum {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (pK : K.Nonempty) (pL : L.Nonempty) : volume K + volume L ≤ volume (K + L) := by
  obtain ⟨x, hx⟩ := hK.exists_isGreatest pK
  obtain ⟨y, hy⟩ := hL.exists_isLeast pL
  have small : (K + {y}) ∩ ({x} + L) ⊆ {x + y} := by
    rintro z ⟨⟨u, hu, v, hv, h₁⟩, ⟨w, hw, r, hr, h₂⟩⟩
    rw [mem_singleton_iff] at hv hw ⊢
    subst v w
    exact le_antisymm (h₁ ▸ add_le_add_left (hx.2 hu) y) (h₂ ▸ add_le_add_right (hy.2 hr) x)
  have cover : (K + {y}) ∪ ({x} + L) ⊆ K + L := by
    refine union_subset ?_ ?_
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, hu, v, singleton_subset_iff.mpr hy.1 hv, rfl⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, singleton_subset_iff.mpr hx.1 hu, v, hv, rfl⟩
  have h := measure_union_add_inter (μ := volume) (K + {y})
    ((isCompact_singleton (x := x)).add hL).measurableSet
  rw [measure_mono_null small (measure_singleton _), add_zero] at h
  simpa using h.symm.trans_le (measure_mono cover)

private theorem measurable_sum {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (pA : A.Nonempty) (pB : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨x, hx⟩ := pA
  obtain ⟨y, hy⟩ := pB
  rw [hA.measure_eq_iSup_isCompact volume, hB.measure_eq_iSup_isCompact volume]
  simp_rw [iSup_and']
  refine ENNReal.biSup_add_biSup_le' ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ fun K hK L hL => ?_
  have h := compact_sum (hK.2.insert x) (hL.2.insert y) (insert_nonempty x K) (insert_nonempty y L)
  refine (add_le_add (measure_mono (subset_insert x K))
    (measure_mono (subset_insert y L))).trans (h.trans (measure_mono ?_))
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact ⟨u, insert_subset hx hK.1 hu, v, insert_subset hy hL.1 hv, rfl⟩

variable {a b : ℝ} {f g h : ℝ → ℝ≥0∞}

private theorem level_sum (ha : 0 < a) (hb : 0 < b) (hf : Measurable f) (hg : Measurable g)
    (hs : ⨆ x, f x = ⨆ y, g y) (hm : ∀ x y, min (f x) (g y) ≤ h (a*x+b*y))
    (r : ℝ≥0∞) (hr : r ≠ ⨆ x, f x) :
    ENNReal.ofReal a * volume {x | r ≤ f x} + ENNReal.ofReal b * volume {y | r ≤ g y} ≤
      volume {z | r ≤ h z} := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · obtain ⟨x, hx⟩ := lt_iSup_iff.mp hr
    obtain ⟨y, hy⟩ := lt_iSup_iff.mp (hr.trans_eq hs)
    have p : {z | r ≤ f z}.Nonempty := ⟨x, hx.le⟩
    have q : {z | r ≤ g z}.Nonempty := ⟨y, hy.le⟩
    have s := measurable_sum ((measurableSet_le measurable_const hf).const_smul₀ a)
      ((measurableSet_le measurable_const hg).const_smul₀ b) p.smul_set q.smul_set
    rw [Measure.addHaar_smul_of_nonneg volume ha.le, Measure.addHaar_smul_of_nonneg volume hb.le,
      Module.finrank_self, pow_one, pow_one] at s
    refine s.trans (measure_mono ?_)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact (le_min hu hv).trans (hm u v)
  · have e : {x | r ≤ f x} = ∅ := eq_empty_of_forall_notMem fun x =>
      ((le_iSup f x).trans_lt hr).not_ge
    have e' : {y | r ≤ g y} = ∅ := eq_empty_of_forall_notMem fun y =>
      ((le_iSup g y).trans_lt (hs.symm.trans_lt hr)).not_ge
    simp [e, e']

private theorem equal_height (ha : 0 < a) (hb : 0 < b) (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hs : ⨆ x, f x = ⨆ y, g y)
    (hm : ∀ x y, min (f x) (g y) ≤ h (a*x+b*y)) :
    ENNReal.ofReal a * (∫⁻ x, f x) + ENNReal.ofReal b * (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  rw [lintegral_eq_lintegral_measure_ofReal_le volume hf.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le volume hg.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le volume hh.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (le_lintegral_add _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ne _ (⨆ x, f x).toReal] with t ht hne
  apply level_sum ha hb hf hg hs hm (ENNReal.ofReal t)
  intro e
  exact hne ((ENNReal.toReal_ofReal (le_of_lt ht)).symm.trans (congrArg ENNReal.toReal e))

private theorem weighted_mean (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (u v : ℝ≥0∞) :
    u ^ a * v ^ b ≤ ENNReal.ofReal a * u + ENNReal.ofReal b * v := by
  have e : a.toNNReal + b.toNNReal = 1 := by rw [← Real.toNNReal_add ha hb, hab, Real.toNNReal_one]
  have w := ENNReal.geom_mean_le_arith_mean2_weighted _ _ u v e
  rwa [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] at w

private theorem bounded_preKopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : ⨆ x, f x ≠ ∞) (hG : ⨆ y, g y ≠ ∞)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a*x+b*y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  let F := ⨆ x, f x
  let G := ⨆ y, g y
  by_cases f0 : F = 0
  · simp [ENNReal.iSup_eq_zero.mp f0, ENNReal.zero_rpow_of_pos ha]
  by_cases g0 : G = 0
  · simp [ENNReal.iSup_eq_zero.mp g0, ENNReal.zero_rpow_of_pos hb]
  -- Cross-multiplying by the other height makes both suprema F*G.
  let C := G ^ a * F ^ b
  have eq : ⨆ x, G * f x = ⨆ y, F * g y := by
    rw [← ENNReal.mul_iSup, ← ENNReal.mul_iSup]
    exact mul_comm G F
  have scale (u v : ℝ≥0∞) : (G*u) ^ a * (F*v) ^ b = C * (u ^ a * v ^ b) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
    exact mul_mul_mul_comm _ _ _ _
  have key := equal_height ha hb (hf.const_mul G) (hg.const_mul F) (hh.const_mul C) eq (by
    intro x y
    let r := min (G*f x) (F*g y)
    calc r = r ^ a * r ^ b := by rw [← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one]
      _ ≤ (G*f x) ^ a * (F*g y) ^ b := mul_le_mul'
        (ENNReal.rpow_le_rpow (min_le_left _ _) ha.le) (ENNReal.rpow_le_rpow (min_le_right _ _) hb.le)
      _ ≤ C * h (a*x+b*y) := by rw [scale]; exact mul_le_mul_right (hm x y) C)
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh] at key
  have C0 : C ≠ 0 := mul_ne_zero (ENNReal.rpow_pos (pos_iff_ne_zero.mpr g0) hG).ne'
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr f0) hF).ne'
  have Ct : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le hG)
    (ENNReal.rpow_ne_top_of_nonneg hb.le hF)
  rw [← ENNReal.mul_le_mul_iff_right C0 Ct, ← scale]
  exact (weighted_mean ha.le hb.le hab _ _).trans key

theorem linePrekopa (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hm : ∀ x y, f x ^ a * g y ^ b ≤ h (a*x+b*y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  have trunc {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
      (∫⁻ x, u x) = ⨆ n : ℕ, ∫⁻ x, min (u x) n := by
    rw [← lintegral_iSup (fun n => hu.min measurable_const)
      (fun _ _ he x => min_le_min_left _ (Nat.cast_le.mpr he))]
    simp [← inf_iSup_eq, ENNReal.iSup_natCast]
  rw [trunc hf, trunc hg, ENNReal.iSup_rpow_of_pos ha, ENNReal.iSup_rpow_of_pos hb, ENNReal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n => bounded_preKopa ha hb hab (hf.min measurable_const) (hg.min measurable_const)
    hh (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (iSup_le fun _ => min_le_right _ _))
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun _ => min_le_right _ _)) ?_
  intro x y
  exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha.le)
    (ENNReal.rpow_le_rpow (min_le_left _ _) hb.le)).trans (hm x y)

end
end GaussianOrthoplex

module

public import Mathlib

@[expose] public section
open Set Filter Topology

namespace GaussianOrthoplex

/-- A minimum over a right interval suffices; no derivative of the optimizer is used. -/
theorem pressure_lower_of_ratio_min {F q : ℝ → ℝ} {d : ℕ} {t T S φ : ℝ}
    (ht : 0 < t) (hT : t < T) (hF : ∀ x, 0 < x → 0 < F x) (hq : ∀ x, 0 < x → 0 < q x)
    (hF' : HasDerivAt F (F t * S) t) (hq' : HasDerivAt q (2 * φ) t)
    (hmin : ∀ x ∈ Ioc t T, F t / q t ^ d ≤ F x / q x ^ d) :
    2 * d * φ / q t ≤ S := by
  let g (x : ℝ) := Real.log (F x) - d * Real.log (q x)
  have hd : HasDerivAt g (F t * S / F t - d * (2 * φ / q t)) t :=
    (hF'.log (hF t ht).ne').sub ((hq'.log (hq t ht).ne').const_mul (d : ℝ))
  have hlog (x : ℝ) (hx : 0 < x) : Real.log (F x / q x ^ d) = g x := by
    rw [Real.log_div (hF x hx).ne' (pow_ne_zero d (hq x hx).ne'), Real.log_pow]
  have hnn : 0 ≤ F t * S / F t - d * (2 * φ / q t) := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2 ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with x hx
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hx.1.le)
    rw [← hlog t ht, ← hlog x (ht.trans hx.1)]
    exact Real.log_le_log (div_pos (hF t ht) (pow_pos (hq t ht) d)) (hmin x hx)
  rw [mul_div_cancel_left₀ S (hF t ht).ne'] at hnn
  calc
    2 * d * φ / q t = d * (2 * φ / q t) := by ring
    _ ≤ S := sub_nonneg.mp hnn

variable {α : Type*} {U : Set α} {F : α → ℝ → ℝ}
  {q φ : ℝ → ℝ} {d : ℕ} {P : α → Prop}

private theorem joint_min_rigidity
    (hF : ∀ u ∈ U, ∀ x, 0 < x → 0 < F u x) (hq : ∀ x, 0 < x → 0 < q x)
    (hq' : ∀ x, 0 < x → HasDerivAt q (2 * φ x) x)
    (hcrit : ∀ u ∈ U, ∀ x, 0 < x → IsMinOn (fun v => F v x) U u →
      ∃ S, HasDerivAt (F u) (F u x * S) x ∧ (2 * d * φ x / q x ≤ S → P u))
    {u : α} {t T : ℝ} (hu : u ∈ U) (ht : 0 < t) (hT : t < T)
    (hmin : ∀ v ∈ U, ∀ x ∈ Icc t T, F u t / q t ^ d ≤ F v x / q x ^ d) : P u := by
  have hm : IsMinOn (fun v => F v t) U u := by
    refine isMinOn_iff.mpr fun v hv => ?_
    exact (div_le_div_iff_of_pos_right (pow_pos (hq t ht) d)).mp (hmin v hv t ⟨le_rfl, hT.le⟩)
  obtain ⟨S, hder, he⟩ := hcrit u hu t ht hm
  exact he (pressure_lower_of_ratio_min ht hT (hF u hu) hq hder (hq' t ht)
    (fun x hx => hmin u hu x ⟨hx.1.le, hx.2⟩))

/-- A uniform lower tail and rigidity at the reverse pressure threshold suffice
for a global sharp comparison, including all equality cases. -/
theorem compact_ratio_comparison [TopologicalSpace α]
    (hU : IsCompact U)
    (hc : ContinuousOn (fun z : α × ℝ => F z.1 z.2) (U ×ˢ Ioi 0))
    (hF : ∀ u ∈ U, ∀ x, 0 < x → 0 < F u x) (hq : ∀ x, 0 < x → 0 < q x)
    (hq1 : ∀ x, 0 < x → q x ≤ 1) (hq' : ∀ x, 0 < x → HasDerivAt q (2 * φ x) x)
    (htail : ∀ a : ℝ, a < 1 → ∀ᶠ T in atTop, ∀ u ∈ U, a < F u T)
    (hcrit : ∀ u ∈ U, ∀ x, 0 < x → IsMinOn (fun v => F v x) U u →
      ∃ S, HasDerivAt (F u) (F u x * S) x ∧ (2 * d * φ x / q x ≤ S → P u))
    (hexact : ∀ u ∈ U, P u → ∀ x, 0 < x → F u x = q x ^ d) :
    ∀ u ∈ U, ∀ x, 0 < x → q x ^ d ≤ F u x ∧ (F u x = q x ^ d ↔ P u) := by
  let R (z : α × ℝ) := F z.1 z.2 / q z.2 ^ d
  have hR : ContinuousOn R (U ×ˢ Ioi 0) := by
    have hqcont : ContinuousOn (fun z : α × ℝ => q z.2) (U ×ˢ Ioi 0) :=
      fun z hz => ((hq' z.2 hz.2).continuousAt.comp continuousAt_snd).continuousWithinAt
    exact hc.div (hqcont.pow d) fun z hz => pow_ne_zero _ (hq z.2 hz.2).ne'
  have hall (u : α) (hu : u ∈ U) (x : ℝ) (hx : 0 < x) : 1 ≤ R (u, x) := by
    by_contra! hbad
    obtain ⟨T, hxT, htailT⟩ := ((eventually_gt_atTop x).and (htail _ hbad)).exists
    have hsub : U ×ˢ Icc x T ⊆ U ×ˢ Ioi (0 : ℝ) := fun z hz => ⟨hz.1, hx.trans_le hz.2.1⟩
    obtain ⟨⟨v, t⟩, ⟨hv, hxt, htT⟩, hm⟩ := (hU.prod isCompact_Icc).exists_isMinOn
      ⟨(u, x), hu, le_rfl, hxT.le⟩ (hR.mono hsub)
    have hsmall : R (v, t) ≤ R (u, x) := isMinOn_iff.mp hm (u, x) ⟨hu, le_rfl, hxT.le⟩
    have ht : 0 < t := hx.trans_le hxt
    have hlt : t < T := by
      refine lt_of_le_of_ne htT ?_
      intro heq
      subst t
      have hle : F v T ≤ R (v, T) := by
        exact le_div_self (hF v hv T ht).le (pow_pos (hq T ht) d)
          (pow_le_one₀ (hq T ht).le (hq1 T ht))
      exact (htailT v hv).not_ge (hle.trans hsmall)
    have hp := joint_min_rigidity hF hq hq' hcrit hv ht hlt
      (fun w hw y hy => isMinOn_iff.mp hm (w, y) ⟨hw, hxt.trans hy.1, hy.2⟩)
    have hone : R (v, t) = 1 := by
      change F v t / q t ^ d = 1
      rw [hexact v hv hp t ht, div_self (pow_ne_zero _ (hq t ht).ne')]
    exact hbad.not_ge (hone.ge.trans hsmall)
  intro u hu x hx
  refine ⟨(one_le_div (pow_pos (hq x hx) d)).mp (hall u hu x hx), ?_, fun hp => hexact u hu hp x hx⟩
  intro heq
  refine joint_min_rigidity hF hq hq' hcrit hu hx (lt_add_one x) fun v hv y hy => ?_
  rw [heq, div_self (pow_ne_zero _ (hq x hx).ne')]
  exact hall v hv y (hx.trans_le hy.1)

end GaussianOrthoplex

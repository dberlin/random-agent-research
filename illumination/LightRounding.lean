module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Two-row rounding in a box. No compactness or linear programming is needed. -/

@[expose] public section

namespace Illumination

open Finset Function

variable {d : ℕ}

/-- The row with coefficients `c` and subtracted offset `α`. -/
noncomputable def affineRow (c : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i, c i * x i) - α

/-- A box corner agreeing with every fixed coordinate of the minimal face of `x`. -/
def CornerOnFace (x σ : Fin d → ℝ) : Prop :=
  (∀ i, |σ i| = 1) ∧ ∀ i, |x i| = 1 → σ i = x i

theorem affineRow_update (c : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    affineRow c α (update x i s) = affineRow c α x + c i * (s - x i) := by
  unfold affineRow
  have h : ∑ k, (c k * update x i s k - c k * x k) = c i * (s - x i) := by
    rw [sum_eq_single i, update_self, mul_sub]
    · intro k _ hk
      rw [update_of_ne hk, sub_self]
    · simp
  rw [sum_sub_distrib] at h
  linarith

private theorem ray_exit {x u : ℝ} (hx : |x| < 1) (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ |x + t * u| = 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → |x + s * u| ≤ 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  rcases lt_or_gt_of_ne hu with h | h
  · let t := (-1 - x) / u
    have ht : t * u = -1 - x := div_mul_cancel₀ _ hu
    refine ⟨t, div_pos_of_neg_of_neg (sub_neg.mpr hl) h, ?_, fun s hs hst => ?_⟩
    · rw [ht, add_sub_cancel, abs_neg, abs_one]
    · exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonpos_right hst h.le],
        by linarith [mul_nonpos_of_nonneg_of_nonpos hs h.le]⟩
  · let t := (1 - x) / u
    have ht : t * u = 1 - x := div_mul_cancel₀ _ hu
    refine ⟨t, div_pos (sub_pos.mpr hr) h, ?_, fun s hs hst => ?_⟩
    · rw [ht, add_sub_cancel, abs_one]
    · exact abs_le.mpr ⟨by linarith [mul_nonneg hs h.le],
        by linarith [mul_le_mul_of_nonneg_right hst h.le]⟩

private theorem square_exit {x y u v : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ |x + t * u| ≤ 1 ∧ |y + t * v| ≤ 1 ∧
      (|x + t * u| = 1 ∨ |y + t * v| = 1) := by
  by_cases hu : u = 0
  · obtain ⟨t, ht, he, _⟩ := ray_exit hy (h.resolve_left (not_not.mpr hu))
    exact ⟨t, ht, by simpa [hu] using hx.le, he.le, Or.inr he⟩
  obtain ⟨s, hs, he, hxs⟩ := ray_exit hx hu
  by_cases hv : v = 0
  · exact ⟨s, hs, he.le, by simpa [hv] using hy.le, Or.inl he⟩
  obtain ⟨t, ht, hf, hyt⟩ := ray_exit hy hv
  rcases le_total s t with hst | hts
  · exact ⟨s, hs, he.le, hyt s hs.le hst, Or.inl he⟩
  · exact ⟨t, ht, hxs t ht.le hts, hf.le, Or.inr hf⟩

private theorem feasible_direction (a b p q : ℝ) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 ∧ 0 ≤ p * u + q * v := by
  have h : ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0 := by
    by_cases ha : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
    exact ⟨b, -a, Or.inr (neg_ne_zero.mpr ha), by ring⟩
  obtain ⟨u, v, huv, hz⟩ := h
  rcases le_total 0 (p * u + q * v) with hpos | hneg
  · exact ⟨u, v, huv, hz, hpos⟩
  · exact ⟨-u, -v, by simpa using huv, by linarith, by linarith⟩

private noncomputable def freeCoords (x : Fin d → ℝ) : Finset (Fin d) :=
  univ.filter fun i => |x i| < 1

private theorem mem_freeCoords (x : Fin d → ℝ) (i : Fin d) :
    i ∈ freeCoords x ↔ |x i| < 1 := by simp [freeCoords]

/-- Keep the first row constant and the second nondecreasing until at most one
coordinate is free. The two rows need not have bounded coefficients here. -/
theorem round_to_edge (c b : Fin d → ℝ) (α β : ℝ) (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    ∃ y : Fin d → ℝ, (∀ i, |y i| ≤ 1) ∧ (∀ i, |x i| = 1 → y i = x i) ∧
      affineRow c α y = affineRow c α x ∧ affineRow b β x ≤ affineRow b β y ∧
      ∀ i j, |y i| < 1 → |y j| < 1 → i = j := by
  let S := {y : Fin d → ℝ | (∀ i, |y i| ≤ 1) ∧ (∀ i, |x i| = 1 → y i = x i) ∧
    affineRow c α y = affineRow c α x ∧ affineRow b β x ≤ affineRow b β y}
  have hS : x ∈ S := ⟨hx, fun _ _ => rfl, rfl, le_rfl⟩
  obtain ⟨y, ⟨hy, hfix, hc, hb⟩, hmin⟩ :=
    (measure fun z : Fin d → ℝ => (freeCoords z).card).wf.has_min S ⟨x, hS⟩
  refine ⟨y, hy, hfix, hc, hb, ?_⟩
  intro i j hi hj
  by_contra hij
  obtain ⟨u, v, huv, hzero, hpos⟩ := feasible_direction (c i) (c j) (b i) (b j)
  obtain ⟨t, ht, hti, htj, hit⟩ := square_exit hi hj huv
  let z := update (update y i (y i + t * u)) j (y j + t * v)
  have zi : z i = y i + t * u := by simp [z, hij]
  have zj : z j = y j + t * v := by simp [z]
  have unchanged (k) (hki : k ≠ i) (hkj : k ≠ j) : z k = y k := by simp [z, hki, hkj]
  have fixed (k) (hk : |y k| = 1) : z k = y k := by
    apply unchanged
    · rintro rfl
      exact hi.ne hk
    · rintro rfl
      exact hj.ne hk
  have hrow (a : Fin d → ℝ) (γ : ℝ) : affineRow a γ z = affineRow a γ y +
      t * (a i * u + a j * v) := by
    unfold z
    rw [affineRow_update, affineRow_update, update_of_ne (Ne.symm hij)]
    ring
  have hz : z ∈ S := by
    refine ⟨?_, fun k hk => (fixed k (by rw [hfix k hk, hk])).trans (hfix k hk), ?_, ?_⟩
    · intro k
      by_cases hki : k = i
      · rw [hki, zi]; exact hti
      by_cases hkj : k = j
      · rw [hkj, zj]; exact htj
      rw [unchanged k hki hkj]
      exact hy k
    · rw [hrow, hzero, mul_zero, add_zero, hc]
    · rw [hrow]
      exact hb.trans (le_add_of_nonneg_right (mul_nonneg ht.le hpos))
  have sub : freeCoords z ⊆ freeCoords y := by
    intro k hk
    rw [mem_freeCoords] at hk ⊢
    exact (hy k).lt_of_ne fun he => hk.ne ((congrArg abs (fixed k he)).trans he)
  apply hmin z hz
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  rcases hit with h | h
  · exact ⟨i, (mem_freeCoords y i).mpr hi, by rw [mem_freeCoords, zi, h]; exact lt_irrefl _⟩
  · exact ⟨j, (mem_freeCoords y j).mpr hj, by rw [mem_freeCoords, zj, h]; exact lt_irrefl _⟩

/-- If neither endpoint is strictly good, both rows are tight at the midpoint,
with opposite unit slopes. -/
private theorem endpoint_obstruction {z A B a b : ℝ}
    (hz : |z| < 1) (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hp : ¬(0 < A + a * (1 - z) ∧ 0 < B + b * (1 - z)))
    (hm : ¬(0 < A + a * (-1 - z) ∧ 0 < B + b * (-1 - z))) :
    z = 0 ∧ A = 1 ∧ B = 1 ∧ |a| = 1 ∧ b = -a := by
  obtain ⟨hal, har⟩ := abs_le.mp ha
  obtain ⟨hbl, hbr⟩ := abs_le.mp hb
  obtain ⟨hl, hr⟩ := abs_lt.mp hz
  have hz0 : z = 0 := by
    rcases lt_trichotomy z 0 with hn | he | hpz
    · have hs := sub_nonpos.mpr hl.le
      exact (hm ⟨by linarith [mul_le_mul_of_nonpos_right har hs],
        by linarith [mul_le_mul_of_nonpos_right hbr hs]⟩).elim
    · exact he
    · have hs := sub_nonneg.mpr hr.le
      exact (hp ⟨by linarith [mul_le_mul_of_nonneg_right hal hs],
        by linarith [mul_le_mul_of_nonneg_right hbl hs]⟩).elim
  subst z
  simp only [sub_zero, mul_neg, mul_one, not_and_or, not_lt] at hp hm
  rw [abs_eq zero_le_one]
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · linarith
  · exact ⟨rfl, by linarith, by linarith, Or.inr (by linarith), by linarith⟩
  · exact ⟨rfl, by linarith, by linarith, Or.inl (by linarith), by linarith⟩
  · linarith

/-- Two-row rounding on the minimal box face of `x`. The exceptional edge is
oriented so the first row is two at `σ` and zero at `τ`. The exception already
forces equality in both initial bounds, not just at the edge midpoint. -/
theorem two_row_rounding (c b : Fin d → ℝ) (α β : ℝ) (x : Fin d → ℝ)
    (hc : ∀ i, |c i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (hx : ∀ i, |x i| ≤ 1)
    (hC : 1 ≤ affineRow c α x) (hB : 1 ≤ affineRow b β x) :
    (∃ σ, CornerOnFace x σ ∧ 0 < affineRow c α σ ∧ 0 < affineRow b β σ) ∨
    (affineRow c α x = 1 ∧ affineRow b β x = 1 ∧
      ∃ (i : Fin d) (σ τ : Fin d → ℝ), |x i| < 1 ∧
        CornerOnFace x σ ∧ CornerOnFace x τ ∧
        τ i = -σ i ∧ (∀ j, j ≠ i → τ j = σ j) ∧
        affineRow c α σ = 2 ∧ affineRow b β σ = 0 ∧
        affineRow c α τ = 0 ∧ affineRow b β τ = 2 ∧
        c i * σ i = 1 ∧ b i * σ i = -1) := by
  obtain ⟨y, hy, hfix, hcy, hby, hfree⟩ := round_to_edge c b α β x hx
  have hCy := hC.trans hcy.ge
  have hBy := hB.trans hby
  by_cases h : ∃ i, |y i| < 1
  case neg =>
    exact Or.inl ⟨y, ⟨fun i => (hy i).eq_of_not_lt fun hi => h ⟨i, hi⟩, hfix⟩,
      zero_lt_one.trans_le hCy, zero_lt_one.trans_le hBy⟩
  obtain ⟨i, hi⟩ := h
  have hxi : |x i| < 1 := (hx i).lt_of_ne fun he =>
    hi.ne ((congrArg abs (hfix i he)).trans he)
  have corner (s : ℝ) (hs : |s| = 1) : CornerOnFace x (update y i s) := by
    constructor
    · intro j
      by_cases hj : j = i
      · rw [hj, update_self, hs]
      rw [update_of_ne hj]
      exact (hy j).eq_of_not_lt fun hlt => hj (hfree j i hlt hi)
    · intro j hj
      have hji : j ≠ i := by rintro rfl; exact hxi.ne hj
      rw [update_of_ne hji, hfix j hj]
  refine or_iff_not_imp_left.mpr fun hbad => ?_
  have fails (s : ℝ) (hs : |s| = 1) :
      ¬(0 < affineRow c α y + c i * (s - y i) ∧
        0 < affineRow b β y + b i * (s - y i)) := by
    rw [← affineRow_update, ← affineRow_update]
    exact fun hgood => hbad ⟨_, corner s hs, hgood⟩
  obtain ⟨hz, hA, hD, ha, hba⟩ := endpoint_obstruction hi hCy hBy (hc i) (hb i)
    (fails 1 abs_one) (fails (-1) (by rw [abs_neg, abs_one]))
  have hsq : c i * c i = 1 := by
    rcases eq_or_eq_neg_of_abs_eq ha with he | he <;> simp [he]
  refine ⟨hcy.symm.trans hA, le_antisymm (hby.trans hD.le) hB, i,
    update y i (c i), update y i (-c i), hxi, corner _ ha, corner _ (by rw [abs_neg, ha]),
    by simp, fun j hj => by simp [hj], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [affineRow_update, update_self, hz, sub_zero, hA, hD, hba, mul_neg,
      neg_mul, hsq] <;> linarith

end Illumination

module

public import HullSupport

@[expose] public section

/-! Exact angular covering radii of the regular simplex and the cross-polytope. -/

namespace SphericalCovering

open scoped RealInnerProductSpace
open InnerProductGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A lower bound for the support in every unit direction and a direction
attaining the bound determine the exact covering radius. -/
theorem unitCapCover_iff_of_sharp_support {v : ι → E} {c : ℝ}
    (hv : ∀ i, ‖v i‖ = 1)
    (hl : ∀ u : E, ‖u‖ = 1 → ∃ i, c ≤ ⟪u, v i⟫)
    (hu : ∃ u : E, ‖u‖ = 1 ∧ ∀ i, ⟪u, v i⟫ ≤ c) (r : ℝ) :
    UnitCapCover v r ↔ Real.arccos c ≤ r := by
  have ha (u : E) (h : ‖u‖ = 1) (i : ι) :
      Real.arccos ⟪u, v i⟫ = angle u (v i) := by
    have hc := cos_angle u (v i)
    rw [h, hv, one_mul, div_one] at hc
    rw [← hc, Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]
  constructor
  · intro hc
    obtain ⟨u, h, hb⟩ := hu
    obtain ⟨i, hi⟩ := hc.2 u (Metric.mem_sphere.mpr (by rw [dist_zero_right, h]))
    exact (Real.arccos_le_arccos (hb i)).trans ((ha u h i).le.trans hi)
  · intro hr
    refine ⟨hv, fun u h => ?_⟩
    rw [Metric.mem_sphere, dist_zero_right] at h
    obtain ⟨i, hi⟩ := hl u h
    exact ⟨i, (ha u h i).ge.trans ((Real.arccos_le_arccos hi).trans hr)⟩

private theorem eq_of_spanning_inner {b : ι → E} (hb : Submodule.span ℝ (Set.range b) = ⊤)
    {x y : E} (h : ∀ i, ⟪x, b i⟫ = ⟪y, b i⟫) : x = y := by
  have hm : x - y ∈ Submodule.span ℝ (Set.range b) := by rw [hb]; trivial
  have aux (w : E) (hw : w ∈ Submodule.span ℝ (Set.range b)) : ⟪x - y, w⟫ = 0 := by
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rw [inner_sub_left, h, sub_self]
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  have hzero := aux _ hm
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
  exact sub_eq_zero.mp hzero

variable {n : ℕ}

/-- Gram data of `n+1` regular simplex sites on the unit sphere in dimension `n`. -/
def SimplexGram (v : Fin (n + 1) → E) : Prop :=
  ∀ i j, ⟪v i, v j⟫ = if i = j then 1 else -(n : ℝ)⁻¹

namespace SimplexGram

variable {v : Fin (n + 1) → E}

theorem unit (hg : SimplexGram v) (i : Fin (n + 1)) : ‖v i‖ = 1 := by
  have h := hg i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  exact (Real.sqrt_sq (norm_nonneg (v i))).symm.trans (by rw [h, Real.sqrt_one])

private theorem entry (hg : SimplexGram v) (i j : Fin (n + 1)) :
    ⟪v i, v j⟫ = (if i = j then 1 + (n : ℝ)⁻¹ else 0) - (n : ℝ)⁻¹ := by
  rw [hg]; split <;> ring

/-- Deleting a site leaves a basis: test a relation against the omitted
site first, then against each of the remaining sites. -/
theorem span (hg : SimplexGram v) (hn : 0 < n) (hd : Module.finrank ℝ E = n) :
    Submodule.span ℝ (Set.range (fun i : Fin n => v i.succ)) = ⊤ := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hli : LinearIndependent ℝ (fun i : Fin n => v i.succ) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    have hzero := congrArg (fun z : E => ⟪z, v 0⟫) ha
    have h0 (j : Fin n) : ⟪v j.succ, v 0⟫ = -(n : ℝ)⁻¹ := by
      rw [hg, ite_eq_right (Fin.succ_ne_zero j)]
    simp only [sum_inner, real_inner_smul_left, h0,
      ← Finset.sum_mul, inner_zero_left] at hzero
    have hsum := (mul_eq_zero.mp hzero).resolve_right (neg_ne_zero.mpr (inv_ne_zero hp.ne'))
    have hi := congrArg (fun z : E => ⟪z, v i.succ⟫) ha
    simp only [sum_inner, real_inner_smul_left, hg.entry, Fin.succ_inj, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero, inner_zero_left,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    exact (mul_eq_zero.mp hi).resolve_right (by positivity)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hli.span_eq_top_of_card_eq_finrank (by rw [hd, Fintype.card_fin])

/-- The simplex coordinates of a unit vector are centered and have fixed
second moment. -/
theorem moments (hg : SimplexGram v) (hn : 0 < n) (hd : Module.finrank ℝ E = n)
    {u : E} (hu : ‖u‖ = 1) :
    (∑ i, ⟪u, v i⟫) = 0 ∧ (∑ i, ⟪u, v i⟫ ^ 2) = 1 + (n : ℝ)⁻¹ := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz : ∑ i, v i = 0 := by
    apply eq_of_spanning_inner (hg.span hn hd)
    intro j
    simp only [sum_inner, hg.entry, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, inner_zero_left]
    field_simp
    ring
  have hsum : (∑ i, ⟪u, v i⟫) = 0 := by rw [← inner_sum, hz, inner_zero_right]
  have hframe : ∑ i, ⟪u, v i⟫ • v i = (1 + (n : ℝ)⁻¹) • u := by
    apply eq_of_spanning_inner (hg.span hn hd)
    intro j
    simp only [sum_inner, real_inner_smul_left, hg.entry, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, zero_mul, sub_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact mul_comm _ _
  refine ⟨hsum, ?_⟩
  have h := congrArg (fun z : E => ⟪u, z⟫) hframe
  simpa only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
    mul_one, sq] using h

/-- Bounding each coordinate by the maximum after shifting by one gives
the sharp threshold `1/n`. A vertex antipode realizes it. -/
theorem cover_iff (hg : SimplexGram v) (hn : 0 < n) (hd : Module.finrank ℝ E = n) (r : ℝ) :
    UnitCapCover v r ↔ Real.arccos ((n : ℝ)⁻¹) ≤ r := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  refine unitCapCover_iff_of_sharp_support hg.unit ?_ ?_ r
  · intro u hu
    obtain ⟨hs, hq⟩ := hg.moments hn hd hu
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => ⟪u, v j⟫) Finset.univ_nonempty
    have hle (j : Fin (n + 1)) (_ : j ∈ Finset.univ) :
        ⟪u, v j⟫ ^ 2 + ⟪u, v j⟫ ≤ ⟪u, v i⟫ * (⟪u, v j⟫ + 1) := by
      have h := norm_inner_le_norm (𝕜 := ℝ) u (v j)
      rw [Real.norm_eq_abs, hu, hg.unit, one_mul] at h
      have hj : 0 ≤ ⟪u, v j⟫ + 1 := by linarith [(abs_le.mp h).1]
      nlinarith only [mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) hj]
    have h := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib, hs, hq, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib,
      hs, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one] at h
    refine ⟨i, (mul_le_mul_iff_left₀ (show 0 < (n : ℝ) + 1 by positivity)).mp ?_⟩
    rwa [mul_add ((n : ℝ)⁻¹), inv_mul_cancel₀ hp.ne', mul_one]
  · refine ⟨-v 0, by rw [norm_neg, hg.unit], fun i => ?_⟩
    rw [inner_neg_left, hg]
    split
    · linarith [inv_pos.mpr hp]
    · rw [neg_neg]

theorem cover (hg : SimplexGram v) (hn : 0 < n) (hd : Module.finrank ℝ E = n) :
    UnitCapCover v (Real.arccos ((n : ℝ)⁻¹)) := (hg.cover_iff hn hd _).mpr le_rfl

end SimplexGram

/-- Gram data of `n` orthogonal pairs, with `Bool` indexing the two signs. -/
def CrossPolytopeGram (v : Fin n × Bool → E) : Prop :=
  ∀ i j : Fin n × Bool, ⟪v i, v j⟫ =
    if i.1 = j.1 then (if i.2 = j.2 then 1 else -1) else 0

namespace CrossPolytopeGram

variable {v : Fin n × Bool → E}

theorem unit (hg : CrossPolytopeGram v) (i : Fin n × Bool) : ‖v i‖ = 1 := by
  have h := hg i i
  rw [ite_eq_left rfl, ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
  exact (Real.sqrt_sq (norm_nonneg (v i))).symm.trans (by rw [h, Real.sqrt_one])

theorem antipodes (hg : CrossPolytopeGram v) (i : Fin n) :
    v (i, true) = -v (i, false) := by
  have h : ‖v (i, true) + v (i, false)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hg.unit, hg.unit, hg]
    norm_num
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem orthonormal (hg : CrossPolytopeGram v) :
    Orthonormal ℝ (fun i : Fin n => v (i, false)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [hg]
  simp

/-- A unit vector has a coordinate of absolute value at least `1/√n`.
The unit vector pointing along the sum of the positive sites attains the
threshold in every positive coordinate. -/
theorem cover_iff (hg : CrossPolytopeGram v) (hn : 0 < n)
    (hd : Module.finrank ℝ E = n) (r : ℝ) :
    UnitCapCover v r ↔ Real.arccos (Real.sqrt n)⁻¹ ≤ r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hp
  let b : Fin n → E := fun i => v (i, false)
  have ho : Orthonormal ℝ b := hg.orthonormal
  have hb := orthonormal_iff_ite.mp ho
  have hspan := ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [hd, Fintype.card_fin])
  refine unitCapCover_iff_of_sharp_support hg.unit ?_ ?_ r
  · intro u hu
    have hexp : ∑ i, ⟪u, b i⟫ • b i = u := by
      apply eq_of_spanning_inner hspan
      intro j
      simp only [sum_inner, real_inner_smul_left, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hnorm : ∑ i, ⟪u, b i⟫ ^ 2 = 1 := by
      have h := congrArg (fun z : E => ⟪u, z⟫) hexp
      simpa only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
        sq, mul_one] using h
    have hex : ∃ i, (Real.sqrt n)⁻¹ ≤ |⟪u, b i⟫| := by
      by_contra hno
      have hlt (i : Fin n) (_ : i ∈ Finset.univ) :
          ⟪u, b i⟫ ^ 2 < ((Real.sqrt n)⁻¹) ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ (lt_of_not_ge fun h => hno ⟨i, h⟩) (abs_nonneg _) (by decide)
      have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
      rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne'] at h
      exact lt_irrefl _ h
    obtain ⟨i, hi⟩ := hex
    rcases le_total 0 ⟪u, b i⟫ with h | h
    · rw [abs_of_nonneg h] at hi
      exact ⟨(i, false), hi⟩
    · rw [abs_of_nonpos h] at hi
      exact ⟨(i, true), by rw [hg.antipodes, inner_neg_right]; exact hi⟩
  · let z := ∑ i, b i
    have hz (i : Fin n) : ⟪z, b i⟫ = 1 := by
      simp only [z, sum_inner, hb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hnz : ‖z‖ = Real.sqrt n := by
      have h : ⟪z, z⟫ = (n : ℝ) := by
        change ⟪z, ∑ i, b i⟫ = _
        rw [inner_sum]
        simp [hz]
      rw [real_inner_self_eq_norm_sq] at h
      exact (Real.sqrt_sq (norm_nonneg z)).symm.trans (congrArg Real.sqrt h)
    refine ⟨(Real.sqrt n)⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), hnz, inv_mul_cancel₀ hs.ne']
    · rintro ⟨i, _ | _⟩
      · change ⟪_, b i⟫ ≤ _
        rw [real_inner_smul_left, hz, mul_one]
      · rw [hg.antipodes, inner_neg_right, real_inner_smul_left]
        change -(_ * ⟪z, b i⟫) ≤ _
        rw [hz, mul_one]
        exact neg_le_self (inv_pos.mpr hs).le

theorem cover (hg : CrossPolytopeGram v) (hn : 0 < n) (hd : Module.finrank ℝ E = n) :
    UnitCapCover v (Real.arccos (Real.sqrt n)⁻¹) := (hg.cover_iff hn hd _).mpr le_rfl

end CrossPolytopeGram

end SphericalCovering

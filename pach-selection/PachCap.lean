module

public import PachCapRows
public import PachCapScale
public import PachCapRadius

/-! The finite normalization for the light-row and volume arguments of §7.1.
`z` uses the original sampling law. The bad event still tests only leverage. -/

@[expose] public section
namespace PachSelection

open Finset WithLp Real Metric MeasureTheory
open scoped Pointwise

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {C x : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem capDimension_pos (hd : 0 < d) (m : ℕ) : 0 < capDimension d m := by
  unfold capDimension
  exact_mod_cast Nat.choose_pos (by omega : m / 2 ≤ d + m / 2 - 1)

/-- Use the complementary index `d-1`. Even this coarse estimate has negligible
logarithmic cost after taking the moment root at the order in §7.1. -/
theorem capDimension_le (hd : 0 < d) (m : ℕ) :
    capDimension d m ≤ ((d : ℝ) + m) ^ d := by
  unfold capDimension
  have h : d + m / 2 - 1 = m / 2 + (d - 1) := by omega
  rw [Nat.choose_symm_of_eq_add h]
  have h' : (d + m / 2 - 1).choose (d - 1) ≤ (d + m) ^ d :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : d + m / 2 - 1 ≤ d + m)
      (d - 1)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  exact_mod_cast h'

/-- Data for using the determinant law after both positive row scalings. -/
structure NormalizedRows (c : CappedRows p v m C) (x : ℝ) where
  r : Fin d → ℝ
  z : ∀ i, ι i → Fin d → ℝ
  U : ℝ
  A : Fin d → Set E
  r_eq : ∀ i, r i = enlargedRadius (c.K i) x
  r_pos : ∀ i, 0 < r i
  r_lo : ∀ i, exp (-x) ≤ r i
  r_hi : ∀ i, r i ≤ 1 + exp (-x)
  r_le : ∀ i, r i ≤ 2
  vol : ∀ i, volume.real (c.K i + closedBall 0 (exp (-x))) =
    r i ^ d * volume.real (closedBall (0 : E) 1)
  z_eq : z = capRescale c.y r
  scale : ∀ i j, ∃ t : ℝ, 0 < t ∧ z i j = t • v i j
  norm : ∀ i j, ‖toLp 2 (z i j)‖ ≤ (exp (-x))⁻¹
  hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => z i (J i)).det ≠ 0
  U_pos : 0 < U
  Z : capZ p z m = U ^ m
  bound : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, toLp 2 (Y i) ∈ c.K i) →
    |Y.det| ≤ (C ^ 2 * capDimension d m) ^ ((d : ℝ) / m) * (∏ i, r i) * U
  bad_tilt : ∀ i, (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i ∉ c.good i),
    capWeight p z m J) ≤ U ^ m / C
  compact : ∀ i, IsCompact (A i)
  convex : ∀ i, Convex ℝ (A i)
  interior_zero : ∀ i, (0 : E) ∈ interior (A i)
  symmetric : ∀ i u, u ∈ A i → -u ∈ A i
  mem : ∀ i j, j ∈ c.good i → toLp 2 (z i j) ∈ A i
  subset : ∀ i, r i • A i ⊆ c.K i + closedBall 0 (exp (-x) / 2)
  moment : ∀ i u, u ∈ A i → capMoment p z m i u.ofLp ≤ (exp 1 * C) * U ^ m

/-- Choose the normalizing radii, then take closed neighborhoods of the scaled
hulls inside the strict moment sublevel. No lower bound on their thickness is used. -/
theorem CappedRows.normalized (c : CappedRows p v m C) (hd : 0 < d) (hx : 0 ≤ x) :
    Nonempty (NormalizedRows c x) := by
  let r := fun i => enlargedRadius (c.K i) x
  let R := ∏ i, r i
  have hr (i) := cap_radius hd (c.compact i) (c.zero i) (c.unit i) x
  have hrp (i) : 0 < r i := (exp_pos _).trans_le (hr i).1
  have hR : 0 < R := prod_pos fun i _ => hrp i
  let z := capRescale c.y r
  let U := (capZ p z m) ^ ((m : ℝ)⁻¹)
  have hz : 0 < capZ p z m := by
    rw [show capZ p z m = _ from capZ_rescale hrp]
    exact div_pos c.Z_pos (pow_pos hR _)
  have hU : 0 < U := Real.rpow_pos_of_pos hz _
  have hZ : capZ p z m = U ^ m := (Real.rpow_inv_natCast_pow hz.le c.hm.ne').symm
  have hZ' : capZ p c.y m = U ^ m * R ^ m := by
    rw [← hZ, show capZ p z m = _ from capZ_rescale hrp]
    exact (div_mul_cancel₀ _ (pow_pos hR m).ne').symm
  have hcap (i) (u : E) (hu : u ∈ c.K i) :
      capMoment p z m i ((r i)⁻¹ • u).ofLp < exp 1 * C * U ^ m := by
    rw [ofLp_smul, show capMoment p z m i ((r i)⁻¹ • u.ofLp) = _ from capMoment_rescale hrp i _,
      ← hZ, show capZ p z m = _ from capZ_rescale hrp, ← mul_div_assoc]
    apply div_lt_div_of_pos_right _ (pow_pos hR _)
    apply (c.on_hull i u hu).trans_lt
    rw [mul_assoc]
    exact lt_mul_of_one_lt_left (mul_pos (zero_lt_one.trans c.hC) c.Z_pos)
      (one_lt_exp_iff.mpr zero_lt_one)
  choose A ha hf hi hsym hmem hsub hmom using fun i => cap_neighborhood (c.compact i)
    (c.convex i) (c.zero i) (c.symmetric i) (hrp i) (exp_pos (-x))
    (continuous_capMoment p z m i) (hcap i)
  refine ⟨⟨r, z, U, A, fun _ => rfl, hrp, fun i => (hr i).1, fun i => (hr i).2.1,
    ?_, fun i => (hr i).2.2, rfl, ?_, ?_, ?_, hU, hZ, ?_, ?_, ha, hf, hi, hsym, ?_, hsub, hmom⟩⟩
  · intro i
    exact (hr i).2.1.trans (by linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr hx)])
  · intro i j
    refine ⟨(r i)⁻¹ * exp (-c.a i j / m), mul_pos (inv_pos.mpr (hrp i)) (exp_pos _), ?_⟩
    dsimp only [z, capRescale]
    rw [c.y_eq, absorbCap, smul_smul]
  · intro i j
    dsimp only [z, capRescale]
    rw [toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hrp i))]
    exact (mul_le_of_le_one_right (inv_pos.mpr (hrp i)).le (c.norm i j)).trans
      (inv_anti₀ (exp_pos _) (hr i).1)
  · intro J
    have h : (Matrix.of fun i => z i (J i)).det =
        (∏ i, (r i)⁻¹) * (Matrix.of fun i => c.y i (J i)).det := Matrix.det_mul_column _ _
    rw [h, prod_inv_distrib]
    exact mul_ne_zero (inv_ne_zero hR.ne') (c.hdet J)
  · intro Y hY
    exact cap_root_bound (by unfold capDimension; positivity) hR hU c.hm
      ((c.det_bound Y hY).trans_eq (by rw [hZ']))
  · intro i
    rw [← hZ, show capZ p z m = _ from capZ_rescale hrp, div_right_comm]
    simp only [z, capWeight_rescale hrp, ← sum_div]
    exact div_le_div_of_nonneg_right (c.bad_tilt i) (pow_pos hR _).le
  · intro i j hj
    dsimp only [z, capRescale]
    rw [toLp_smul]
    exact hmem i _ (c.mem i j hj)

theorem NormalizedRows.volume_pos {c : CappedRows p v m C} (n : NormalizedRows c x)
    (i : Fin d) : 0 < volume.real (n.A i) :=
  ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0, n.interior_zero i⟩).ne'
    (n.compact i).measure_lt_top.ne

/-- Under the normalized tilt the probability of any leverage-bad basis row
is at most `d / C`, without charging cap-active rows a second time. -/
theorem NormalizedRows.bad_probability {c : CappedRows p v m C} (n : NormalizedRows c x) :
    (∑ J ∈ univ.filter (fun J : ∀ k, ι k => ∃ i, J i ∉ c.good i),
      capWeight p n.z m J / n.U ^ m) ≤ d / C := by
  classical
  let W := capWeight p n.z m
  have hW (J) : 0 ≤ W J := capWeight_nonneg (fun i j => (c.pos i j).le) J
  have hu : 0 < n.U ^ m := pow_pos n.U_pos _
  rw [← sum_div, div_le_iff₀ hu, sum_filter]
  calc
    _ ≤ ∑ J : ∀ k, ι k, ∑ i, if J i ∉ c.good i then W J else 0 := by
      refine sum_le_sum fun J _ => ?_
      have h (i) (_ : i ∈ univ) : 0 ≤ if J i ∉ c.good i then W J else 0 := by
        split <;> simp [hW J]
      split
      · next hbad =>
          obtain ⟨i, hi⟩ := hbad
          simpa only [ite_eq_left hi] using single_le_sum h (mem_univ i)
      · exact sum_nonneg h
    _ ≤ ∑ _ : Fin d, n.U ^ m / C := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact n.bad_tilt i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Cancel the product of radii in any lower bound produced by the determinant
completion step, without having to exhibit a maximizing tuple. -/
theorem NormalizedRows.lower {c : CappedRows p v m C} (n : NormalizedRows c x)
    (hd : 0 < d) {D : ℝ}
    (hD : ∀ M : ℝ, (∀ Y : Matrix (Fin d) (Fin d) ℝ,
      (∀ i, toLp 2 (Y i) ∈ c.K i) → |Y.det| ≤ M) →
      (∏ i, enlargedRadius (c.K i) x) * D ≤ M) :
    D / (C ^ 2 * capDimension d m) ^ ((d : ℝ) / m) ≤ n.U := by
  have hC : 0 < C := zero_lt_one.trans c.hC
  have hB := capDimension_pos hd m
  have h := hD _ n.bound
  simp only [← n.r_eq] at h
  rw [mul_comm _ (∏ i, n.r i), mul_assoc] at h
  rw [div_le_iff₀ (by positivity), mul_comm n.U]
  exact (mul_le_mul_iff_right₀ (prod_pos fun i _ => n.r_pos i)).mp h

end PachSelection
end

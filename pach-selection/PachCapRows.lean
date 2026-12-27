module

public import PachCapMin
public import PachCapHull
public import PachRecovery

/-! The finite cap certificate. Only leverage-bad rows are charged under the
new tilt; for the unchanged original rows both exceptional sets are charged. -/

@[expose] public section
namespace PachSelection

open Finset WithLp Real
open scoped Pointwise

variable {d m : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {C : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A finite power tilt with a pointwise cap, the leverage-good hull, and a
subprobability supported on its unchanged input rows. -/
structure CappedRows (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) (m : ℕ) (C : ℝ) where
  a : ∀ i, ι i → ℝ
  y : ∀ i, ι i → Fin d → ℝ
  good : ∀ i, Finset (ι i)
  w : ∀ i, ι i → ℝ
  K : Fin d → Set E
  pos : ∀ i j, 0 < p i j
  sum : ∀ i, ∑ j, p i j = 1
  hm : 0 < m
  hC : 1 < C
  a_nonneg : ∀ i j, 0 ≤ a i j
  y_eq : y = absorbCap v a m
  hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => y i (J i)).det ≠ 0
  norm : ∀ i j, ‖toLp 2 (y i j)‖ ≤ 1
  Z_pos : 0 < capZ p y m
  moment : ∀ i j, capMoment p y m i (y i j) ≤ C * capZ p y m
  active : ∀ i j, 0 < a i j → capMoment p y m i (y i j) = C * capZ p y m
  active_mass : ∀ i, (∑ j ∈ univ.filter (fun j => 0 < a i j), p i j) ≤ 1 / C
  bad_mass : ∀ i, (∑ j ∈ univ \ good i, p i j) ≤ 1 / C ^ 2
  bad_tilt : ∀ i, (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i ∉ good i), capWeight p y m J) ≤
    capZ p y m / C
  compact : ∀ i, IsCompact (K i)
  convex : ∀ i, Convex ℝ (K i)
  symmetric : ∀ i, -K i = K i
  zero : ∀ i, 0 ∈ K i
  unit : ∀ i x, x ∈ K i → ‖x‖ ≤ 1
  mem : ∀ i j, j ∈ good i → toLp 2 (y i j) ∈ K i
  on_hull : ∀ i x, x ∈ K i → capMoment p y m i x.ofLp ≤ C * capZ p y m
  w_nonneg : ∀ i j, 0 ≤ w i j
  w_le : ∀ i j, w i j ≤ p i j
  w_sum : ∀ i, ∑ j, w i j ≤ 1
  w_mass : ∀ i, 1 - 2 / C ≤ ∑ j, w i j
  w_mem : ∀ i j, 0 < w i j → toLp 2 (v i j) ∈ K i
  det_bound : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, toLp 2 (Y i) ∈ K i) →
    |Y.det| ^ m ≤ (C ^ 2 * capDimension d m) ^ d * capZ p y m

theorem capWeight_mass (hsum : ∀ i, ∑ j, p i j = 1) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (i : Fin d) (s : Finset (ι i)) :
    (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i ∈ s), capWeight p v m J) =
      ∑ j ∈ s, p i j * capMoment p v m i (v i j) := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun J : ∀ k, ι k => J i ∈ s))
    (g := fun J : ∀ k, ι k => J i) (t := s) (fun J hJ => (mem_filter.mp hJ).2)
    (capWeight p v m)]
  refine sum_congr rfl fun j hj => ?_
  rw [← capWeight_fiber hsum, filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h.symm ▸ hj, h⟩⟩

private theorem cap_bad (hp : ∀ i j, 0 < p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hC : 1 < C) (hz : 0 < capZ p v m)
    (hc : ∀ i j, capMoment p v m i (v i j) ≤ C * capZ p v m)
    (i : Fin d) (s : Finset (ι i)) (hs : (∑ j ∈ univ \ s, p i j) ≤ 1 / C ^ 2) :
    (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i ∉ s), capWeight p v m J) ≤ capZ p v m / C := by
  have hC0 : 0 < C := by linarith
  have h := capWeight_mass hsum v m i (univ \ s)
  simp only [mem_sdiff, mem_univ, true_and] at h
  rw [h]
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc i j) (hp i j).le) ?_
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right hs (mul_pos hC0 hz).le).trans
  exact le_of_eq (by field_simp)

private theorem cap_active (hp : ∀ i j, 0 < p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hC : 1 < C) (hz : 0 < capZ p v m) (i : Fin d) (s : Finset (ι i))
    (h : ∀ j ∈ s, capMoment p v m i (v i j) = C * capZ p v m) :
    (∑ j ∈ s, p i j) ≤ 1 / C := by
  have hC0 : 0 < C := by linarith
  rw [le_div_iff₀ hC0, ← mul_le_mul_iff_left₀ hz, one_mul, mul_assoc, sum_mul]
  refine le_trans (sum_congr rfl (fun j hj => congrArg (p i j * ·) (h j hj).symm)).le ?_
  rw [← capWeight_mass hsum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun J _ _ =>
    capWeight_nonneg (fun k j => (hp k j).le) J

private theorem cap_mask {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1) (hC : 1 < C) (s t : Finset I)
    (ht : (∑ j ∈ t, p j) ≤ 1 / C) (hb : (∑ j ∈ univ \ s, p j) ≤ 1 / C ^ 2) :
    1 - 2 / C ≤ ∑ j, if j ∈ s \ t then p j else 0 := by
  have hu : 1 ≤ (∑ j, if j ∈ s \ t then p j else 0) + (∑ j ∈ t, p j) +
      ∑ j ∈ univ \ s, p j := by
    have hf (u : Finset I) : (∑ j ∈ u, p j) = ∑ j, if j ∈ u then p j else 0 := by
      rw [← sum_filter, filter_univ_mem]
    rw [← hs, hf t, hf (univ \ s), ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ s <;> by_cases hk : j ∈ t <;> simp [hj, hk, (hp j).le]
  have hC0 : 0 < C := by linarith
  have h' := one_div_le_one_div_of_le hC0 (show C ≤ C ^ 2 by nlinarith)
  rw [show 2 / C = 1 / C + 1 / C by ring]
  linarith only [hu, ht, hb, h']

/-- Finite cap minimization, absorption and successive tensor leverage (§7.1). -/
theorem exists_cappedRows (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) {m : ℕ} {C : ℝ}
    (hp : ∀ i j, 0 < p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => v i (J i)).det ≠ 0)
    (hv : ∀ i j, ‖toLp 2 (v i j)‖ ≤ 1) (hm : 0 < m) (he : Even m) (hC : 1 < C) :
    Nonempty (CappedRows p v m C) := by
  obtain ⟨a, ha, hc, hact⟩ := exists_absorbedCap hp hsum hdet hm hC
  let y := absorbCap v a m
  have hy (J : ∀ i, ι i) : (Matrix.of fun i => y i (J i)).det ≠ 0 := by
    have h : (Matrix.of fun i => y i (J i)).det =
        (∏ i, exp (-a i (J i) / m)) * (Matrix.of fun i => v i (J i)).det := Matrix.det_mul_column _ _
    rw [h]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => (exp_pos _).ne') (hdet J)
  have hz : 0 < capZ p y m := capZ_pos hp hsum hy
  have hC0 : 0 < C := by linarith
  have hn (i) (j : ι i) : ‖toLp 2 (y i j)‖ ≤ 1 := by
    simp only [y, absorbCap, toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha i j)) (Nat.cast_nonneg _)))).trans (hv i j)
  choose good hb hl using fun i => exists_leverageGood (p i) (y i) (hp i) he hC i
  let t := fun i => univ.filter fun j => 0 < a i j
  have ht (i) : (∑ j ∈ t i, p i j) ≤ 1 / C :=
    cap_active hp hsum hC hz i (t i) fun j hj => hact i j (mem_filter.mp hj).2
  let w := fun i (j : ι i) => if j ∈ good i \ t i then p i j else 0
  have hw (i) (j : ι i) : w i j ≤ p i j := by unfold w; split <;> simp [(hp i j).le]
  have hB : 0 ≤ C ^ 2 * capDimension d m := by unfold capDimension; positivity
  refine ⟨⟨a, y, good, w, fun i => capHull (y i) (good i), hp, hsum, hm, hC, ha, rfl, hy,
    hn, hz, hc, hact, ht, hb, fun i => cap_bad hp hsum hC hz hc i _ (hb i),
    fun _ => capHull_compact _ _, fun _ => convex_convexHull _ _, fun _ => capHull_symmetric _ _,
    fun _ => capHull_zero _ _, fun i _ hx => capHull_unit (hn i) hx,
    fun _ _ hj => mem_capHull hj, fun i _ hx => capHull_moment (fun k j => (hp k j).le) hm i
      (mul_pos hC0 hz).le (fun j _ => hc i j) hx, ?_, hw, fun i => (sum_le_sum fun j _ =>
      hw i j).trans_eq (hsum i), fun i => cap_mask _ (hp i) (hsum i) hC _ _ (ht i) (hb i), ?_, ?_⟩⟩
  · intro i j
    unfold w
    split <;> simp [(hp i j).le]
  · intro i j hj
    have hj' : j ∈ good i \ t i := by
      by_contra h
      exact hj.ne' (ite_eq_right h)
    have ha' : a i j = 0 := le_antisymm (le_of_not_gt fun h => (mem_sdiff.mp hj').2
      (mem_filter.mpr ⟨mem_univ _, h⟩)) (ha i j)
    have eq : v i j = y i j := by simp [y, absorbCap, ha']
    rw [eq]
    exact mem_capHull (mem_sdiff.mp hj').1
  · intro Y hY
    exact successive_leverage (fun k j => (hp k j).le) hsum hB Y fun i M =>
      capHull_leverage (fun j => (hp i j).le) hm hB M i (fun j hj => hl i j hj M) (hY i)

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
theorem capWeight_absorb_law (a : ∀ i, ι i → ℝ) (hm : 0 < m) (J : ∀ i, ι i) :
    capWeight p (absorbCap v a m) m J =
      capWeight (fun i j => p i j * exp (-a i j)) v m J := by
  rw [capWeight_absorb a hm, capWeight, capWeight, prod_mul_distrib, ← exp_sum, sum_neg_distrib]
  ring

omit [∀ i, DecidableEq (ι i)] in
/-- Absorption also preserves the tensor Gram matrix term by term. -/
theorem capTensor_gram (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (a : ∀ i, ι i → ℝ) (hm : 0 < m) (he : Even m) (i : Fin d) :
    let T := capTensor (d := d) (m / 2)
    let y := absorbCap v a m
    (∑ j, p i j • Matrix.vecMulVec (T (y i j)) (T (y i j))) =
      ∑ j, (p i j * exp (-a i j)) • Matrix.vecMulVec (T (v i j)) (T (v i j)) := by
  dsimp only
  refine sum_congr rfl fun j _ => ?_
  have h : (exp (-a i j / m) ^ (m / 2)) ^ 2 = exp (-a i j) := by
    rw [← pow_mul, Nat.div_mul_cancel he.two_dvd, ← exp_nat_mul,
      mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)]
  ext u w
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, absorbCap, capTensor_smul]
  rw [← h]
  ring

/-- The original logarithmic objective, written using the absorbed rows. -/
noncomputable def capObjective (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (C : ℝ) (a : ∀ i, ι i → ℝ) : ℝ :=
  log (capZ p (absorbCap v a m) m) + C * ∑ i, ∑ j, p i j * a i j

private theorem cap_score (c : CappedRows p v m C) (b : ∀ i, ι i → ℝ) :
    (∑ J, capWeight p c.y m J * (∑ i, b i (J i))) =
      ∑ i, ∑ j, p i j * capMoment p c.y m i (c.y i j) * b i j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise univ (fun J : ∀ k, ι k => J i)]
  refine sum_congr rfl fun j _ => ?_
  rw [← capWeight_fiber c.sum, sum_mul]
  exact sum_congr rfl fun J hJ => by rw [(mem_filter.mp hJ).2]

/-- Complementary slackness also certifies global minimality for the paper's
logarithmic objective: compare any competitor by the tangent inequality at the cap. -/
theorem CappedRows.minimizes (c : CappedRows p v m C) :
    IsMinOn (capObjective p v m C) (Set.Ici 0) c.a := by
  intro b hb
  let W := capWeight p c.y m
  let Z := capZ p c.y m
  let T := fun a : ∀ i, ι i → ℝ => C * ∑ i, ∑ j, p i j * a i j
  let S := fun (a : ∀ i, ι i → ℝ) (J : ∀ i, ι i) => ∑ i, a i (J i)
  let Δ := T b - T c.a
  have ha : (∑ J, W J * S c.a J) = Z * T c.a := by
    unfold W S T
    rw [cap_score]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases (c.a_nonneg i j).eq_or_lt with h | h
    · simp [← h]
    · rw [c.active i j h]
      unfold Z
      ring
  have hb' : (∑ J, W J * S b J) ≤ Z * T b := by
    unfold W S T
    rw [cap_score]
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.moment i j)
      (c.pos i j).le) (hb i j)).trans
    unfold Z
    exact le_of_eq (by ring)
  have h : Z ≤ capZ p (absorbCap v b m) m * exp Δ := by
    calc
      Z ≤ ∑ J, W J * ((Δ + S c.a J - S b J) + 1) := by
        simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul, ha]
        have hw : ∑ J, W J = Z := rfl
        rw [hw]
        unfold Δ
        linarith only [hb']
      _ ≤ ∑ J, W J * exp (Δ + S c.a J - S b J) := sum_le_sum fun J _ =>
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (capWeight_nonneg (fun i j => (c.pos i j).le) J)
      _ = _ := by
        rw [capZ, sum_mul]
        refine sum_congr rfl fun J _ => ?_
        unfold W
        rw [c.y_eq, capWeight_absorb c.a c.hm, capWeight_absorb b c.hm,
          mul_assoc, mul_assoc, ← exp_add, ← exp_add]
        unfold S
        congr 2
        ring
  have hpos : 0 < capZ p (absorbCap v b m) m :=
    pos_of_mul_pos_left (c.Z_pos.trans_le h) (exp_pos _).le
  have hl := log_le_log c.Z_pos h
  rw [log_mul hpos.ne' (exp_pos _).ne', log_exp] at hl
  unfold capObjective
  rw [← c.y_eq]
  change log Z + T c.a ≤ log (capZ p (absorbCap v b m) m) + T b
  unfold Δ at hl
  linarith only [hl]

/-- Domination by the original law gives the PSD deficit; on unit rows its
trace is exactly the lost probability mass. -/
theorem CappedRows.masked_moments (c : CappedRows p v m C)
    (hv : ∀ i j, ‖toLp 2 (v i j)‖ = 1) (hpv : ∑ i, rowMoment p v i = 1) :
    (1 - ∑ i, rowMoment c.w v i).PosSemidef ∧
    (∀ i, (rowMoment c.w v i).trace ≤ 1) ∧
    (d : ℝ) - 2 * d / C ≤ ∑ i, (rowMoment c.w v i).trace := by
  have htr (i) : (rowMoment c.w v i).trace = ∑ j, c.w i j := by
    rw [rowMoment, Matrix.trace_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : v i j ⬝ᵥ v i j = 1 := by
      have hh : ‖toLp 2 (v i j)‖ ^ 2 = 1 := by rw [hv, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hh
      simpa only [ofLp_toLp, sq, dotProduct] using hh
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec, h, smul_eq_mul, mul_one]
  refine ⟨?_, fun i => (htr i).trans_le (c.w_sum i), ?_⟩
  · rw [← hpv, ← sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    rw [rowMoment, rowMoment, ← sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun j _ => ?_
    rw [← sub_smul]
    have h : (Matrix.vecMulVec (v i j) (v i j)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (v i j)
    exact h.smul (sub_nonneg.mpr (c.w_le i j))
  · have h := sum_le_sum (s := univ) fun i _ => (c.w_mass i).trans_eq (htr i).symm
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact le_trans (le_of_eq (by ring)) h

end PachSelection
end

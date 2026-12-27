module

public import RationalWalsh
public import RationalWalk

@[expose] public section
noncomputable section
namespace RationalWalsh
open Finset JumpCharge
open scoped BigOperators RealInnerProductSpace symmDiff

variable {I E : Type*} [DecidableEq I] [Fintype I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def synth {L : Finset (Finset I)} (x : EuclideanSpace ℝ L) (z : Cube I) : ℝ :=
  ∑ R : L, x R * walsh R.val z

omit [Fintype I] in
private theorem synth_single (L : Finset (Finset I)) (R : L) :
    synth (L := L) (EuclideanSpace.single R 1) = walsh R.val := by
  funext z
  simp [synth]

private theorem synth_norm {L : Finset (Finset I)} (x : EuclideanSpace ℝ L) :
    (𝔼 z, synth x z ^ 2) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have he (z : Cube I) : synth x z ^ 2 =
      ∑ R : L, ∑ T : L, x R * x T * (walsh R.val z * walsh T.val z) := by
    simp only [synth, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [he, expect_sum_comm, ← mul_expect, SpectralThinning.walsh_pair, Subtype.val_inj,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, sq]

private theorem synth_inj (L : Finset (Finset I)) : Function.Injective (synth (L := L)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← synth_norm]
  have he (z : Cube I) : synth (x-y) z = 0 := by
    simpa only [synth, PiLp.sub_apply, sub_mul, sum_sub_distrib] using sub_eq_zero.mpr (congrFun h z)
  simp [he]

private def block (L : Finset (Finset I)) (g : Cube I → E) (T : Finset I) :
    EuclideanSpace ℝ L →ₗ[ℝ] E where
  toFun x := coeff (fun z => synth x z • g z) T
  map_add' x y := by simp only [synth, PiLp.add_apply, add_mul, sum_add_distrib, add_smul, coeff_add]
  map_smul' c x := by
    simp only [synth, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, mul_smul, coeff_smul,
      RingHom.id_apply]

private def low (l d : ℕ) : Finset (Finset I) := univ.filter (fun R => R.card + d ≤ l)

omit [DecidableEq I] in
private theorem low_mul {l d : ℕ} (x : EuclideanSpace ℝ (low (I := I) l d))
    {p : Cube I → E} (hp : Degree d p) : Degree l (fun z => synth x z • p z) := by
  by_cases h : d ≤ l
  · have he : Degree (l-d) (synth x) := by
      apply Degree.sum
      intro R _
      have hr : R.val.card + d ≤ l := (mem_filter.mp R.property).2
      exact (walsh_degree R.val (by omega : R.val.card ≤ l-d)).scale (x R)
    simpa only [Nat.sub_add_cancel h] using he.mulVec hp
  · have he : low (I := I) l d = ∅ := by ext; simp [low]; omega
    have hz (z : Cube I) : synth x z = 0 := sum_eq_zero fun R _ => by
      have hr := R.property
      simp [he] at hr
    simp only [hz, zero_smul]; exact .const _ _

private def denominator (l d : ℕ) (q : Cube I → ℝ) :
    EuclideanSpace ℝ (low (I := I) l d) →ₗ[ℝ] EuclideanSpace ℝ (low (I := I) l 0) where
  toFun x := WithLp.toLp 2 fun T => block (low l d) q T.val x
  map_add' x y := by ext T; simp
  map_smul' c x := by ext T; simp

private theorem denominator_eq {l d : ℕ} {q : Cube I → ℝ} (hq : Degree d q)
    (x : EuclideanSpace ℝ (low (I := I) l d)) (z : Cube I) :
    synth (denominator l d q x) z = synth x z * q z := by
  let f := fun z => synth x z • q z
  calc
    _ = ∑ T ∈ low l 0, walsh T z • coeff f T := by
      rw [← sum_coe_sort]
      exact sum_congr rfl fun T _ => mul_comm _ _
    _ = ∑ T, walsh T z • coeff f T := by
      apply sum_subset (subset_univ _)
      intro T _ ht
      have hs : l < T.card := by simpa [low] using ht
      rw [show coeff f T = 0 from (low_mul x hq).vanish hs, smul_zero]
    _ = _ := inversion f z

private theorem block_bound {l d : ℕ} {q : Cube I → ℝ} (hq : Degree d q) (hp : ∀ z, 0 < q z)
    {g : Cube I → E} (hg : Degree d (fun z => q z • g z)) {C : ℝ}
    (hb : ∀ z, ‖g z‖ ^ 2 ≤ C) :
    (∑ R ∈ low (I := I) l 0, ∑ T : Finset I with l < T.card, ‖coeff g (T ∆ R)‖ ^ 2) ≤
      C * (((low (I := I) l 0).card : ℝ) - (low (I := I) l d).card) := by
  let L := low (I := I) l 0
  let H := univ.filter fun T : Finset I => l < T.card
  let N := denominator l d q
  have hn : Function.Injective N := by
    intro x y he
    apply synth_inj
    funext z
    apply mul_right_cancel₀ (hp z).ne'
    rw [← denominator_eq hq, ← denominator_eq hq]
    exact congrArg (fun u => synth u z) he
  have hz (x) (T) (ht : T ∈ H) : block L g T (N x) = 0 := by
    change coeff (fun z => synth (denominator l d q x) z • g z) T = 0
    simp only [denominator_eq hq, mul_smul]
    exact (low_mul x hg).vanish (mem_filter.mp ht).2
  have ha (x : EuclideanSpace ℝ L) : (∑ T ∈ H, ‖block L g T x‖ ^ 2) ≤ C * ‖x‖ ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => sq_nonneg _)).trans ?_
    change (∑ T, ‖coeff (fun z => synth x z • g z) T‖ ^ 2) ≤ _
    rw [parseval, ← synth_norm, mul_expect]
    apply expect_le_expect
    intro z _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z) (sq_nonneg _)
  have h := contraction H (block L g) N hn hz ha
  have he (R : L) (T : Finset I) : block L g T (EuclideanSpace.single R 1) = coeff g (T ∆ R.val) := by
    change coeff (fun z => synth (L := L) (EuclideanSpace.single R 1) z • g z) T = _
    rw [synth_single, translate]
  simp only [he, Fintype.card_coe] at h
  rw [← sum_coe_sort]
  exact h

private theorem crossings {r t n : ℕ} (ht : t ≤ n) (v : ℝ) :
    (∑ l ∈ range n, if r ≤ l ∧ l < t then v else 0) = ((t-r : ℕ) : ℝ) * v := by
  rw [← sum_filter, show (range n).filter (fun l => r ≤ l ∧ l < t) = Ico r t by
    ext; simp only [mem_filter, mem_range, mem_Ico]; omega, sum_const, nsmul_eq_mul,
    Nat.card_Ico]

private theorem level_cost (g : Cube I → E) (l : ℕ) :
    (∑ R ∈ low (I := I) l 0, ∑ T : Finset I with l < T.card, ‖coeff g (T ∆ R)‖ ^ 2) =
      ∑ R : Finset I, ∑ S : Finset I,
        if R.card ≤ l ∧ l < (S ∆ R).card then ‖coeff g S‖ ^ 2 else 0 := by
  simp only [low, Nat.add_zero, sum_filter]
  apply sum_congr rfl
  intro R _
  by_cases h : R.card ≤ l
  · rw [ite_eq_left h]
    symm
    refine Fintype.sum_equiv (RationalWalk.flip R).toPerm _ _ ?_
    intro S
    change _ = if l < (S ∆ R).card then ‖coeff g (S ∆ R ∆ R)‖ ^ 2 else 0
    simp only [show S ∆ R ∆ R = S from RationalWalk.flip R S, h, true_and]
  · simp [h]

private theorem level_size (I : Type*) [DecidableEq I] [Fintype I] (l d : ℕ) :
    ((low (I := I) l 0).card : ℝ) - (low (I := I) l d).card =
      ∑ R : Finset I, if R.card ≤ l ∧ l < R.card + d then (1 : ℝ) else 0 := by
  have h (e : ℕ) : ((low (I := I) l e).card : ℝ) =
      ∑ R : Finset I, if R.card + e ≤ l then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; rfl
  rw [h, h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro R _
  split_ifs <;> first | omega | ring

/-- Square-root Fourier estimate for a strictly positive denominator. -/
theorem fair_positive {d : ℕ} {q : Cube I → ℝ} (hq : Degree d q) (hp : ∀ z, 0 < q z)
    {g : Cube I → E} (hg : Degree d (fun z => q z • g z)) {C : ℝ}
    (hb : ∀ z, ‖g z‖ ^ 2 ≤ C) :
    (∑ S, Real.sqrt S.card * ‖coeff g S‖ ^ 2) ≤ 2 * Real.sqrt 3 * (C * d) := by
  let n := Fintype.card I + d
  have h := sum_le_sum (s := range n) fun l _ => block_bound (l := l) hq hp hg hb
  simp only [level_cost, level_size, ← mul_sum] at h
  have ht (S : Finset I) : S.card ≤ n := (card_le_univ S).trans (Nat.le_add_right ..)
  have ht' (R : Finset I) : R.card + d ≤ n := Nat.add_le_add_right (card_le_univ R) _
  rw [sum_comm] at h
  conv_lhs at h => arg 2; ext R; rw [sum_comm]
  conv_rhs at h => rhs; rw [sum_comm]
  simp only [crossings (ht _), crossings (ht' _), Nat.add_sub_cancel_left, mul_one,
    sum_const, card_univ, nsmul_eq_mul] at h
  rw [sum_comm] at h
  have hh : (∑ S, (𝔼 R : Finset I, (((R ∆ S).card - R.card : ℕ) : ℝ)) *
      ‖coeff g S‖ ^ 2) ≤ C * d := by
    simp only [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [div_le_iff₀ (by positivity)]
    simpa only [symmDiff_comm, mul_assoc, mul_comm, mul_left_comm] using h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.sqrt 3))
  rw [mul_sum]
  apply sum_le_sum
  intro S _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (RationalWalk.multiplier S) (sq_nonneg _)

open Filter Topology

/-- Common zeros cost nothing: regularization keeps the numerator fixed. -/
theorem fair {d : ℕ} {q : Cube I → ℝ} (hq : Degree d q) (hp : ∀ z, 0 ≤ q z)
    {g : Cube I → E} (hg : Degree d (fun z => q z • g z))
    (hz : ∀ z, q z = 0 → g z = 0) {C : ℝ} (hb : ∀ z, ‖g z‖ ^ 2 ≤ C) :
    (∑ S, Real.sqrt S.card * ‖coeff g S‖ ^ 2) ≤ 2 * Real.sqrt 3 * (C * d) := by
  let u (t : ℝ) (z : Cube I) := (q z / (q z + t)) • g z
  have hu (z : Cube I) : Tendsto (fun t => u t z) (𝓝[>] 0) (𝓝 (g z)) := by
    by_cases h : q z = 0
    · simp only [u, hz z h, smul_zero]; exact tendsto_const_nhds
    have he : Tendsto (fun t : ℝ => q z / (q z + t)) (𝓝[>] 0) (𝓝 (q z / (q z + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
        (by simpa using h)
    simpa only [add_zero, div_self h, one_smul] using he.smul (tendsto_const_nhds (x := g z))
  have hw (S : Finset I) : Tendsto (fun t => coeff (u t) S) (𝓝[>] 0) (𝓝 (coeff g S)) := by
    unfold coeff
    exact tendsto_const_nhds.smul (tendsto_finsetSum _ fun z _ => tendsto_const_nhds.smul (hu z))
  refine le_of_tendsto (f := fun t => ∑ S, Real.sqrt S.card * ‖coeff (u t) S‖ ^ 2)
    (tendsto_finsetSum _ fun S _ => tendsto_const_nhds.mul ((hw S).norm.pow 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hpos (z) := add_pos_of_nonneg_of_pos (hp z) ht
  apply fair_positive (hq.add (.const d t)) hpos
  · have he (z) : (q z + t) • u t z = q z • g z := by
      unfold u
      rw [smul_smul, mul_div_cancel₀ _ (hpos z).ne']
    simp only [he]; exact hg
  · intro z
    apply le_trans _ (hb z)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hp z) (hpos z).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hpos z)).mpr (by linarith))

end RationalWalsh

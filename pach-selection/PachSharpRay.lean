module

public import PachSlope
public import PachFactors

@[expose] public section
noncomputable section
namespace PachSelection.ExactFloor
open Finset Polynomial Filter Topology
variable {d m : ℕ} {P : ℝ[X]}

/-- Only nonzero slopes count towards the degree. Pad the remaining
places with unit factors before applying the arithmetic-geometric mean. -/
private theorem padded_mean {r : Fin m → ℝ} (ha : 0 < P.coeff 0)
    (hr : ∀ i, 0 ≤ r i) (hf : ∀ v, P.eval v = P.coeff 0 * ∏ i, (1 + r i * v))
    (hd : P.natDegree ≤ d+1) {v : ℝ} (hv : 0 < v) :
    P.eval v ≤ P.coeff 0 * (1 + P.coeff 1 * v / (P.coeff 0 * ((d:ℝ)+1)))^(d+1) := by
  let s := univ.filter fun i => r i ≠ 0
  have he (u : ℝ) : P.eval u = P.coeff 0 * ∏ i ∈ s, (1 + r i * u) := by
    rw [hf]
    congr 1
    symm
    apply prod_subset (filter_subset _ _)
    intro i hi hi'
    have hz : r i = 0 := Classical.byContradiction fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
    rw [hz,zero_mul,add_zero]
  let f (i : Fin m) : ℝ[X] := 1 + C (r i) * X
  have hf' (i : Fin m) (hi : i ∈ s) : (f i).natDegree = 1 := by
    unfold f
    rw [natDegree_one_add,natDegree_C_mul_X _ (mem_filter.mp hi).2]
  have hne (i : Fin m) (hi : i ∈ s) : f i ≠ 0 := by
    intro h
    simpa only [h,natDegree_zero,Nat.zero_ne_one] using hf' i hi
  have hc : s.card ≤ d+1 := by
    have hp : P = C (P.coeff 0) * ∏ i ∈ s, f i := by
      apply Polynomial.funext
      intro u
      rw [he,eval_mul,eval_C,eval_prod]
      simp only [f,eval_add,eval_one,eval_mul,eval_C,eval_X]
    calc
      _ = ∑ _i ∈ s, (1:ℕ) := by simp
      _ = ∑ i ∈ s, (f i).natDegree := sum_congr rfl fun i hi => (hf' i hi).symm
      _ = (C (P.coeff 0) * ∏ i ∈ s, f i).natDegree := by
        rw [natDegree_C_mul ha.ne',Polynomial.natDegree_prod _ _ hne]
      _ = P.natDegree := congrArg natDegree hp.symm
      _ ≤ _ := hd
  let I := ↥s ⊕ Fin (d+1-s.card)
  let a : I → ℝ := Sum.elim (fun i : ↥s => r i.val) (fun _ => 0)
  have hI : Fintype.card I = d+1 := by
    simp only [I,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
    omega
  have hfac (u : ℝ) : P.eval u = P.coeff 0 * ∏ i, (1 + a i * u) := by
    rw [he,Fintype.prod_sum_type]
    simp only [a,Sum.elim_inr,Sum.elim_inl,zero_mul,add_zero,prod_const_one,mul_one]
    rw [prod_coe_sort s (fun i => 1 + r i * u)]
  have hpos (i : I) : 0 ≤ 1 + a i * v := by
    have h : 0 ≤ a i := by
      cases i with
      | inl j => exact hr _
      | inr _ => exact le_rfl
    positivity
  have ht : 0 < ((d+1 : ℕ):ℝ) := by positivity
  have hmean := Real.geom_mean_le_arith_mean univ (fun _ => 1) (fun i => 1 + a i * v)
    (fun _ _ => zero_le_one) (by simpa [hI] using ht) (fun i _ => hpos i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,hI,nsmul_eq_mul,mul_one] at hmean
  have hp := prod_nonneg (s := univ) (fun i _ => hpos i)
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hmean (d+1)
  rw [Real.rpow_inv_natCast_pow hp (Nat.succ_ne_zero d),sum_add_distrib,sum_const,
    card_univ,hI,nsmul_eq_mul,mul_one,← sum_mul,Nat.cast_add_one] at hb
  rw [hfac,grouped_factor_coeff_one hfac]
  refine mul_le_mul_of_nonneg_left (hb.trans_eq ?_) ha.le
  congr 1
  field_simp

/-- Exact one-variable capacity loss, with the constant and linear
boundary cases included. The dimension index is one less than the degree bound. -/
theorem sharp_ray (hd : P.natDegree ≤ d+1) (ha : 0 ≤ P.coeff 0) (hb : 0 ≤ P.coeff 1)
    {L : ℝ} (hL : 0 < L) (hcap : ∀ v : ℝ, 0 < v → L*v ≤ P.eval v)
    (hu : 0 < P.coeff 0 → ∀ z : ℂ, 0 < z.im → aeval z P ≠ 0) :
    ((d:ℝ)/(d+1))^d * L ≤ P.coeff 1 := by
  rcases ha.eq_or_lt with he|ha
  · have hl : L ≤ P.coeff 1 := by
      have hs := grouped_ray_slope (0 : ℝ[X]) 1 he.symm
      simp only [mul_one,eval_zero,mul_zero,add_zero,coeff_zero,zero_add,one_mul] at hs
      apply ge_of_tendsto hs
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact (le_div_iff₀ hv).mpr (hcap v hv)
    exact (mul_le_of_le_one_left hL.le (pow_le_one₀ (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)))).trans hl
  have hp (v : ℝ) (hv : 0 ≤ v) : 0 < P.eval v := by
    rcases hv.eq_or_lt with rfl|h
    · rwa [← coeff_zero_eq_eval_zero]
    · exact (mul_pos hL h).trans_le (hcap v h)
  obtain ⟨m,r,hr,hf⟩ := stable_positive_factors P ha hp (hu ha)
  by_cases hz : d = 0
  · subst d
    simp only [Nat.cast_zero,pow_zero,one_mul]
    by_contra! h
    let v := 2 * P.coeff 0 / (L - P.coeff 1)
    have hv : 0 < v := div_pos (by positivity) (sub_pos.mpr h)
    have he : v * (L - P.coeff 1) = 2 * P.coeff 0 := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    have hm := (hcap v hv).trans (padded_mean ha hr hf hd hv)
    rw [Nat.cast_zero,zero_add,mul_one,pow_one,mul_add,mul_one,mul_div_cancel₀ _ ha.ne'] at hm
    linarith only [he,hm,ha]
  have hd' : 0 < (d:ℝ) := by positivity
  have ht : ContinuousWithinAt (fun t : ℝ => t) (Set.Ioi (P.coeff 1)) (P.coeff 1) :=
    continuousWithinAt_id
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with S hS
  change P.coeff 1 < S at hS
  have hSp := hb.trans_lt hS
  let v := P.coeff 0 * ((d:ℝ)+1) / (S * d)
  have hv : 0 < v := by unfold v; positivity
  have hratio : 1 + P.coeff 1 * v / (P.coeff 0 * ((d:ℝ)+1)) ≤ ((d:ℝ)+1)/d := by
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      hS.le hv.le) (by positivity))).trans_eq ?_
    unfold v
    field_simp
  have hm := ((hcap v hv).trans (padded_mean ha hr hf hd hv)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio (d+1)) ha.le)
  change _ ≤ S
  apply le_of_mul_le_mul_right _ hv
  calc
    _ = ((d:ℝ)/(d+1))^d * (L*v) := mul_assoc _ _ _
    _ ≤ ((d:ℝ)/(d+1))^d * (P.coeff 0 * (((d:ℝ)+1)/d)^(d+1)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = S*v := by
      rw [pow_succ,div_pow,div_pow]
      unfold v
      field_simp

end PachSelection.ExactFloor

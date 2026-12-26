module

public import Mathlib

/-! A product maximizer giving the balance equations for a simplicial cone. -/

@[expose] public section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace PachSelection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The unit constraint is compact in coefficient space, even if the ambient
space is infinite dimensional. Normalize competitors before comparing products. -/
private theorem exists_max_normalized_product (v : ι → E) (hv : LinearIndependent ℝ v) :
    ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧ ‖∑ i, t i • v i‖ = 1 ∧
      ∀ u : ι → ℝ, (∀ i, 0 < u i) →
        (∏ i, u i) / ‖∑ i, u i • v i‖ ^ Fintype.card ι ≤ ∏ i, t i := by
  let L := Fintype.linearCombination ℝ v
  have hinj : Function.Injective L := by
    intro x y h
    have hxy : L (x - y) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hv (x - y) hxy))
  let e := (LinearEquiv.ofInjective L hinj).toContinuousLinearEquiv.toHomeomorph
  let S := Ici (0 : ι → ℝ) ∩ {u | ‖L u‖ = 1}
  have hcompact : IsCompact S := by
    have heq : {u | ‖L u‖ = 1} = e ⁻¹' Metric.sphere 0 1 := by
      ext u
      rw [mem_preimage, Metric.mem_sphere, dist_zero_right]
      rfl
    unfold S
    rw [heq]
    exact (e.isCompact_preimage.mpr (isCompact_sphere _ _)).inter_left isClosed_Ici
  have normalize (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
      (‖L u‖⁻¹ • u) ∈ S ∧ ∀ i, 0 < (‖L u‖⁻¹ • u) i := by
    have hpos : 0 < ‖L u‖ := by
      apply norm_pos_iff.mpr
      intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact (hu i).ne' (congrFun (hinj (h.trans (map_zero L).symm)) i)
    have hp (i : ι) : 0 < (‖L u‖⁻¹ • u) i := mul_pos (inv_pos.mpr hpos) (hu i)
    refine ⟨⟨fun i => (hp i).le, ?_⟩, hp⟩
    change ‖L (‖L u‖⁻¹ • u)‖ = 1
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨hmem, hpos⟩ := normalize (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨t, ht, hmax⟩ := hcompact.exists_isMaxOn ⟨_, hmem⟩
    (f := fun u => ∏ i, u i) (by fun_prop)
  rw [isMaxOn_iff] at hmax
  have hprod : 0 < ∏ i, t i :=
    lt_of_lt_of_le (Finset.prod_pos fun i _ => hpos i) (hmax _ hmem)
  refine ⟨t, fun i => lt_of_le_of_ne (ht.1 i) ?_, ht.2, ?_⟩
  · intro hi
    exact hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi.symm)
  · intro u hu
    have h := hmax _ (normalize u hu).1
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, inv_pow] at h
    rw [div_eq_inv_mul]
    exact h

/-- The normalized product ratio for multiplying one coefficient by `1 + x`
has derivative `1 - k * ⟪z, w⟫` at zero, where `w` is its contribution. -/
private theorem balance_of_normalized_max {z w : E} {k : ℕ} (hz : ‖z‖ = 1)
    (hmax : IsLocalMax (fun x : ℝ => (1 + x) / ‖z + x • w‖ ^ k) 0) :
    (k : ℝ) * ⟪z, w⟫ = 1 := by
  have hline : HasDerivAt (fun x : ℝ => z + x • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have hn : HasDerivAt (fun x : ℝ => ‖z + x • w‖) ⟪z, w⟫ 0 := by
    have h := hline.norm_sq.sqrt (by simp [hz])
    simpa [Real.sqrt_sq (norm_nonneg _), hz] using h
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_div (hn.fun_pow k) (by simp [hz])
  have hzero := hmax.hasDerivAt_eq_zero hd
  simp [hz] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- Every independent family of generators admits positive coefficients
satisfying the centering equations for `centeredConeSections`. -/
theorem exists_centeredCone (v : ι → E) (hv : LinearIndependent ℝ v) :
    ∃ (t : ι → ℝ) (z : E), (∀ j, 0 < t j) ∧ z = ∑ j, t j • v j ∧
      ∀ j, (Fintype.card ι : ℝ) * t j * ⟪z, v j⟫ = 1 := by
  classical
  obtain ⟨t, ht, hz, hmax⟩ := exists_max_normalized_product v hv
  let z := ∑ i, t i • v i
  refine ⟨t, z, ht, rfl, ?_⟩
  intro j
  rw [mul_assoc, ← real_inner_smul_right]
  apply balance_of_normalized_max hz
  filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
  let a := fun i => if j = i then 1 + x else 1
  have ha (i : ι) : 0 < a i := by unfold a; split <;> linarith
  have h := hmax (fun i => a i * t i) (fun i => mul_pos (ha i) (ht i))
  have hprod : ∏ i, a i = 1 + x := by simp [a]
  have hsum : ∑ i, (a i * t i) • v i = z + x • (t j • v j) := by
    have hterm (i : ι) : (a i * t i) • v i =
        t i • v i + if j = i then x • (t i • v i) else 0 := by
      by_cases hi : j = i <;> simp [a, hi, mul_smul, add_smul]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, z]
  rw [Finset.prod_mul_distrib, hprod, hsum, mul_div_right_comm] at h
  have htprod : 0 < ∏ i, t i := Finset.prod_pos fun i _ => ht i
  change (1 + x) / ‖z + x • (t j • v j)‖ ^ Fintype.card ι ≤
    (1 + 0) / ‖z + (0 : ℝ) • (t j • v j)‖ ^ Fintype.card ι
  change ‖z‖ = 1 at hz
  simpa [hz] using (mul_le_mul_iff_left₀ htprod).mp (h.trans_eq (one_mul _).symm)

end PachSelection

end

module

public import PachCentered

/-! A scalar projection cut, a directional mean cut, and one common
closed support condition. Discard the exceptional volume before the
mean-selection argument, so no conditioning error enters the mean. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Module Metric MeasureTheory Set
open scoped Pointwise InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {Q : Set W} {R t a b H : ℝ}

lemma surviving_cut {S G : Set W} (hq : IsCompact Q)
    (sub : S ⊆ Q) (hn : 0 ≤ H) (mass : 1 ≤ H*volume.real S)
    (tiny : H*volume.real (Q \ G) ≤ 1/2) : 1 ≤ 2*H*volume.real (S ∩ G) := by
  have cover : S ⊆ (S ∩ G) ∪ (Q \ G) := by
    intro x hx
    by_cases hg : x ∈ G
    · exact Or.inl ⟨hx,hg⟩
    exact Or.inr ⟨sub hx,hg⟩
  have incl : (S ∩ G) ∪ (Q \ G) ⊆ Q := union_subset (inter_subset_left.trans sub) sdiff_subset
  have finite : volume ((S ∩ G) ∪ (Q \ G)) ≠ ⊤ := ((measure_mono incl).trans_lt hq.measure_lt_top).ne
  have bound := (measureReal_mono cover finite).trans
    (measureReal_union_le _ _)
  linarith only [mass,tiny,mul_le_mul_of_nonneg_left bound hn]

lemma scalar_cut (B : W →ₗ[ℝ] ℝ) (hW : 0 < finrank ℝ W) (hQ : IsCompact Q)
    (hcQ : Convex ℝ Q) (h0Q : 0 ∈ interior Q) (hmean : ∫ z in Q, z = 0)
    (hR : Q ⊆ closedBall 0 R) (hB : ∀ z ∈ Q, |B z| ≤ b)
    (ha : 0 < a) (ht : 0 < t)
    (pay : (2*(a+b))*(t+2*R) ≤ H*(2*a*t*volume.real Q))
    (u : W) (hu : ‖u‖ ≤ 1) : ∃ S : Set W, IsCompact S ∧ S ⊆ Q ∧
      (∀ z ∈ S, |B z| ≤ a ∧ inner ℝ u z ≤ t/2) ∧ 1 ≤ H*volume.real S := by
  let F := B.prod ((InnerProductSpace.toDual ℝ W) u).toLinearMap
  let K := Icc (-a) a ×ˢ Icc (-(t/2)) (t/2)
  let S := shiftSection Q K F 0
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hzero : (0 : ℝ × ℝ) ∈ interior K := by
    unfold K
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨neg_lt_zero.mpr ha,ha⟩,neg_lt_zero.mpr (half_pos ht),half_pos ht⟩
  have sym : ∀ x ∈ K, -x ∈ K := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ Icc (-a) a at hx
    change y ∈ Icc (-(t/2)) (t/2) at hy
    exact ⟨⟨neg_le_neg hx.2,by simpa using neg_le_neg hx.1⟩,
      neg_le_neg hy.2,by simpa using neg_le_neg hy.1⟩
  refine ⟨S,shiftSection_compact F hQ hk 0,fun _ hz => hz.1,?_,?_⟩
  · intro z hz
    have h := sym _ hz.2
    rw [zero_sub,neg_neg] at h
    exact ⟨abs_le.mpr h.1,h.2.2⟩
  let U := Icc (-(a+b)) (a+b) ×ˢ Icc (-(t/2+R)) (t/2+R)
  have cover : K + F '' Q ⊆ U := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,_,⟨z,hz,rfl⟩,rfl⟩
    have L : |inner ℝ u z| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_inner_le_norm u z).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans
        (mem_closedBall_zero_iff.mp (hR hz)))
    exact ⟨abs_le.mp ((abs_add_le x (B z)).trans (add_le_add (abs_le.mpr hx) (hB z hz))),
      abs_le.mp ((abs_add_le y (inner ℝ u z)).trans (add_le_add (abs_le.mpr hy) L))⟩
  have bn := (abs_nonneg _).trans (hB _ (interior_subset h0Q))
  have rn := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp (hR (interior_subset h0Q)))
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have vol := centered_convolution μ F hW hQ hcQ h0Q hmean hk
    ((convex_Icc _ _).prod (convex_Icc _ _)) hzero sym
  have ku : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have bound := vol.trans (mul_le_mul_of_nonneg_right (measureReal_mono cover ku.measure_lt_top.ne)
    measureReal_nonneg)
  unfold μ K U at bound
  rw [measureReal_prod_prod,measureReal_prod_prod,
    Real.volume_real_Icc_of_le (by linarith only [ha]),Real.volume_real_Icc_of_le (by linarith only [ht]),
    Real.volume_real_Icc_of_le (by linarith only [ha,bn]),Real.volume_real_Icc_of_le (by linarith only [ht,rn])] at bound
  have qpos := ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0,h0Q⟩).ne' hQ.measure_lt_top.ne
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*t*volume.real Q from mul_pos (by positivity) qpos)
  have bnd : 2*a*t*volume.real Q ≤ 2*(a+b)*(t+2*R)*volume.real S := by
    unfold S
    change _ ≤ _ * volume.real (shiftSection Q (Icc (-a) a ×ˢ Icc (-(t/2)) (t/2)) F 0)
    linarith only [bound]
  rw [mul_one]
  exact bnd.trans ((mul_le_mul_of_nonneg_right pay measureReal_nonneg).trans_eq (by ring))

lemma supported_shift (B : W →ₗ[ℝ] ℝ) (hW : 0 < finrank ℝ W) (hQ : IsCompact Q)
    (hcQ : Convex ℝ Q) (h0Q : 0 ∈ interior Q) (hmean : ∫ z in Q, z = 0)
    (hR : Q ⊆ closedBall 0 R) (hB : ∀ z ∈ Q, |B z| ≤ b)
    (ha : 0 < a) (ht : 0 < t) (hH : 0 ≤ H)
    (pay : 2*(a+b)*(t+2*R) ≤ H*(2*a*t*volume.real Q)) {G : Set W} (hg : IsClosed G)
    (tiny : H*volume.real (Q \ G) ≤ 1/2) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ Q ∧ |B z| ≤ a ∧ z ∈ G) ∧
      ‖∫ z, z ∂μ‖ ≤ t ∧ μ ≤ ENNReal.ofReal (2*H) • volume := by
  apply small_mean_mixture {z | z ∈ Q ∧ |B z| ≤ a ∧ z ∈ G} ht
  intro u hu
  obtain ⟨S,hs,sub,cuts,mass⟩ := scalar_cut B hW hQ hcQ h0Q hmean hR hB ha ht pay u hu
  exact ⟨S ∩ G,hs.inter_right hg,fun z hz => ⟨sub hz.1,(cuts z hz.1).1,hz.2⟩,
    fun z hz => (cuts z hz.1).2,surviving_cut hQ sub hH mass tiny⟩

end PachSelection.Refine

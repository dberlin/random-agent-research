module

public import PachUpperRowBound

/-! The translated contact points and their exact supporting planes. -/

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset Real ConeRow Filter Topology
open scoped RealInnerProductSpace

variable {k : ℕ}

private theorem apex_boundary (hk : 0 < k) (L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (t : Fin k → ℝ)
    (hs : ∀ u : Fin k → ℝ, (∀ j, 0 ≤ u j) → ‖p + L u‖ ≤ 1 → ∑ j, u j / t j ≤ k)
    (v : Fin k → ℝ) (hv : ∀ j, 0 ≤ v j) (he : ∑ j, v j / t j = k) : 1 ≤ ‖p + L v‖ := by
  by_contra! hn
  have hc : Continuous (fun r : ℝ => ‖p + r • L v‖) := by fun_prop
  have h : ∀ᶠ r : ℝ in 𝓝[>] 1, ‖p + r • L v‖ < 1 :=
    mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.tendsto (gt_mem_nhds (by simpa using hn : ‖p + (1 : ℝ) • L v‖ < 1)))
  have h' : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (h'.and h).exists
  change 1 < r at hr
  have hle := hs (r • v) (fun j => mul_nonneg (zero_lt_one.trans hr).le (hv j))
    (by rw [map_smul]; exact hr'.le)
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← mul_sum, he] at hle
  exact (lt_mul_of_one_lt_left (by positivity : 0 < (k : ℝ)) hr).not_ge hle

private theorem apex_plane (hk : 0 < k) (L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (t : Fin k → ℝ) (ht : ∀ j, 0 < t j)
    (hz : ‖p + L t‖ ≤ 1)
    (hs : ∀ u : Fin k → ℝ, (∀ j, 0 ≤ u j) → ‖p + L u‖ ≤ 1 → ∑ j, u j / t j ≤ k) :
    ‖p + L t‖ = 1 ∧ ∀ j, (k : ℝ) * t j * ⟪p + L t, L (Pi.single j 1)⟫ =
        1 - ⟪p, p + L t⟫ := by
  have he : ∑ j, t j / t j = k := by simp [(ht _).ne']
  have hu := hz.antisymm (apex_boundary hk L p t hs t (fun j => (ht j).le) he)
  refine ⟨hu, ?_⟩
  intro j
  let v := ((k : ℝ) * t j) • (Pi.single j (1 : ℝ) : Fin k → ℝ) - t
  let z := p + L t
  have hev : ∑ i, v i / t i = 0 := by
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div, sum_sub_distrib, he]
    rw [sum_eq_single j]
    · simp [(ht j).ne']
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have hm : IsLocalMin (fun r : ℝ => ‖z + r • L v‖ ^ 2) 0 := by
    have hp : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, 0 < t i + r * v i := by
      rw [eventually_all]
      intro i
      have hc : Continuous (fun r : ℝ => t i + r * v i) := by fun_prop
      exact hc.continuousAt.tendsto (lt_mem_nhds (by simpa using ht i : 0 < t i + 0 * v i))
    filter_upwards [hp] with r hr
    have hb := apex_boundary hk L p t hs (t + r • v) (fun i => (hr i).le) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
        sum_add_distrib, ← mul_sum, he, hev, mul_zero, add_zero])
    rw [map_add, map_smul, ← add_assoc] at hb
    simp only [zero_smul, add_zero, z, hu]
    exact pow_le_pow_left₀ zero_le_one hb _
  have hd : HasDerivAt (fun r : ℝ => z + r • L v) (L v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (L v)).const_add z
  have h := hm.hasDerivAt_eq_zero hd.norm_sq
  have hzz : ⟪z,z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖z‖ = 1 from hu, one_pow]
  have hzt : ⟪z, L t⟫ = 1 - ⟪p, z⟫ := by
    rw [show L t = z - p by simp [z], inner_sub_right, hzz, real_inner_comm z p]
  simp only [zero_smul, add_zero, v, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    hzt] at h
  change _ * ⟪z, _⟫ = 1 - ⟪p, z⟫
  linarith only [h]

/-- Contacts produced directly from the nonzero ball intersections. The last equation
says that all `k` vertices of a row's supporting simplex have height one. -/
theorem exists_apex_contacts (hk : 0 < k) (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) (hx : (ballAugment x).det ≠ 0)
    (hv : ∀ i, 0 < ballConeVolume x i p) :
    ∃ (t : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)),
      (∀ i j, i ≠ j → 0 < t i j) ∧ (∀ i, z i = p + ∑ j, t i j • (x j - x i)) ∧
      (∀ i, ‖z i‖ = 1) ∧ ‖p‖ < 1 ∧
      ∀ i j, i ≠ j → (k : ℝ) * t i j * ⟪z i, x j - x i⟫ = 1 - ⟪p, z i⟫ := by
  have hv' (i) : 0 < volume.real (domain x i p) := by
    have h := hv i
    rw [domain_volume] at h
    exact pos_of_mul_pos_right h (abs_nonneg _)
  choose a ha ht hs using fun i => coeff_max_support (domain_compact x i p hx)
    (domain_convex x i p) (fun u hu => ((mem_domain x i p u).mp hu).1) (hv' i)
  let t := Matrix.of fun i : Fin (k+1) => i.insertNth (1 : ℝ) (a i)
  let z (i) := p + liftEdges x i (a i)
  have hta (i j) : t i (i.succAbove j) = a i j := by simp [t]
  have hp (i j) : 0 < t i j := by
    by_cases hij : j = i
    · subst j; simp [t]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
    rw [hta]; exact ht i l
  have hz (i) : z i = p + ∑ j, t i j • (x j - x i) := by
    rw [liftEdges_row]; simp only [hta, z]
  have plane (i) := apex_plane hk (liftEdges x i) p (a i) (ht i)
    ((mem_domain x i p _).mp (ha i)).2 (fun u hn hu => hs i u ((mem_domain x i p _).mpr ⟨hn, hu⟩))
  have hu (i) : ‖z i‖ = 1 := (plane i).1
  refine ⟨t, z, fun i j _ => hp i j, hz, hu, ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => ⟪p, x j⟫) univ_nonempty
    have hpn : 0 ≤ ⟪p, liftEdges x i (a i)⟫ := by
      rw [liftEdges_apply, inner_sum]
      apply sum_nonneg
      intro j _
      rw [real_inner_smul_right, inner_sub_right]
      exact mul_nonneg (ht i j).le (sub_nonneg.mpr (hi _ (mem_univ _)))
    have hn : liftEdges x i (a i) ≠ 0 := by
      intro e
      have hd : (edges x i).det ≠ 0 := by rw [← abs_ne_zero, edges_det, abs_ne_zero]; exact hx
      have ha0 : edges x i *ᵥ a i = 0 := congrArg WithLp.ofLp e
      have hinj := Matrix.mulVec_injective_of_isUnit
        ((edges x i).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
      have he := hinj (ha0.trans (Matrix.mulVec_zero _).symm)
      exact (ht i ⟨0, hk⟩).ne' (congrFun he _)
    have e := hu i
    unfold z at e
    have h := norm_add_sq_real p (liftEdges x i (a i))
    rw [e] at h
    nlinarith [norm_pos_iff.mpr hn]
  · intro i j hij
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have he : liftEdges x i (Pi.single l 1) = x (i.succAbove l) - x i := by
      rw [liftEdges_apply, sum_eq_single l]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · simp
    rw [hta, ← he]
    exact (plane i).2 l

end PachSelection

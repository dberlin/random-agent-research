module

public import PachRadial

/-! Transport strict common rays through a limiting radial frame. -/

@[expose] public section

namespace PachSelection
open Finset Matrix Filter Topology

variable {ι : Type*} [Fintype ι] {κ : ι → Type*}

/-- A single vector admitting positive coefficients for every retained transversal. -/
def HasCommonRay (X : ∀ i, κ i → ι → ℝ) (T : ∀ i, Finset (κ i)) : Prop :=
  ∃ r : ι → ℝ, ∀ J : ∀ i, κ i, (∀ i, J i ∈ T i) →
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => X i (J i)) = r

variable {V X : ∀ i, κ i → ι → ℝ} {T : ∀ i, Finset (κ i)}

theorem HasCommonRay.of_scale {a : ∀ i, κ i → ℝ}
    (h : HasCommonRay X T) (ha : ∀ i j, 0 < a i j)
    (he : ∀ i j, X i j = a i j • V i j) : HasCommonRay V T := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun J hJ => ?_⟩
  obtain ⟨w, hw, hw'⟩ := hr J hJ
  refine ⟨fun i => w i * a i (J i), fun i => mul_pos (hw i) (ha i _), ?_⟩
  rw [← hw', vecMul_eq_sum, vecMul_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  change (w i * a i (J i)) • V i (J i) = w i • X i (J i)
  rw [he, mul_smul]

variable [DecidableEq ι]

omit [DecidableEq ι] in
private theorem unit_row_scale {v : ι → ℝ} (hv : v ≠ 0) : 0 < (√(v ⬝ᵥ v))⁻¹ := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun hz => hv (dotProduct_self_eq_zero.mp hz.symm))

/-- Undo both the common invertible map and the individual row normalizations. -/
theorem HasCommonRay.of_frame {L : Matrix ι ι ℝ} (h : HasCommonRay (frameAction L V) T)
    (hu : IsUnit L) (hv : ∀ i j, V i j ≠ 0) : HasCommonRay V T := by
  have hn (i : ι) (j : κ i) : V i j ᵥ* L ≠ 0 := fun hz => hv i j
    (vecMul_injective_of_isUnit hu (hz.trans (zero_vecMul L).symm))
  obtain ⟨r, hr⟩ := h.of_scale (V := fun i j => V i j ᵥ* L)
    (fun i j => unit_row_scale (hn i j)) (fun _ _ => rfl)
  refine ⟨r ᵥ* L⁻¹, fun J hJ => ?_⟩
  obtain ⟨w, hw, hw'⟩ := hr J hJ
  refine ⟨w, hw, ?_⟩
  have he : (Matrix.of fun i => V i (J i) ᵥ* L) = (Matrix.of fun i => V i (J i)) * L := rfl
  rw [he, ← vecMul_vecMul] at hw'
  rw [← hw', vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), vecMul_one]

private theorem ray_open {M : Matrix ι ι ℝ} {r w : ι → ℝ} (hd : M.det ≠ 0)
    (hw : ∀ i, 0 < w i) (he : w ᵥ* M = r) :
    ∀ᶠ A in 𝓝 M, ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A = r := by
  have hc : ContinuousAt Ring.inverse M.det := by
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  have hvec : Continuous (fun A : Matrix ι ι ℝ => r ᵥ* A) :=
    continuous_const.matrix_vecMul continuous_id
  have he' : r ᵥ* M⁻¹ = w := by
    rw [← he, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), vecMul_one]
  have hpos : ∀ᶠ A in 𝓝 M, ∀ i, 0 < (r ᵥ* A⁻¹) i := by
    refine eventually_all.mpr fun i => ?_
    have hlim : ContinuousAt (fun A : Matrix ι ι ℝ => (r ᵥ* A⁻¹) i) M :=
      ((continuous_apply i).comp hvec).continuousAt.comp (continuousAt_matrix_inv M hc)
    exact hlim.eventually (lt_mem_nhds (by simpa only [he'] using hw i))
  filter_upwards [hpos, continuous_id.matrix_det.continuousAt.eventually_ne hd] with A ha hA
  change A.det ≠ 0 at hA
  exact ⟨_, ha, by rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), vecMul_one]⟩

/-- All the strict tests are open at once, so a realizable configuration has the same
retained indices. No positive lower bound on a limiting barycentric coordinate is assumed. -/
theorem HasCommonRay.of_closure [∀ i, Fintype (κ i)] (h : HasCommonRay X T)
    (hx : X ∈ closure (frameOrbit V)) (hv : ∀ i j, V i j ≠ 0)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => X i (J i)).det ≠ 0) : HasCommonRay V T := by
  obtain ⟨r, hr⟩ := h
  have hev : ∀ᶠ Y in 𝓝 X, ∀ J : ∀ i, κ i, (∀ i, J i ∈ T i) →
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (Matrix.of fun i => Y i (J i)) = r := by
    refine eventually_all.mpr fun J => ?_
    by_cases hj : ∀ i, J i ∈ T i
    · obtain ⟨w, hw, he⟩ := hr J hj
      have hcont : Continuous (fun Y : ∀ i, κ i → ι → ℝ => Matrix.of fun i => Y i (J i)) := by
        apply continuous_matrix
        intro i j
        simp only [of_apply]
        fun_prop
      exact (hcont.continuousAt.eventually (ray_open (hd J) hw he)).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (hj h').elim
  obtain ⟨Y, hy, L, hu, rfl⟩ := mem_closure_iff_nhds.mp hx _ hev
  exact HasCommonRay.of_frame ⟨r, hy⟩ hu hv


/-- Strict selection on unit, isotropic inputs transfers to all nonsingular configurations
with the same law, including when the radial optimum is only a limit. -/
theorem radial_selection [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    (V : ∀ i, κ i → ι → ℝ) (p : ∀ i, κ i → ℝ) {c : ℝ}
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (h : ∀ X : ∀ i, κ i → ι → ℝ, (∀ i j, ‖WithLp.toLp 2 (X i j)‖ = 1) →
      (∀ J : ∀ i, κ i, (Matrix.of fun i => X i (J i)).det ≠ 0) →
      (∑ i, frameMoment (p i) (X i)) = 1 →
      ∃ T : ∀ i, Finset (κ i), (∀ i, c ≤ ∑ j ∈ T i, p i j) ∧ HasCommonRay X T) :
    ∃ T : ∀ i, Finset (κ i), (∀ i, c ≤ ∑ j ∈ T i, p i j) ∧ HasCommonRay V T := by
  classical
  have hn (i : ι) (j : κ i) : V i j ≠ 0 := by
    let J := Function.update (fun i => Classical.choice (inferInstance : Nonempty (κ i))) i j
    let M := Matrix.of fun l => V l (J l)
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (hd J)
    intro hz
    have he := congrArg (fun A : Matrix ι ι ℝ => A i i) (mul_nonsing_inv M hu)
    have hr : M i = 0 := by
      change V i (J i) = 0
      simpa only [J, Function.update_self] using hz
    change (M * M⁻¹) i i = (1 : Matrix ι ι ℝ) i i at he
    rw [Matrix.mul_apply, one_apply_eq] at he
    simp [hr] at he
  let W := frameAction (1 : Matrix ι ι ℝ) V
  have hw (i : ι) (j : κ i) : W i j ⬝ᵥ W i j = 1 :=
    frameRow_unit (P := 1) Matrix.PosDef.one (by simp) (hn i j)
  have hwd (J : ∀ i, κ i) : (Matrix.of fun i => W i (J i)).det ≠ 0 := by
    let a := fun i => (√(V i (J i) ⬝ᵥ V i (J i)))⁻¹
    have he : (Matrix.of fun i => W i (J i)) = diagonal a * (Matrix.of fun i => V i (J i)) := by
      ext i j
      simp only [W, frameAction, frameRow, vecMul_one, of_apply, diagonal_mul, Pi.smul_apply,
        smul_eq_mul, a]
    rw [he, det_mul, det_diagonal]
    exact mul_ne_zero (prod_pos (fun i _ => unit_row_scale (hn i (J i)))).ne' (hd J)
  obtain ⟨Y, hy, hu, hdet, he⟩ := exists_radial_frame W p hw hwd hp hs
  have hnorm (i : ι) (j : κ i) : ‖WithLp.toLp 2 (Y i j)‖ = 1 := by
    have h2 : ‖WithLp.toLp 2 (Y i j)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [dotProduct, sq, WithLp.ofLp_toLp] using hu i j
    rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]
  obtain ⟨T, hT, hr⟩ := h Y hnorm hdet he
  have hwn (i : ι) (j : κ i) : W i j ≠ 0 := by
    intro hz
    simpa [hz] using hw i j
  exact ⟨T, hT, (hr.of_closure hy hwn hdet).of_frame isUnit_one hn⟩

end PachSelection

end

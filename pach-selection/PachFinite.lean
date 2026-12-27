module

public import PachRayTransport
public import PachConstant

/-! Perturb all homogeneous rows simultaneously; then take closed barycentric limits. -/

@[expose] public section

namespace PachSelection
open Matrix Finset Filter Topology

variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]

/-- Subtracting the same scalar diagonal from every rainbow matrix leaves just a finite
set of forbidden parameters, even with repeated rows or coincident classes. -/
theorem eventually_rainbow_det (V : ∀ i, κ i → Fin d → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ J : ∀ i, κ i,
      (Matrix.of fun i => V i (J i) - t • (1 : Matrix (Fin d) (Fin d) ℝ) i).det ≠ 0 := by
  refine eventually_all.mpr fun J => ?_
  let D := Matrix.of fun i => V i (J i)
  filter_upwards [D.finite_spectrum.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)] with t ht
  have hu := (spectrum.notMem_iff.mp ht).neg
  rw [neg_sub, Algebra.algebraMap_eq_smul_one] at hu
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)

private def coeffSet (d : ℕ) : Set (Fin d → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
private abbrev Coeff (d : ℕ) := ↥(coeffSet d)

private theorem coeff_compact : CompactSpace (Coeff d) := by
  refine isCompact_iff_compactSpace.mp (show IsCompact (coeffSet d) from ?_)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)) ?_ ?_
  · change IsClosed (Set.Ici (0 : Fin d → ℝ) ∩ {w | ∑ i, w i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    exact ⟨hw.1, fun i => (single_le_sum (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩

variable {k : ℕ} {η : Fin (k+1) → Type*}

private noncomputable def mix (T : ∀ i, Finset (η i)) (V : ∀ i, η i → Fin (k+1) → ℝ)
    (w : (∀ i, ↥(T i)) → Coeff (k+1)) (J : ∀ i, ↥(T i)) : Fin (k+1) → ℝ :=
  ∑ i, (w J).val i • V i (J i)

/-- Clearing the height denominators makes the certificate closed, without any uniform
lower bound on the common ray or the determinants of the perturbed rows. -/
private def compatible (T : ∀ i, Finset (η i)) : Set (∀ i, η i → Fin (k+1) → ℝ) :=
  {V | ∃ w : (∀ i, ↥(T i)) → Coeff (k+1), ∀ J K,
    mix T V w J 0 • mix T V w K = mix T V w K 0 • mix T V w J}

private theorem closed_compatible (T : ∀ i, Finset (η i)) : IsClosed (compatible T) := by
  let : CompactSpace (Coeff (k+1)) := coeff_compact
  let F := fun (z : (∀ i, η i → Fin (k+1) → ℝ) × ((∀ i, ↥(T i)) → Coeff (k+1))) J =>
    mix T z.1 z.2 J
  have hc (J) : Continuous (fun z => F z J) := by
    unfold F mix
    refine continuous_finsetSum _ fun i _ => ?_
    let Z := (∀ i, η i → Fin (k+1) → ℝ) × ((∀ i, ↥(T i)) → Coeff (k+1))
    have hw : Continuous (fun z : Z => (z.2 J).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        ((continuous_apply J).comp continuous_snd))
    have hv : Continuous (fun z : Z => z.1 i (J i).val) := by
      unfold Z
      fun_prop
    exact hw.smul hv
  let S := ⋂ J, ⋂ K, {z | F z J 0 • F z K = F z K 0 • F z J}
  have hs : IsClosed S := isClosed_iInter fun J => isClosed_iInter fun K =>
    isClosed_eq (((continuous_apply 0).comp (hc J)).smul (hc K))
      (((continuous_apply 0).comp (hc K)).smul (hc J))
  have he : compatible T = Prod.fst '' S := by
    ext V
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(V, w), Set.mem_iInter.mpr fun J => Set.mem_iInter.mpr fun K => hw J K, rfl⟩
    · rintro ⟨⟨V, w⟩, hw, rfl⟩
      exact ⟨w, fun J K => Set.mem_iInter.mp (Set.mem_iInter.mp hw J) K⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

private theorem ray_compatible {T : ∀ i, Finset (η i)} {V : ∀ i, η i → Fin (k+1) → ℝ}
    (h : HasCommonRay V T) : V ∈ compatible T := by
  obtain ⟨r, hr⟩ := h
  choose u hu he using fun J : ∀ i, ↥(T i) => hr (fun i => J i) (fun i => (J i).property)
  let s := fun J => ∑ i, u J i
  have hp (J) : 0 < s J := sum_pos (fun i _ => hu J i) univ_nonempty
  let w : (∀ i, ↥(T i)) → Coeff (k+1) := fun J =>
    ⟨fun i => (s J)⁻¹ * u J i, fun i => (mul_pos (inv_pos.mpr (hp J)) (hu J i)).le,
      by rw [← mul_sum]; exact inv_mul_cancel₀ (hp J).ne'⟩
  have hw (J) : mix T V w J = (s J)⁻¹ • r := by
    rw [← he J, vecMul_eq_sum, Finset.smul_sum]
    simp only [mix, w, mul_smul]
    rfl
  refine ⟨w, fun J K => ?_⟩
  rw [hw J, hw K, Pi.smul_apply, Pi.smul_apply, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  ring

/-- A strict selection theorem on isotropic inputs gives the finite selection guarantee.
The homogeneous perturbation uses no affine-general-position assumption on the colors. -/
theorem guarantees_of_radial_selection {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → ∀ X : Fin (k+1) → Fin n → Fin (k+1) → ℝ,
      (∀ i j, ‖WithLp.toLp 2 (X i j)‖ = 1) →
      (∀ J : Fin (k+1) → Fin n, (Matrix.of fun i => X i (J i)).det ≠ 0) →
      (∑ i, frameMoment (fun _ => (n : ℝ)⁻¹) (X i)) = 1 →
      ∃ T : Fin (k+1) → Finset (Fin n),
        (∀ i, c ≤ ∑ _j ∈ T i, (n : ℝ)⁻¹) ∧ HasCommonRay X T) : Guarantees k c := by
  classical
  intro n hn X hcard
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let e := fun i => (Finset.equivFinOfCardEq (hcard i)).symm
  let x := fun (i : Fin (k+1)) (j : Fin n) => (e i j).val
  let V : Fin (k+1) → Fin n → Fin (k+1) → ℝ :=
    fun i j => Fin.cons (1 : ℝ) (fun l : Fin k => x i j l)
  let Y := fun (t : ℝ) i j => V i j - t • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) i
  let P := fun (_ : Fin (k+1)) (_ : Fin n) => (n : ℝ)⁻¹
  have hs (i) : ∑ j, P i j = 1 := by simp [P, hn'.ne']
  let S := {T : Fin (k+1) → Finset (Fin n) | ∀ i, c * n ≤ ((T i).card : ℝ)}
  have hcl : IsClosed (⋃ T ∈ S, compatible T) := S.toFinite.isClosed_biUnion fun T _ => closed_compatible T
  have hlim : Tendsto Y (𝓝[≠] 0) (𝓝 V) := by
    have h0 : Y 0 = V := by funext i j; simp [Y]
    have hcont : Continuous Y := by unfold Y; fun_prop
    simpa only [h0] using (hcont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  have hv : V ∈ ⋃ T ∈ S, compatible T := by
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [eventually_rainbow_det V] with t ht
    obtain ⟨T, hT, hr⟩ := radial_selection (Y t) P (c := c)
      (fun _ _ => inv_pos.mpr hn') hs ht (h n hn)
    refine Set.mem_iUnion₂.mpr ⟨T, fun i => ?_, ray_compatible hr⟩
    apply (le_div_iff₀ hn').mp
    simpa only [P, sum_const, nsmul_eq_mul, div_eq_mul_inv] using hT i
  obtain ⟨T, hT, w, hw⟩ := Set.mem_iUnion₂.mp hv
  have hpos (i) : (T i).Nonempty := by
    apply card_pos.mp
    exact_mod_cast (mul_pos hc hn').trans_le (hT i)
  let J₀ := fun i => (⟨(hpos i).choose, (hpos i).choose_spec⟩ : ↥(T i))
  have height (J : ∀ i, ↥(T i)) : mix T V w J 0 = 1 := by
    simp only [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, Fin.cons_zero, mul_one]
    exact (w J).property.2
  let z := fun J : ∀ i, ↥(T i) => ∑ i, (w J).val i • x i (J i)
  have hz (J : ∀ i, ↥(T i)) : z J₀ = z J := by
    have he := hw J J₀
    rw [height, height, one_smul, one_smul] at he
    ext l
    have ha := congrFun he l.succ
    simpa [mix, V, z, Finset.sum_apply] using ha
  have hi (i) : Function.Injective (x i) := fun _ _ he => (e i).injective (Subtype.ext he)
  refine ⟨fun i => (T i).image (x i), z J₀, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact (e i j).property
  · rw [card_image_of_injective _ (hi i)]
    exact hT i
  · intro y hy
    choose j hj he using fun i => mem_image.mp (hy i)
    let J := fun i => (⟨j i, hj i⟩ : ↥(T i))
    rw [hz J]
    apply (convex_convexHull ℝ (Set.range y)).sum_mem (fun i _ => (w J).property.1 i) (w J).property.2
    exact fun i _ => subset_convexHull ℝ _ ⟨i, (he i).symm⟩

end PachSelection

end

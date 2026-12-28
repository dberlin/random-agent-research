module

public import PachHaarAvoid

/-! # Generic transversals of independently rotated frames

Start with the identity and replace one row at a time. On a nonsingular
intermediate matrix the unchanged rows span a proper subspace, and a fresh
frame misses it almost surely. Resampling a whole frame preserves the product
law. Only after proving the result for one transversal do we intersect the
finitely many events; columns within a frame need not be independent.
-/

@[expose] public section

namespace PachSelection

open Matrix MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Haar probability exists in the very measurable space used by the frame law. -/
theorem exists_orthogonal_haar_probability (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ μ : Measure (orthogonalGroup ι ℝ), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := by
  let : BorelSpace (Matrix ι ι ℝ) := inferInstanceAs (BorelSpace (ι → ι → ℝ))
  have hc : IsCompact (orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
    have hb : IsCompact (Set.Icc (fun _ _ : ι => (-1 : ℝ)) (fun _ _ => 1)) := isCompact_Icc
    have hcl : IsClosed (orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := isClosed_unitary
    refine hb.of_isClosed_subset hcl ?_
    intro Q hQ
    change Matrix ι ι ℝ at Q
    have h (i j : ι) : -1 ≤ Q i j ∧ Q i j ≤ 1 := by
      have he := congrArg (fun M : Matrix ι ι ℝ => M i i) ((mem_orthogonalGroup_iff ι ℝ).mp hQ)
      simp only [Matrix.mul_apply, transpose_apply, one_apply_eq] at he
      have hl : Q i j * Q i j ≤ 1 := (Finset.single_le_sum
        (f := fun k => Q i k * Q i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq he
      constructor <;> nlinarith
    exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  let : CompactSpace (orthogonalGroup ι ℝ) := isCompact_iff_compactSpace.mp hc
  let K : TopologicalSpace.PositiveCompacts (orthogonalGroup ι ℝ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure K, ⟨Measure.haarMeasure_self (K₀ := K)⟩, inferInstance⟩

/-- Replacing coordinate `i` by an independent sample from its own law. -/
private theorem resample_preserving {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases h : k = i
    · subst k
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply k).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t (k : ι) := if k = i then Set.univ else s k
  have he : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi t) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · simp [t, hk]
      · simpa [t, hk] using h k
    · rintro ⟨h, hi⟩ k
      by_cases hk : k = i
      · simpa [hk] using hi
      · simpa [t, hk] using h k
  rw [Measure.map_apply hm (.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi,
    ← Finset.prod_erase_mul _ (fun k => μ k (s k)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun k => μ k (t k)) (Finset.mem_univ i)]
  simp only [show t i = Set.univ by simp [t], measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by simp [t, Finset.ne_of_mem_erase hk]

private theorem ae_resample {α : Type*} [MeasurableSpace α] (μ : ι → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {p : (ι → α) → Prop}
    (hm : MeasurableSet {Q | p Q})
    (h : ∀ᵐ Q ∂Measure.pi μ, ∀ᵐ R ∂μ i, p (Function.update Q i R)) :
    ∀ᵐ Q ∂Measure.pi μ, p Q := by
  have hp := resample_preserving μ i
  rw [← hp.map_eq, ae_map_iff hp.aemeasurable hm]
  exact (Measure.ae_prod_iff_ae_ae (hp.measurable hm)).mpr h

/-- The excluded span is proper because the previous row `i` was outside it.
If a replacement gives determinant zero, its coefficient at `i` vanishes. -/
private theorem replace_row_ae (μ : Measure (orthogonalGroup ι ℝ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (i j : ι)
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) {M : Matrix ι ι ℝ} (hd : M.det ≠ 0) :
    ∀ᵐ R ∂μ, (M.updateRow i (T (R.val.col j))).det ≠ 0 := by
  let S := Submodule.span ℝ (M.row '' {k | k ≠ i})
  have hs : S ≠ ⊤ := by
    intro he
    have hn : M.row i ∉ S := (linearIndependent_rows_of_det_ne_zero hd).notMem_span_image
      (show i ∉ {k | k ≠ i} by simp)
    exact hn (he.symm ▸ Submodule.mem_top)
  filter_upwards [haar_transformed_column_avoid μ j T hs] with R hR
  let x := T (R.val.col j)
  let c := x ᵥ* M⁻¹
  have hx : x = ∑ k, c k • M k := by
    rw [← vecMul_eq_sum, show c = x ᵥ* M⁻¹ from rfl, vecMul_vecMul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), vecMul_one]
  intro he
  change (M.updateRow i x).det = 0 at he
  rw [hx, det_updateRow_sum, smul_eq_mul] at he
  have hi : c i = 0 := (mul_eq_zero.mp he).resolve_right hd
  apply hR
  change x ∈ S
  rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, zero_smul, zero_add]
  exact S.sum_mem fun k hk => S.smul_mem _ (Submodule.subset_span
    ⟨k, Finset.ne_of_mem_erase hk, rfl⟩)

variable (μ : ι → Measure (orthogonalGroup ι ℝ))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).IsMulLeftInvariant]

/-- For any fixed invertible transformation per color, almost every family
under the full product of the frame laws has all transversal determinants nonzero. -/
theorem haar_transformed_transversals (T : ι → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ∀ᵐ Q ∂Measure.pi μ, ∀ J : ι → ι,
      (Matrix.of fun i => T i ((Q i).val.col (J i))).det ≠ 0 := by
  let : BorelSpace (Matrix ι ι ℝ) := inferInstanceAs (BorelSpace (ι → ι → ℝ))
  let : SecondCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  let : BorelSpace (orthogonalGroup ι ℝ) := inferInstanceAs (BorelSpace
    {Q : Matrix ι ι ℝ // Q ∈ orthogonalGroup ι ℝ})
  let : SecondCountableTopology (orthogonalGroup ι ℝ) :=
    TopologicalSpace.secondCountableTopology_induced (orthogonalGroup ι ℝ) (Matrix ι ι ℝ)
      (fun Q => Q.val)
  refine ae_all_iff.mpr fun J => ?_
  let A (s : Finset ι) (Q : ι → orthogonalGroup ι ℝ) : Matrix ι ι ℝ :=
    Matrix.of fun i => if i ∈ s then T i ((Q i).val.col (J i)) else (1 : Matrix ι ι ℝ) i
  have hc (s : Finset ι) : Continuous (fun Q => (A s Q).det) := by
    apply Continuous.matrix_det
    refine continuous_matrix fun i k => ?_
    by_cases hi : i ∈ s
    · simp only [A, of_apply, ite_eq_left hi]
      apply (continuous_apply k).comp
      apply (T i).toLinearMap.continuous_of_finiteDimensional.comp
      refine continuous_pi fun l => ?_
      have hv : Continuous (fun Q : ι → orthogonalGroup ι ℝ => (Q i).val) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact hv.matrix_elem l (J i)
    · simp only [A, of_apply, ite_eq_right hi]
      exact continuous_const
  have ha (s : Finset ι) : ∀ᵐ Q ∂Measure.pi μ, (A s Q).det ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      refine Filter.Eventually.of_forall fun Q => ?_
      rw [show A ∅ Q = 1 by ext; simp [A], det_one]
      exact one_ne_zero
    | @insert i s _ ih =>
      apply ae_resample μ i (isOpen_ne_fun (hc _) continuous_const).measurableSet
      filter_upwards [ih] with Q hQ
      filter_upwards [replace_row_ae (μ i) i (J i) (T i) hQ] with R hR
      have he : A (insert i s) (Function.update Q i R) =
          (A s Q).updateRow i (T i (R.val.col (J i))) := by
        ext k l
        by_cases hk : k = i
        · subst k
          simp [A, Matrix.updateRow_apply]
        · simp [A, Matrix.updateRow_apply, hk]
      rwa [he]
  simpa only [A, Finset.mem_univ, ite_true] using ha Finset.univ

/-- The orthonormal-frame example, with no transformation. -/
theorem haar_transversals :
    ∀ᵐ Q ∂Measure.pi μ, ∀ J : ι → ι, (Matrix.of fun i => (Q i).val.col (J i)).det ≠ 0 :=
  haar_transformed_transversals μ (fun _ => LinearEquiv.refl ℝ _)

/-- The mixed-frame example: Euclidean normalization of each transformed
column preserves genericity, including when the transformation is a positive
square root. -/
theorem haar_normalized_transversals (T : ι → (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :
    ∀ᵐ Q ∂Measure.pi μ, ∀ J : ι → ι,
      (Matrix.of fun i => let x := T i ((Q i).val.col (J i)); (√(x ⬝ᵥ x))⁻¹ • x).det ≠ 0 := by
  filter_upwards [haar_transformed_transversals μ T] with Q hQ
  intro J
  let M := Matrix.of fun i => T i ((Q i).val.col (J i))
  let r (i : ι) := (√(M i ⬝ᵥ M i))⁻¹
  have hr (i : ι) : r i ≠ 0 := by
    have hn : M i ≠ 0 := (linearIndependent_rows_of_det_ne_zero (hQ J)).ne_zero i
    have hp : 0 < M i ⬝ᵥ M i := lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ => mul_self_nonneg (M i k))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    exact inv_ne_zero (Real.sqrt_pos.mpr hp).ne'
  change (Matrix.of fun i k => r i * M i k).det ≠ 0
  rw [det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr i) (hQ J)

#print axioms exists_orthogonal_haar_probability
#print axioms haar_transformed_transversals
#print axioms haar_transversals
#print axioms haar_normalized_transversals

end PachSelection

end

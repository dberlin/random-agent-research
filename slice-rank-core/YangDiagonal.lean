module

public import YangRank

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Yang
open Classical Module Submodule

variable {F V Z Y ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [AddCommGroup Y] [Module F Y]

/-- The column map identifies the input modulo the common kernel with the
space of columns. Its image must be spanned by one column per independent
output direction. The parameter forms need not be distinct or independent. -/
def Diagonal (T : Y →ₗ[F] V →ₗ[F] Z) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (z : ι → Z) (f : ι → Y →ₗ[F] F),
    LinearIndependent F z ∧ (∀ i, f i ≠ 0) ∧
    LinearMap.range T.flip = span F (Set.range fun i => (f i).smulRight (z i))

theorem unit_value {f : Y →ₗ[F] F} (hf : f ≠ 0) : ∃ a, f a = 1 := by
  obtain ⟨y, hy⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr hf)
  change f y ≠ 0 at hy
  exact ⟨(f y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩

variable [Fintype ι] {z : ι → Z} {f : ι → Y →ₗ[F] F}

private theorem independent_columns (hz : LinearIndependent F z) (hf : ∀ i, f i ≠ 0) :
    LinearIndependent F (fun i => (f i).smulRight (z i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  obtain ⟨y, hy⟩ := unit_value (hf i)
  have e : ∑ j, (c j * f j y) • z j = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      smul_smul, LinearMap.zero_apply] using LinearMap.congr_fun eq y
  simpa only [hy, mul_one] using Fintype.linearIndependent_iff.mp hz _ e i

omit [Fintype ι] in
private theorem column (T : Y →ₗ[F] V →ₗ[F] Z)
    (cols : LinearMap.range T.flip = span F (Set.range fun i => (f i).smulRight (z i)))
    (i : ι) : ∃ v, ∀ y, T y v = f i y • z i := by
  have mem : (f i).smulRight (z i) ∈ LinearMap.range T.flip := by
    rw [cols]
    exact subset_span (Set.mem_range_self i)
  obtain ⟨v, hv⟩ := mem
  exact ⟨v, LinearMap.congr_fun hv⟩

private theorem expansion (T : Y →ₗ[F] V →ₗ[F] Z)
    (cols : LinearMap.range T.flip = span F (Set.range fun i => (f i).smulRight (z i)))
    (x : V) : ∃ c : ι → F, ∀ y, T y x = ∑ i, (c i * f i y) • z i := by
  have mem : T.flip x ∈ LinearMap.range T.flip := ⟨x, rfl⟩
  rw [cols, mem_span_range_iff_exists_fun] at mem
  obtain ⟨c, hc⟩ := mem
  refine ⟨c, fun y => ?_⟩
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    smul_smul, LinearMap.flip_apply] using LinearMap.congr_fun hc.symm y

variable [FiniteDimensional F V] [FiniteDimensional F Z]

/-- Select independent output pivots modulo the proposed compression.
The corresponding columns are independent even after projection. -/
theorem diagonal_cost (T : Y →ₗ[F] V →ₗ[F] Z) (hz : LinearIndependent F z)
    (hf : ∀ i, f i ≠ 0)
    (cols : LinearMap.range T.flip = span F (Set.range fun i => (f i).smulRight (z i))) :
    ncRank T = Fintype.card ι := by
  obtain ⟨U, B, sub, cost⟩ := (ncRank_min T).1
  let S := project T B
  have killed : U ≤ LinearMap.ker S.flip := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    ext y
    change B.mkQ (T y v) = 0
    rw [← LinearMap.mem_ker, ker_mkQ]
    exact sub y ⟨v, hv, rfl⟩
  obtain ⟨κ, a, inj, spans, li⟩ := exists_linearIndependent' F (B.mkQ ∘ z)
  let _ : Fintype κ := Fintype.ofInjective a inj
  have pivots := independent_columns (f := f ∘ a) li (fun i => hf (a i))
  have le : span F (Set.range fun i => (f (a i)).smulRight (B.mkQ (z (a i)))) ≤
      LinearMap.range S.flip := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := column T cols (a i)
    refine ⟨v, ?_⟩
    ext y
    change B.mkQ (T y v) = f (a i) y • B.mkQ (z (a i))
    rw [hv, map_smul]
  have lower : Fintype.card κ ≤ finrank F (LinearMap.range S.flip) :=
    (finrank_span_eq_card pivots).symm.le.trans (finrank_mono le)
  have dim := map_dimension B.mkQ (span F (Set.range z))
  rw [map_span, ← Set.range_comp, ← spans, finrank_span_eq_card li,
    finrank_span_eq_card hz, ker_mkQ] at dim
  have loss := finrank_mono (inf_le_right : span F (Set.range z) ⊓ B ≤ B)
  have := finrank_mono killed
  have := S.flip.finrank_range_add_finrank_ker
  have upper : ncRank T ≤ finrank F V - finrank F (LinearMap.ker T.flip) +
      finrank F (⊥ : Submodule F Z) := by
    apply (ncRank_min T).2
    refine ⟨_, ⊥, ?_, rfl⟩
    rintro y _ ⟨v, hv, rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) y
  rw [finrank_bot] at upper
  have dimT := T.flip.finrank_range_add_finrank_ker
  rw [cols, finrank_span_eq_card (independent_columns hz hf)] at dimT
  omega

/-- Both reduced dimensions are the cost: the reduced source is the quotient
by the common kernel and the reduced target is exactly the joint image. -/
theorem diagonal_dimensions (T : Y →ₗ[F] V →ₗ[F] Z) (diag : Diagonal T) :
    finrank F (V ⧸ LinearMap.ker T.flip) = ncRank T ∧
    finrank F (⨆ y, LinearMap.range (T y) : Submodule F Z) = ncRank T := by
  obtain ⟨ι, _, z, f, hz, hf, cols⟩ := diag
  rw [diagonal_cost T hz hf cols]
  constructor
  · have dim := T.flip.finrank_range_add_finrank_ker
    rw [cols, finrank_span_eq_card (independent_columns hz hf)] at dim
    have := (LinearMap.ker T.flip).finrank_quotient_add_finrank
    omega
  · have eq : (⨆ y, LinearMap.range (T y)) = span F (Set.range z) := by
      apply le_antisymm
      · apply iSup_le
        rintro y _ ⟨x, rfl⟩
        obtain ⟨c, hc⟩ := expansion T cols x
        rw [hc]
        exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))
      · apply span_le.mpr
        rintro _ ⟨i, rfl⟩
        obtain ⟨x, hx⟩ := column T cols i
        obtain ⟨y, hy⟩ := unit_value (hf i)
        exact (le_iSup (fun y => LinearMap.range (T y)) y : LinearMap.range (T y) ≤ _)
          ⟨x, by rw [hx, hy, one_smul]⟩
    rw [eq, finrank_span_eq_card hz]

omit [FiniteDimensional F V] [FiniteDimensional F Z] in
private theorem diagonal_rank (T : Y →ₗ[F] V →ₗ[F] Z) (hz : LinearIndependent F z)
    (cols : LinearMap.range T.flip = span F (Set.range fun i => (f i).smulRight (z i))) (y : Y) :
    rk (T y) = ∑ i, if f i y ≠ 0 then 1 else 0 := by
  let I := {i // f i y ≠ 0}
  let a : I → ι := Subtype.val
  have li := hz.comp a Subtype.val_injective
  have eq : LinearMap.range (T y) = span F (Set.range (z ∘ a)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := expansion T cols x
      rw [hc]
      apply sum_mem
      intro i _
      by_cases h : f i y ≠ 0
      · exact smul_mem _ _ (subset_span ⟨⟨i, h⟩, rfl⟩)
      · simp [not_ne_iff.mp h]
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := column T cols (a i)
      refine ⟨(f (a i) y)⁻¹ • x, ?_⟩
      rw [map_smul, hx, smul_smul, inv_mul_cancel₀ i.property, one_smul]
      rfl
  unfold rk
  rw [eq, finrank_span_eq_card li, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

variable [Fintype F] [Fintype Y]

omit [FiniteDimensional F V] [FiniteDimensional F Z] in
theorem half (two : Fintype.card F = 2) {g : Y →ₗ[F] F} (hg : g ≠ 0) :
    2 * (∑ y, if g y ≠ 0 then 1 else 0 : ℕ) = Fintype.card Y := by
  obtain ⟨a, ha⟩ := unit_value hg
  have univ : ({0, -1} : Finset F) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, two, Finset.card_pair (by simp)]
  let p : Y → ℕ := fun y => if g y ≠ 0 then 1 else 0
  have pair (y : Y) : p y + p (y + a) = 1 := by
    have mem : g y ∈ ({0, -1} : Finset F) := univ.symm ▸ Finset.mem_univ _
    rw [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h <;> simp [p, map_add, ha, h]
  change 2 * (∑ y, p y) = _
  rw [two_mul]
  have shift : ∑ y, p (y + a) = ∑ y, p y := Equiv.sum_comp (Equiv.addRight a) p
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => pair y)
  rw [Finset.sum_add_distrib, shift, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at eq
  exact eq

theorem diagonal_sharp (T : Y →ₗ[F] V →ₗ[F] Z) (two : Fintype.card F = 2)
    (diag : Diagonal T) : Sharp T := by
  obtain ⟨ι, _, z, f, hz, hf, cols⟩ := diag
  unfold Sharp
  rw [diagonal_cost T hz hf cols]
  simp_rw [diagonal_rank T hz cols]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [half two (hf _), Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]

#check unit_value
#print axioms unit_value
#check diagonal_cost
#print axioms diagonal_cost
#check diagonal_dimensions
#print axioms diagonal_dimensions
#check half
#print axioms half
#check diagonal_sharp
#print axioms diagonal_sharp
end SliceCore.Block.JointKernel.Yang
end

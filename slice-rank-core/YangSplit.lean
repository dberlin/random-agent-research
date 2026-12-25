module

public import YangDiagonal

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Yang
open Classical Module Submodule

variable {F V Z Y : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [AddCommGroup Y] [Module F Y]

section Average
variable [FiniteDimensional F V] [FiniteDimensional F Z] [Fintype Y] [Fintype F]

/-- A one-dimensional column costs half a rank on average. Equality forces
exactly this rank loss under projection, even on the zero fibre of the form. -/
theorem line_projection (T : Y →ₗ[F] V →ₗ[F] Z) (two : Fintype.card F = 2) (h : Sharp T)
    {z : Z} {f : Y →ₗ[F] F} (hz : z ≠ 0) (hf : f ≠ 0)
    (col : f.smulRight z ∈ LinearMap.range T.flip) :
    Sharp (project T (F ∙ z)) ∧ ncRank (project T (F ∙ z)) + 1 = ncRank T ∧
      ∀ g ∈ LinearMap.range T.flip, ∀ y, f y = 0 → g y ∈ F ∙ z → g y = 0 := by
  let B := F ∙ z
  let S := project T B
  have dim : finrank F B = 1 := finrank_span_singleton hz
  have rank (y : Y) : rk (S y) + finrank F (LinearMap.range (T y) ⊓ B : Submodule F Z) =
      rk (T y) := by
    have d := map_dimension B.mkQ (LinearMap.range (T y))
    rw [ker_mkQ, ← LinearMap.range_comp] at d
    exact d
  obtain ⟨v, hv⟩ := col
  have cmp (y : Y) (_ : y ∈ Finset.univ) :
      rk (S y) + (if f y ≠ 0 then 1 else 0) ≤ rk (T y) := by
    rw [← rank]
    apply Nat.add_le_add_left
    split_ifs with hy
    · have sub : B ≤ LinearMap.range (T y) := by
        apply (span_singleton_le_iff_mem _ _).mpr
        have eq : T y v = f y • z := LinearMap.congr_fun hv y
        exact ⟨(f y)⁻¹ • v, by rw [map_smul, eq, smul_smul, inv_mul_cancel₀ hy, one_smul]⟩
      rw [inf_eq_right.mpr sub, dim]
    · exact Nat.zero_le _
  have avg := Finset.sum_le_sum cmp
  rw [Finset.sum_add_distrib] at avg
  have halves := half two hf
  have price : ncRank T ≤ ncRank S + 1 := dim ▸ project_price T B
  have scale := Nat.mul_le_mul_left (Fintype.card Y) price
  rw [Nat.mul_add, Nat.mul_one] at scale
  have m := mean S
  unfold Sharp at h
  change Sharp S ∧ ncRank S + 1 = ncRank T ∧ _
  refine ⟨by unfold Sharp; omega, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y))
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have exactCmp := (Finset.sum_eq_sum_iff_of_le cmp).mp (by rw [Finset.sum_add_distrib]; omega)
    rintro _ ⟨x, rfl⟩ y hy mem
    have eq := exactCmp y (Finset.mem_univ _)
    rw [ite_eq_right (not_not.mpr hy)] at eq
    have r := rank y
    have zero : LinearMap.range (T y) ⊓ B = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have both : T y x ∈ LinearMap.range (T y) ⊓ B := ⟨⟨x, rfl⟩, mem⟩
    rw [zero] at both
    exact both
end Average

section Split
variable {z : Z} {f : Y →ₗ[F] F} {A : Submodule F (Y →ₗ[F] Z)}

/-- On the kernel of a second form, a lifted column is a fixed multiple of
the distinguished column. This includes the zero form and repeated forms. -/
private theorem correction (clean : ∀ g ∈ A, ∀ y, f y = 0 → g y ∈ F ∙ z → g y = 0)
    {g : Y →ₗ[F] Z} (hg : g ∈ A) (l : Y →ₗ[F] F) (line : ∀ y, l y = 0 → g y ∈ F ∙ z) :
    ∃ c : F, ∀ y, l y = 0 → g y = c • (f y • z) := by
  by_cases zero : f.domRestrict (LinearMap.ker l) = 0
  · refine ⟨0, fun y hy => ?_⟩
    have h : f y = 0 := LinearMap.congr_fun zero ⟨y, hy⟩
    rw [zero_smul]
    exact clean g hg y h (line y hy)
  obtain ⟨a, ha⟩ := unit_value zero
  have fa : f a.val = 1 := ha
  have la : l a.val = 0 := a.property
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (line _ la)
  refine ⟨c, fun y hy => ?_⟩
  have h := clean g hg (y - f y • a.val)
    (by rw [map_sub, map_smul, fa, smul_eq_mul, mul_one, sub_self])
    (line _ (by rw [map_sub, map_smul, hy, la, smul_zero, sub_zero]))
  rw [map_sub, map_smul, ← hc, sub_eq_zero] at h
  exact h.trans (smul_comm _ _ _)

private theorem lifted_column (col : f.smulRight z ∈ A)
    (clean : ∀ g ∈ A, ∀ y, f y = 0 → g y ∈ F ∙ z → g y = 0)
    (l : Y →ₗ[F] F) (hl : l ≠ 0) (w : Z ⧸ (F ∙ z))
    (mem : l.smulRight w ∈ A.map ((F ∙ z).mkQ.compRight F)) :
    ∃ u : Z, (F ∙ z).mkQ u = w ∧ l.smulRight u ∈ A := by
  obtain ⟨g, hg, eq⟩ := mem
  have hv (y : Y) : (F ∙ z).mkQ (g y) = l y • w := LinearMap.congr_fun eq y
  obtain ⟨c, hc⟩ := correction clean hg l (by
    intro y hy
    rw [← ker_mkQ (F ∙ z), LinearMap.mem_ker, hv, hy, zero_smul])
  let t := g - c • f.smulRight z
  have ht : t ∈ A := A.sub_mem hg (smul_mem _ _ col)
  have ker (y : Y) (hy : l y = 0) : t y = 0 := sub_eq_zero.mpr (hc y hy)
  obtain ⟨a, ha⟩ := unit_value hl
  refine ⟨t a, ?_, ?_⟩
  · have zero : (F ∙ z).mkQ z = 0 := by
      rw [← LinearMap.mem_ker, ker_mkQ]
      exact mem_span_singleton_self _
    change (F ∙ z).mkQ (g a - c • (f a • z)) = w
    rw [map_sub, map_smul, map_smul, zero, smul_zero, smul_zero, sub_zero, hv, ha, one_smul]
  · have eqt : l.smulRight (t a) = t := by
      ext y
      have h := ker (y - l y • a) (by rw [map_sub, map_smul, ha, smul_eq_mul, mul_one, sub_self])
      rw [map_sub, map_smul, sub_eq_zero] at h
      exact h.symm
    rw [eqt]
    exact ht

/-- Lift all quotient directions simultaneously, by independent changes of
their input and output representatives. No choices of complements are needed. -/
theorem split_line (T : Y →ₗ[F] V →ₗ[F] Z) (hz : z ≠ 0) (hf : f ≠ 0)
    (col : f.smulRight z ∈ LinearMap.range T.flip)
    (clean : ∀ g ∈ LinearMap.range T.flip, ∀ y, f y = 0 → g y ∈ F ∙ z → g y = 0)
    (diag : Diagonal (project T (F ∙ z))) : Diagonal T := by
  let A := LinearMap.range T.flip
  let q := (F ∙ z).mkQ
  let Q : (Y →ₗ[F] Z) →ₗ[F] (Y →ₗ[F] Z ⧸ (F ∙ z)) := q.compRight F
  have zero : q z = 0 := by
    change (F ∙ z).mkQ z = 0
    rw [← LinearMap.mem_ker, ker_mkQ]
    exact mem_span_singleton_self _
  obtain ⟨ι, _, w, l, hw, hl, cols⟩ := diag
  have quotient : A.map Q = span F (Set.range fun i => (l i).smulRight (w i)) := by
    rw [← cols]
    exact (LinearMap.range_comp T.flip Q).symm
  have lifts (i : ι) : ∃ u, q u = w i ∧ (l i).smulRight u ∈ A := by
    apply lifted_column col clean _ (hl i)
    change (l i).smulRight (w i) ∈ A.map Q
    rw [quotient]
    exact subset_span (Set.mem_range_self i)
  choose u hu mem using lifts
  let b : Option ι → Z := fun i => i.elim z u
  let p : Option ι → Y →ₗ[F] F := fun i => i.elim f l
  let R := span F (Set.range fun i => (p i).smulRight (b i))
  refine ⟨Option ι, inferInstance, b, p, ?_, ?_, ?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    rw [Fintype.sum_option] at hc
    change c none • z + ∑ i, c (some i) • u i = 0 at hc
    have eq := congrArg q hc
    simp only [map_add, map_sum, map_smul, zero, smul_zero, zero_add, hu, map_zero] at eq
    have h := Fintype.linearIndependent_iff.mp hw (fun i => c (some i)) eq
    rintro (_ | i)
    · simp only [h, zero_smul, Finset.sum_const_zero, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right hz
    · exact h i
  · rintro (_ | i)
    · exact hf
    · exact hl i
  · have le : R ≤ A := by
      apply span_le.mpr
      rintro _ ⟨(_ | i), rfl⟩
      · exact col
      · exact mem i
    have proj : A.map Q ≤ R.map Q := by
      rw [quotient]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨(l i).smulRight (u i), subset_span ⟨some i, rfl⟩, ?_⟩
      ext y
      change q (l i y • u i) = l i y • w i
      rw [map_smul, hu]
    apply le_antisymm _ le
    intro g hg
    obtain ⟨t, ht, eq⟩ := proj (show Q g ∈ A.map Q from ⟨g, hg, rfl⟩)
    have line (y : Y) (_ : (0 : Y →ₗ[F] F) y = 0) : (g - t) y ∈ F ∙ z := by
      rw [← ker_mkQ (F ∙ z), LinearMap.mem_ker]
      change Q (g - t) y = 0
      rw [map_sub, eq, sub_self, LinearMap.zero_apply]
    obtain ⟨c, hc⟩ := correction clean (A.sub_mem hg (le ht)) 0 line
    have e : g - t = c • f.smulRight z := LinearMap.ext fun y => hc y rfl
    have residual : g - t ∈ R := by
      rw [e]
      exact smul_mem _ _ (subset_span ⟨none, rfl⟩)
    exact (sub_add_cancel g t) ▸ R.add_mem residual ht
end Split

variable [FiniteDimensional F V] [FiniteDimensional F Z] [Fintype F] [Fintype Y]

theorem diagonalize {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    (T : Y →ₗ[F] V →ₗ[F] Z) (h : Sharp T) : Diagonal T := by
  by_cases zero : T = 0
  · subst T
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, ?_, fun i => i.elim, ?_⟩
    · exact Fintype.linearIndependent_iff.mpr fun _ _ i => i.elim
    · have eq : (0 : Y →ₗ[F] V →ₗ[F] Z).flip = 0 := rfl
      rw [eq, LinearMap.range_zero, Set.range_eq_empty, span_empty]
  obtain ⟨v, z, f, hz, hf, hv⟩ := single_column T h zero
  have col : f.smulRight z ∈ LinearMap.range T.flip := ⟨v, LinearMap.ext hv⟩
  obtain ⟨hs, cost, clean⟩ := line_projection T (binary T h zero) h hz hf col
  have lt : ncRank (project T (F ∙ z)) < ncRank T := by omega
  exact split_line T hz hf col clean (diagonalize (project T (F ∙ z)) hs)
termination_by ncRank T

/-- Theorem 30, for the ground-field family without removing any redundant
input, output, or parameter directions. -/
theorem equality_iff (T : Y →ₗ[F] V →ₗ[F] Z) (nz : T ≠ 0) :
    Fintype.card Y * ncRank T = 2 * (∑ y, finrank F (LinearMap.range (T y))) ↔
      Fintype.card F = 2 ∧ Diagonal T := by
  exact ⟨fun h => ⟨binary T h nz, diagonalize T h⟩, fun h => diagonal_sharp T h.1 h.2⟩

#check line_projection
#print axioms line_projection
#check split_line
#print axioms split_line
#check diagonalize
#print axioms diagonalize
#check equality_iff
#print axioms equality_iff
end SliceCore.Block.JointKernel.Yang
end

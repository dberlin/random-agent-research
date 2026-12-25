module

public import YangSplit

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Yang
open Classical Module Submodule

variable {F V Z Y : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [AddCommGroup Y] [Module F Y]

abbrev jointImage (T : Y →ₗ[F] V →ₗ[F] Z) : Submodule F Z := ⨆ y, LinearMap.range (T y)

/-- Remove exactly the common kernel and unused output dimensions. -/
def reduced (T : Y →ₗ[F] V →ₗ[F] Z) :
    Y →ₗ[F] (V ⧸ LinearMap.ker T.flip) →ₗ[F] jointImage T :=
  let C := (LinearMap.ker T.flip).liftQ T.flip le_rfl
  { toFun := fun y => (C.flip y).codRestrict (jointImage T) (by
      intro x
      obtain ⟨v, rfl⟩ := (LinearMap.ker T.flip).mkQ_surjective x
      exact (le_iSup (fun a => LinearMap.range (T a)) y : LinearMap.range (T y) ≤ _)
        ⟨v, rfl⟩)
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact map_add (C v) a b
    map_smul' := by
      intro a b
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact map_smul (C v) a b }

theorem reduced_apply (T : Y →ₗ[F] V →ₗ[F] Z) (y : Y) (v : V) :
    (reduced T y ((LinearMap.ker T.flip).mkQ v)).val = T y v := rfl

theorem reduced_rank (T : Y →ₗ[F] V →ₗ[F] Z) (y : Y) : rk (reduced T y) = rk (T y) := by
  have eq : (LinearMap.range (reduced T y)).map (jointImage T).subtype =
      LinearMap.range (T y) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨v, rfl⟩ := (LinearMap.ker T.flip).mkQ_surjective x
      exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, ⟨(LinearMap.ker T.flip).mkQ v, rfl⟩, rfl⟩
  unfold rk
  rw [← eq, finrank_map_subtype_eq]

variable [FiniteDimensional F V] [FiniteDimensional F Z]

/-- Push a compression down and pull one back; the minimum cost is unchanged. -/
theorem reduced_cost (T : Y →ₗ[F] V →ₗ[F] Z) : ncRank (reduced T) = ncRank T := by
  let K := LinearMap.ker T.flip
  let B := jointImage T
  have dim := K.finrank_quotient_add_finrank
  apply le_antisymm
  · obtain ⟨U, P, sub, cost⟩ := (ncRank_min T).1
    have bound : ncRank (reduced T) ≤ finrank F (V ⧸ K) - finrank F (U.map K.mkQ) +
        finrank F (P.comap B.subtype) := by
      apply (ncRank_min (reduced T)).2
      refine ⟨U.map K.mkQ, P.comap B.subtype, ?_, rfl⟩
      rintro y _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact sub y ⟨v, hv, rfl⟩
    have d := map_dimension K.mkQ U
    rw [ker_mkQ] at d
    have := finrank_mono (inf_le_right : U ⊓ K ≤ K)
    have db : finrank F (P.comap B.subtype) ≤ finrank F P := by
      rw [← finrank_map_subtype_eq, map_comap_subtype]
      exact finrank_mono inf_le_right
    omega
  · obtain ⟨U, P, sub, cost⟩ := (ncRank_min (reduced T)).1
    have bound : ncRank T ≤ finrank F V - finrank F (U.comap K.mkQ) +
        finrank F (P.map B.subtype) := by
      apply (ncRank_min T).2
      refine ⟨U.comap K.mkQ, P.map B.subtype, ?_, rfl⟩
      rintro y _ ⟨v, hv, rfl⟩
      exact ⟨_, sub y ⟨K.mkQ v, hv, rfl⟩, rfl⟩
    have d := map_dimension K.mkQ (U.comap K.mkQ)
    have le : K ≤ U.comap K.mkQ := by
      intro v hv
      rw [mem_comap, LinearMap.mem_ker.mp (show v ∈ LinearMap.ker K.mkQ by rw [ker_mkQ]; exact hv)]
      exact zero_mem _
    rw [ker_mkQ, map_comap_eq_of_surjective K.mkQ_surjective, inf_eq_right.mpr le] at d
    rw [finrank_map_subtype_eq, ← dim, ← d, Nat.add_sub_add_right, cost] at bound
    exact bound

/-- Diagonalization in actual bases of two square spaces. -/
private theorem bases (T : Y →ₗ[F] V →ₗ[F] Z) (diag : Diagonal T)
    (input : finrank F V = ncRank T) (output : finrank F Z = ncRank T) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι F V) (c : Basis ι F Z) (f : ι → Y →ₗ[F] F),
      (∀ i, f i ≠ 0) ∧ ∀ y i, T y (b i) = f i y • c i := by
  obtain ⟨ι, _, z, f, hz, hf, cols⟩ := diag
  have cost := diagonal_cost T hz hf cols
  have pick (i : ι) : ∃ v, ∀ y, T y v = f i y • z i := by
    have mem : (f i).smulRight (z i) ∈ LinearMap.range T.flip := by
      rw [cols]
      exact subset_span (Set.mem_range_self i)
    obtain ⟨v, hv⟩ := mem
    exact ⟨v, LinearMap.congr_fun hv⟩
  choose v hv using pick
  have li : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a eq i
    obtain ⟨y, hy⟩ := unit_value (hf i)
    have e : ∑ j, (a j * f j y) • z j = 0 := by
      simpa only [map_sum, map_smul, hv, smul_smul, map_zero] using congrArg (T y) eq
    simpa only [hy, mul_one] using Fintype.linearIndependent_iff.mp hz _ e i
  have sv := eq_top_of_finrank_eq ((finrank_span_eq_card li).trans (input.trans cost).symm)
  have sz := eq_top_of_finrank_eq ((finrank_span_eq_card hz).trans (output.trans cost).symm)
  refine ⟨ι, inferInstance, Basis.mk li sv.ge, Basis.mk hz sz.ge, f, hf, fun y i => ?_⟩
  rw [Basis.mk_apply, Basis.mk_apply, hv]

omit [FiniteDimensional F V] [FiniteDimensional F Z] in
private theorem of_bases (T : Y →ₗ[F] V →ₗ[F] Z) {ι : Type}
    (b : Basis ι F V) (c : Basis ι F Z) (f : ι → Y →ₗ[F] F)
    (hf : ∀ i, f i ≠ 0) (eq : ∀ y i, T y (b i) = f i y • c i) [Fintype ι] : Diagonal T := by
  refine ⟨ι, inferInstance, c, f, c.linearIndependent, hf, ?_⟩
  have cols : T.flip ∘ b = fun i => (f i).smulRight (c i) :=
    funext fun i => LinearMap.ext fun y => eq y i
  rw [← cols, Set.range_comp, ← map_span, b.span_eq, Submodule.map_top]

variable [Fintype F] [Fintype Y]

omit [Fintype F] in
private theorem sharp_reduced (T : Y →ₗ[F] V →ₗ[F] Z) : Sharp (reduced T) ↔ Sharp T := by
  simp only [Sharp, reduced_cost, reduced_rank]

/-- Equality forces both reduced dimensions to be the minimum compression
cost. In particular every reduced input subspace expands weakly. -/
theorem reduced_dimensions (T : Y →ₗ[F] V →ₗ[F] Z) (h : Sharp T) :
    finrank F (V ⧸ LinearMap.ker T.flip) = ncRank T ∧ finrank F (jointImage T) = ncRank T ∧
      Price (reduced T) 0 := by
  obtain ⟨input, output⟩ := diagonal_dimensions T (diagonalize T h)
  refine ⟨input, output, ?_⟩
  have p := ncRank_price (reduced T)
  rw [reduced_cost, input, Nat.sub_self] at p
  exact p

/-- Theorem 30 in bases of the actual reduced source and target. Each
entry is an arbitrary nonzero parameter form; repetitions are allowed. -/
theorem equality_bases_iff (T : Y →ₗ[F] V →ₗ[F] Z) (nz : T ≠ 0) :
    Fintype.card Y * ncRank T = 2 * (∑ y, finrank F (LinearMap.range (T y))) ↔
      Fintype.card F = 2 ∧ ∃ (ι : Type) (_ : Fintype ι)
        (b : Basis ι F (V ⧸ LinearMap.ker T.flip)) (c : Basis ι F (jointImage T))
        (f : ι → Y →ₗ[F] F), (∀ i, f i ≠ 0) ∧ ∀ y i, reduced T y (b i) = f i y • c i := by
  constructor
  · intro h
    obtain ⟨input, output, _⟩ := reduced_dimensions T h
    refine ⟨binary T h nz, bases (reduced T) (diagonalize _ ((sharp_reduced T).mpr h)) ?_ ?_⟩
    · exact input.trans (reduced_cost T).symm
    · exact output.trans (reduced_cost T).symm
  · rintro ⟨two, ι, _, b, c, f, hf, eq⟩
    exact (sharp_reduced T).mp (diagonal_sharp _ two (of_bases _ b c f hf eq))

#check reduced_apply
#print axioms reduced_apply
#check reduced_rank
#print axioms reduced_rank
#check reduced_cost
#print axioms reduced_cost
#check reduced_dimensions
#print axioms reduced_dimensions
#check equality_bases_iff
#print axioms equality_bases_iff
end SliceCore.Block.JointKernel.Yang
end

module

public import JointRatio

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Yang
open Classical Module Submodule

variable {F V Z Y : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [AddCommGroup Y] [Module F Y]

abbrev rk (A : V →ₗ[F] Z) := finrank F (LinearMap.range A)

def restrict (T : Y →ₗ[F] V →ₗ[F] Z) (U : Submodule F V) : Y →ₗ[F] U →ₗ[F] Z where
  toFun y := (T y).domRestrict U
  map_add' a b := by rw [map_add]; rfl
  map_smul' a b := by rw [map_smul]; rfl

def project (T : Y →ₗ[F] V →ₗ[F] Z) (B : Submodule F Z) : Y →ₗ[F] V →ₗ[F] Z ⧸ B :=
  (B.mkQ.compRight F).comp T

variable [FiniteDimensional F V] [FiniteDimensional F Z]

omit [FiniteDimensional F Z] in
theorem map_dimension (A : V →ₗ[F] Z) (U : Submodule F V) :
    finrank F (U.map A) + finrank F (U ⊓ LinearMap.ker A : Submodule F V) = finrank F U := by
  have h := (A.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← finrank_map_subtype_eq, map_comap_subtype] at h
  exact h

omit [FiniteDimensional F Z] in
/-- Yang's rank-sum comparison. The kernel of the projected map contains
both kernels on the left, whose intersection is the restricted kernel. -/
theorem rank_sum (D M : V →ₗ[F] Z) :
    rk D + rk (M.domRestrict (LinearMap.ker D)) + rk ((LinearMap.range D).mkQ.comp M) ≤
      rk M + rk (D + M) := by
  have sub : LinearMap.ker M ⊔ LinearMap.ker (D + M) ≤
      LinearMap.ker ((LinearMap.range D).mkQ.comp M) := by
    rw [LinearMap.ker_comp, ker_mkQ]
    apply sup_le
    · intro x hx
      change M x ∈ LinearMap.range D
      rw [LinearMap.mem_ker.mp hx]
      exact zero_mem _
    · intro x hx
      have h := LinearMap.mem_ker.mp hx
      rw [LinearMap.add_apply] at h
      exact ⟨-x, by rw [map_neg, neg_eq_of_add_eq_zero_right h]⟩
  have inter : LinearMap.ker M ⊓ LinearMap.ker (D + M) = LinearMap.ker D ⊓ LinearMap.ker M := by
    ext x
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    constructor
    · rintro ⟨h, g⟩
      exact ⟨by simpa [h] using g, h⟩
    · rintro ⟨h, g⟩
      exact ⟨g, by rw [h, g, add_zero]⟩
  have dim := finrank_sup_add_finrank_inf_eq (LinearMap.ker M) (LinearMap.ker (D + M))
  rw [inter] at dim
  have := finrank_mono sub
  have := map_dimension M (LinearMap.ker D)
  have := D.finrank_range_add_finrank_ker
  have := M.finrank_range_add_finrank_ker
  have := (D + M).finrank_range_add_finrank_ker
  have := ((LinearMap.range D).mkQ.comp M).finrank_range_add_finrank_ker
  unfold rk
  rw [LinearMap.range_domRestrict]
  omega

omit [FiniteDimensional F Z] in
theorem restrict_price (T : Y →ₗ[F] V →ₗ[F] Z) (U : Submodule F V) :
    ncRank T + finrank F U ≤ ncRank (restrict T U) + finrank F V := by
  obtain ⟨P, B, sub, cost⟩ := (ncRank_min (restrict T U)).1
  have h : ncRank T ≤ finrank F V - finrank F (P.map U.subtype) + finrank F B := by
    apply (ncRank_min T).2
    refine ⟨_, B, ?_, rfl⟩
    rintro y _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact sub y ⟨v, hv, rfl⟩
  rw [finrank_map_subtype_eq] at h
  have := P.finrank_le
  have := U.finrank_le
  omega

omit [FiniteDimensional F V] in
theorem project_price (T : Y →ₗ[F] V →ₗ[F] Z) (B : Submodule F Z) :
    ncRank T ≤ ncRank (project T B) + finrank F B := by
  obtain ⟨U, P, sub, cost⟩ := (ncRank_min (project T B)).1
  have h : ncRank T ≤ finrank F V - finrank F U + finrank F (P.comap B.mkQ) := by
    apply (ncRank_min T).2
    refine ⟨U, _, ?_, rfl⟩
    rintro y _ ⟨v, hv, rfl⟩
    exact sub y ⟨v, hv, rfl⟩
  have dim := map_dimension B.mkQ (P.comap B.mkQ)
  rw [map_comap_eq_of_surjective B.mkQ_surjective, ker_mkQ] at dim
  have := finrank_mono (inf_le_right : P.comap B.mkQ ⊓ B ≤ B)
  omega

variable [Fintype Y]

def Sharp (T : Y →ₗ[F] V →ₗ[F] Z) : Prop :=
  Fintype.card Y * ncRank T = 2 * ∑ y, rk (T y)

theorem mean (T : Y →ₗ[F] V →ₗ[F] Z) :
    Fintype.card Y * ncRank T ≤ 2 * ∑ y, rk (T y) := by
  have h := uniform_average T _ (ncRank_price T)
  have b : ncRank T ≤ finrank F V - finrank F (⊥ : Submodule F V) + finrank F (⊥ : Submodule F Z) :=
    (ncRank_min T).2 ⟨⊥, ⊥, fun _ => by simp, rfl⟩
  simp only [finrank_bot, Nat.sub_zero, Nat.add_zero] at b
  rw [Nat.mul_sub] at h
  have := Nat.mul_le_mul_left (Fintype.card Y) b
  unfold rk
  omega

/-- Both smaller spaces are extremal, and the rank comparison is exact for
all parameters, not only on average. No reduction hypotheses are needed. -/
theorem descent (T : Y →ₗ[F] V →ₗ[F] Z) (h : Sharp T) (d : Y) :
    let S := restrict T (LinearMap.ker (T d))
    let Q := project T (LinearMap.range (T d))
    Sharp S ∧ Sharp Q ∧ ncRank S + rk (T d) = ncRank T ∧
      ncRank Q + rk (T d) = ncRank T ∧
      ∀ y, rk (T d) + rk (S y) + rk (Q y) = rk (T y) + rk (T (d + y)) := by
  intro S Q
  have a : ncRank T ≤ ncRank S + rk (T d) := by
    have h₁ := restrict_price T (LinearMap.ker (T d))
    have h₂ : rk (T d) + finrank F (LinearMap.ker (T d)) = finrank F V :=
      (T d).finrank_range_add_finrank_ker
    unfold S
    omega
  have b : ncRank T ≤ ncRank Q + rk (T d) := project_price T _
  have cmp (y : Y) (_ : y ∈ Finset.univ) :
      rk (T d) + rk (S y) + rk (Q y) ≤ rk (T y) + rk (T (d + y)) := by
    rw [map_add]
    exact rank_sum (T d) (T y)
  have agg := Finset.sum_le_sum cmp
  have shift : ∑ y, rk (T (d + y)) = ∑ y, rk (T y) :=
    Equiv.sum_comp (Equiv.addLeft d) (fun y => rk (T y))
  have sa := Nat.mul_le_mul_left (Fintype.card Y) a
  have sb := Nat.mul_le_mul_left (Fintype.card Y) b
  have ms := mean S
  have mq := mean Q
  unfold Sharp at h
  have exactSum := agg
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, shift] at agg
  rw [Nat.mul_add] at sa sb
  refine ⟨by unfold Sharp; omega, by unfold Sharp; omega, ?_, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y))
    rw [Nat.mul_add]
    omega
  · apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y))
    rw [Nat.mul_add]
    omega
  · have eq := (Finset.sum_eq_sum_iff_of_le cmp).mp (le_antisymm exactSum (by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, shift]
      omega))
    exact fun y => eq y (Finset.mem_univ _)

omit [FiniteDimensional F V] in
theorem rk_zero_iff (A : V →ₗ[F] Z) : rk A = 0 ↔ A = 0 :=
  Submodule.finrank_eq_zero.trans LinearMap.range_eq_bot

/-- Descent to a single nonzero column. If no nonzero member has a
nontrivial restriction, all nonzero members have the same kernel. Both
descendants then have zero mean, so the rank sum leaves just one member. -/
theorem single_column {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Y →ₗ[F] V →ₗ[F] Z) (h : Sharp T) (nz : T ≠ 0) :
    ∃ (v : V) (z : Z) (f : Y →ₗ[F] F), z ≠ 0 ∧ f ≠ 0 ∧ ∀ y, T y v = f y • z := by
  by_cases split : ∃ d, T d ≠ 0 ∧ restrict T (LinearMap.ker (T d)) ≠ 0
  · obtain ⟨d, hd, hs⟩ := split
    obtain ⟨hS, _, cost, _⟩ := descent T h d
    have lt : ncRank (restrict T (LinearMap.ker (T d))) < ncRank T := by
      have := mt (rk_zero_iff _).mp hd
      omega
    obtain ⟨v, z, f, hz, hf, hv⟩ := single_column (restrict T (LinearMap.ker (T d))) hS hs
    exact ⟨v.val, z, f, hz, hf, hv⟩
  push Not at split
  obtain ⟨d, hd⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr nz)
  change T d ≠ 0 at hd
  have cost (a : Y) (ha : T a ≠ 0) : rk (T a) = ncRank T := by
    obtain ⟨hS, _, e, _⟩ := descent T h a
    unfold Sharp at hS
    have zero : ncRank (restrict T (LinearMap.ker (T a))) = 0 := by
      apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := Y))
      rw [hS, split a ha]
      simp [rk]
    omega
  obtain ⟨_, hQ, _, e, cmp⟩ := descent T h d
  have q0 : ncRank (project T (LinearMap.range (T d))) = 0 := by
    have := cost d hd
    omega
  unfold Sharp at hQ
  rw [q0, Nat.mul_zero] at hQ
  have all : ∀ y, T y = 0 ∨ T y = -T d := by
    intro y
    by_cases hy : T y = 0
    · exact Or.inl hy
    have qp : rk (project T (LinearMap.range (T d)) y) = 0 :=
      (Finset.sum_eq_zero_iff.mp (show ∑ i, rk (project T (LinearMap.range (T d)) i) = 0 by
        omega)) y (Finset.mem_univ _)
    have a := cmp y
    rw [split d hd, LinearMap.zero_apply, (rk_zero_iff _).mpr rfl, qp, cost d hd, cost y hy] at a
    have zero : T (d + y) = 0 := (rk_zero_iff _).mp (by omega)
    rw [map_add] at zero
    exact Or.inr (neg_eq_of_add_eq_zero_right zero).symm
  obtain ⟨v, hv⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr hd)
  change T d v ≠ 0 at hv
  let z := T d v
  obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton F Z z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (smul_left_injective F hv))
  have gz : g z = 1 := by
    simpa using LinearMap.congr_fun hg 1
  refine ⟨v, z, g.comp (T.flip v), hv, ?_, ?_⟩
  · intro e
    have one : g z = 0 := LinearMap.congr_fun e d
    exact one_ne_zero (gz.symm.trans one)
  · intro y
    change T y v = g (T y v) • z
    rcases all y with hy | hy
    · simp [hy]
    · rw [hy, LinearMap.neg_apply, map_neg, gz, neg_smul, one_smul]
termination_by ncRank T

/-- If there were two distinct nonzero scalars, multiplication by the
second would produce a second nonzero member with the same kernel and image. -/
theorem binary [Fintype F] (T : Y →ₗ[F] V →ₗ[F] Z) (h : Sharp T) (nz : T ≠ 0) :
    Fintype.card F = 2 := by
  obtain ⟨d, hd⟩ := not_forall.mp (mt LinearMap.ext_iff.mpr nz)
  change T d ≠ 0 at hd
  have all (a : F) (ha : a ≠ 0) : a = -1 := by
    have cmp := (descent T h d).2.2.2.2 (a • d)
    have s0 : restrict T (LinearMap.ker (T d)) (a • d) = 0 := by
      ext v
      change T (a • d) v.val = 0
      rw [map_smul, LinearMap.smul_apply, LinearMap.mem_ker.mp v.property, smul_zero]
    have q0 : project T (LinearMap.range (T d)) (a • d) = 0 := by
      ext v
      change (LinearMap.range (T d)).mkQ (T (a • d) v) = 0
      rw [map_smul, LinearMap.smul_apply, ← LinearMap.mem_ker, ker_mkQ]
      exact smul_mem _ _ ⟨v, rfl⟩
    have eq : rk (T (a • d)) = rk (T d) := by
      unfold rk
      rw [map_smul, LinearMap.range_smul _ _ ha]
    rw [s0, q0, (rk_zero_iff _).mpr rfl, (rk_zero_iff _).mpr rfl, eq] at cmp
    have zero : T (d + a • d) = 0 := (rk_zero_iff _).mp (by omega)
    rw [map_add, map_smul, ← show (1 + a) • T d = T d + a • T d by rw [add_smul, one_smul],
      smul_eq_zero] at zero
    exact (neg_eq_of_add_eq_zero_right (zero.resolve_right hd)).symm
  have univ : (Finset.univ : Finset F) = {0, -1} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact or_iff_not_imp_left.mpr (all a)
  rw [← Finset.card_univ, univ, Finset.card_pair (by simp)]

#check map_dimension
#print axioms map_dimension
#check rank_sum
#print axioms rank_sum
#check restrict_price
#print axioms restrict_price
#check project_price
#print axioms project_price
#check mean
#print axioms mean
#check descent
#print axioms descent
#check rk_zero_iff
#print axioms rk_zero_iff
#check single_column
#print axioms single_column
#check binary
#print axioms binary
end SliceCore.Block.JointKernel.Yang
end

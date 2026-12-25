module

public import CliqueRelations

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial Classical
variable {k σ J : Type} [Field k] {t : ℕ}
local notation "P" => MvPolynomial σ k
local notation "K" => FractionRing (MvPolynomial σ k)

/-- Specialize precisely one row to independent scalars. Evaluation of the
remaining variables in the same field recovers the original polynomial. -/
private theorem specialize (y : Fin (t+1) → J → σ)
    (inj : Function.Injective (Function.uncurry y)) :
    ∃ (s : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) (u : J → K),
      (∀ j, s (X (y 0 j)) = C (u j)) ∧ (∀ i : Fin t, ∀ j, s (X (y i.succ j)) = X (y i.succ j)) ∧
      ∀ p : P, p ≠ 0 → s (MvPolynomial.map (algebraMap k K) p) ≠ 0 := by
  let q := algebraMap P K
  let z := fun a : σ => q (X a)
  let f := fun a : σ => if a ∈ Set.range (y 0) then C (z a) else X a
  let s : MvPolynomial σ K →ₐ[K] MvPolynomial σ K := aeval f
  refine ⟨s, z ∘ y 0, ?_, ?_, ?_⟩
  · intro j
    rw [show s = aeval f from rfl, aeval_X]
    exact ite_eq_left ⟨j,rfl⟩
  · intro i j
    rw [show s = aeval f from rfl, aeval_X]
    apply ite_eq_right
    rintro ⟨j',e⟩
    have h : (0,j') = (i.succ,j) := inj e
    exact i.succ_ne_zero (congrArg Prod.fst h).symm
  have eq : (eval z).comp (s.toRingHom.comp (MvPolynomial.map (algebraMap k K))) = q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_C, s, aeval_C, MvPolynomial.algebraMap_eq, eval_C]
      exact IsScalarTower.algebraMap_apply k P K c
    intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, s, aeval_X]
    dsimp only [f]
    split <;> simp only [eval_C,eval_X,z]
  intro p hp hz
  apply hp
  apply IsFractionRing.injective P K
  change q p = _
  rw [← eq, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, hz, map_zero, map_zero]

variable [Fintype J]

/-- Differentiate before specializing, keeping the coefficients `u` fixed. -/
private theorem gradient (z : J → σ) (inj : Function.Injective z) (s : P →ₐ[k] P)
    (u : J → k) (hz : ∀ j, s (X (z j)) = C (u j)) (f : J → P)
    (eq : ∑ j, X (z j) * f j = 0) :
    s (∑ j, u j • f j) = 0 ∧ ∀ i, -s (pderiv (z i) (∑ j, u j • f j)) = s (f i) := by
  constructor
  · simpa only [map_sum, map_mul, hz, map_zero, smul_eq_C_mul, aeval_C,
      show ∀ a : k, s (C a) = C a from s.commutes] using congrArg s eq
  intro i
  have h := congrArg s (congrArg (pderiv (z i)) eq)
  have dx (j : J) : pderiv (z i) (X (z j) : P) = if j = i then 1 else 0 := by
    simp only [pderiv_X, Pi.single_apply, inj.eq_iff]
  simp only [map_sum, pderiv_mul, dx, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_add, map_mul, hz, map_zero] at h
  rw [neg_eq_iff_add_eq_zero, add_comm]
  simp only [map_sum, smul_eq_C_mul, pderiv_C_mul, map_mul,
    show ∀ a : k, s (C a) = C a from s.commutes]
  exact h

/-- Decompose relation rank into the part over the specialization kernel
and an image bounded both by the shorter system and by the kernel rank. -/
theorem split_row (y : Fin (t+1) → J → σ) (inj : Function.Injective (Function.uncurry y))
    (D : Submodule k P) [FiniteDimensional k D] (pos : 0 < finrank k D) :
    ∃ H B : Submodule K (MvPolynomial σ K), FiniteDimensional K H ∧ FiniteDimensional K B ∧
      0 < finrank K B ∧ finrank K H + finrank K B ≤ finrank k D ∧
      finrank k (relations y D) ≤ finrank K (relations y H) +
        min (finrank K H) (finrank K (relations (fun i : Fin t => y i.succ) B)) := by
  obtain ⟨s,u,hz,hy,survive⟩ := specialize (k := k) y inj
  obtain ⟨U,fin,du,inc,dr⟩ := extend_space K y D
  let L := s.toLinearMap
  let F := L.compLeft J
  let H := U ⊓ L.ker
  let B := U.map L
  let R := relations y U
  have hf : FiniteDimensional K H := Submodule.finiteDimensional_of_le (show H ≤ U from inf_le_left)
  have bp : 0 < finrank K B := by
    by_contra! h
    have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    apply pos.ne'
    apply Submodule.finrank_eq_zero.mpr
    apply D.eq_bot_iff.mpr
    intro p hp
    by_contra np
    exact survive p np ((B.eq_bot_iff.mp bot) _ ⟨_,inc p hp,rfl⟩)
  refine ⟨H,B,hf,inferInstance,bp,?_,dr.trans ?_⟩
  · rw [add_comm]
    exact (rank_split U L).le.trans du
  have kerle : R ⊓ F.ker ≤ relations y H := by
    intro f hf'
    exact ⟨fun j => ⟨hf'.1.1 j,congrFun (LinearMap.mem_ker.mp hf'.2) j⟩,hf'.1.2⟩
  have imle : R.map F ≤ relations (fun i : Fin t => y i.succ) B := by
    rintro _ ⟨f,hf',rfl⟩
    refine ⟨fun j => ⟨_,hf'.1 j,rfl⟩, fun i => ?_⟩
    change ∑ j, X (y i.succ j) * s (f j) = 0
    simpa only [map_sum, map_mul, hy, map_zero] using congrArg s (hf'.2 i.succ)
  let G : MvPolynomial σ K →ₗ[K] (J → MvPolynomial σ K) :=
    LinearMap.pi fun j => -(L.comp (pderiv (y 0 j)).toLinearMap)
  have grad : R.map F ≤ H.map G := by
    rintro _ ⟨f,hf',rfl⟩
    have zi : Function.Injective (y 0) := fun a b e =>
      congrArg Prod.snd (inj (show Function.uncurry y (0,a) = Function.uncurry y (0,b) from e))
    obtain ⟨zero,der⟩ := gradient (y 0) zi s u hz f (hf'.2 0)
    exact ⟨_,⟨U.sum_mem (fun j _ => U.smul_mem _ (hf'.1 j)),zero⟩, funext der⟩
  rw [show relations y U = R from rfl, ← rank_split R F, add_comm]
  exact Nat.add_le_add (finrank_mono kerle) (le_min
    ((finrank_mono grad).trans (Submodule.finrank_map_le _ _)) (finrank_mono imle))

#check split_row
#print axioms split_row
end SliceCore.Block.JointKernel.Clique

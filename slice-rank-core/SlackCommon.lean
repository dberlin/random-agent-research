module

public import SlackHigh
public import SlackResidual

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackInterior
open Module Submodule JointKernel Rectangular.Slack

variable {K X Y H J : Type} [Field K] [Fintype X]

/-- A rowwise zero test stays zero after any linear change of the row axis,
including a quotient defined separately for each system. -/
theorem rowwise_zero {U V : Type} (P : (X → K) →ₗ[K] (U → K))
    (Q : (Y → K) →ₗ[K] (V → K)) (M : X → Y → K) (zero : ∀ x, Q (M x) = 0) :
    ∀ u, Q (fun y => P (fun x => M x y) u) = 0 := by
  intro u
  funext v
  have col : colOutput ((LinearMap.proj v).comp Q) M = 0 :=
    funext fun x => congrFun (zero x) v
  have eq := colOutput_compressPair P Q (LinearMap.proj v) M
  rw [col, map_zero] at eq
  exact congrFun eq u

variable [Fintype Y] [Finite J]

/-- Use all columns to witness detection. The row map in the common
rectangle can then be discarded without losing injectivity. -/
theorem common_rowwise_readings {D : ℕ} (S : Subfield K) [Infinite S]
    (W : J → Submodule K (X → Y → K)) (dim : ∀ j, finrank K (W j) ≤ D) :
    ∃ Q : (Y → K) →ₗ[K] (Fin D → K),
      (∀ v : Y → K, (∀ y, v y ∈ S) → ∀ i, Q v i ∈ S) ∧
      ∀ j, Set.InjOn (Q.compLeft X) (W j) := by
  let e := (Fintype.equivFin Y).symm
  have tests (j) : ∃ (r : Fin 0 → Dual K (X → K))
      (c : Fin (Fintype.card Y) → Dual K (Y → K)), Detects (W j) r c := by
    refine ⟨0,fun i => LinearMap.proj (e i),fun M _ _ hc => ?_⟩
    funext x y
    obtain ⟨i,rfl⟩ := e.surjective y
    exact congrFun (hc i) x
  obtain ⟨P,Q,_,base,sep⟩ := common_rectangle S W _ _ dim tests
  refine ⟨Q,base,fun j M hm N hn eq => ?_⟩
  have zero : Q.compLeft X (M - N) = 0 := by rw [map_sub,eq,sub_self]
  apply (sep j).1 hm hn
  rw [← sub_eq_zero, ← map_sub]
  exact funext (rowwise_zero P Q (M - N) (congrFun zero))

variable {n m q r : ℕ} {I V Z : Type} [Fintype I] [DecidableEq I] [Fintype H]
  {A : Finset I} {t : J → ℕ} {σ : I ≃ Fin n}
  (S : Subfield K) [Infinite S] (B : Layout I V X Y Z m)
  (G : ∀ j, System A V K (t j)) (z : H → Fin m → Z)

/-- Neither axis allowed: one scalar compression of the whole interior
separates every system, at the largest individual dimension bound. -/
theorem simultaneous_neither (hn : 3 ≤ n) (hq : 0 < q) (size : ∀ j, t j ≤ q)
    (two : ∀ j i, ((G j).D i).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ) :
    ∃ R : (X × Y × H → K) →ₗ[K] (Fin (Widths.neither q n) → K),
      (∀ u : X × Y × H → K, (∀ p, u p ∈ S) → ∀ i, R u i ∈ S) ∧
      ∀ j, ∀ T ∈ (G j).space, R (fun p => B.fibre T (z p.2.2) p.1 p.2.1) = 0 →
        ∀ h, B.fibre T (z h) = 0 := by
  obtain ⟨R,base,inj⟩ := common_high_readings S (fun j => B.flattened (G j) z)
    (fun j => B.neither_dimension (G j) z hn hq (size j) (two j) align fit)
  refine ⟨R,base,fun j T mem zero h => ?_⟩
  have eq := inj j (B.mem_flattened (G j) z mem) (zero_mem _) (zero.trans (map_zero R).symm)
  exact funext fun x => funext fun y => congrFun eq (x,y,h)

/-- Only the row axis allowed: after the common detecting columns vanish,
the same complementary map works on every row of every system. -/
theorem simultaneous_one (hn : 3 ≤ n) (hq : 0 < q) (size : ∀ j, t j ≤ q)
    (two : ∀ j i, ((G j).D i).card + 2 ≤ n) (align : B.Aligned σ) (fit : B.Within z q σ)
    (c : Fin r → Dual K (Y → K))
    (detect : ∀ j, Detects (B.localPair (G j)) (0 : Fin 0 → _) c) :
    ∃ Q : (Y × H → K) →ₗ[K] (Fin (Widths.remote q n) → K),
      (∀ v : Y × H → K, (∀ p, v p ∈ S) → ∀ i, Q v i ∈ S) ∧
      ∀ j, ∀ T ∈ (G j).space, (∀ h i, colOutput (c i) (B.fibre T (z h)) = 0) →
        (∀ x, Q (B.readBox z T x) = 0) → ∀ h, B.fibre T (z h) = 0 := by
  obtain ⟨Q,base,inj⟩ := common_rowwise_readings S (fun j => B.residual (G j) z c)
    (fun j => B.one_dimension (G j) z hn hq (size j) (two j) align fit (detect j))
  refine ⟨Q,base,fun j T mem cols zero h => ?_⟩
  have eq := inj j (B.mem_residual (G j) z mem cols) (zero_mem _)
    ((funext zero).trans (map_zero (Q.compLeft X)).symm)
  exact funext fun x => funext fun y => congrFun (congrFun eq x) (y,h)

#check rowwise_zero
#print axioms rowwise_zero
#check common_rowwise_readings
#print axioms common_rowwise_readings
#check simultaneous_neither
#print axioms simultaneous_neither
#check simultaneous_one
#print axioms simultaneous_one
end SliceCore.Block.SlackInterior

module

public import JointFinish

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y A B : Type} [Field F] {s t : ℕ}

/-- The vector of values of a column test, one for each row. -/
def colOutput (c : Dual F (Y → F)) : (X → Y → F) →ₗ[F] (X → F) :=
  c.compLeft X

/-- The vector of values of a row test, one for each column. -/
def rowOutput (r : Dual F (X → F)) : (X → Y → F) →ₗ[F] (Y → F) :=
  LinearMap.pi fun y => r.comp (colOutput (X := X) (LinearMap.proj y))

/-- Apply `P` to the columns and `Q` to the resulting rows. -/
def compressPair (P : (X → F) →ₗ[F] (A → F)) (Q : (Y → F) →ₗ[F] (B → F)) :
    (X → Y → F) →ₗ[F] (A → B → F) :=
  LinearMap.pi fun a => Q.comp (rowOutput ((LinearMap.proj a).comp P))

/-- No pairing or equality of the two list lengths is required. -/
def Detects (W : Submodule F (X → Y → F)) (r : Fin s → Dual F (X → F))
    (c : Fin t → Dual F (Y → F)) : Prop :=
  ∀ M ∈ W, (∀ i, rowOutput (r i) M = 0) → (∀ j, colOutput (c j) M = 0) → M = 0

private theorem exchange [Fintype X] (r : Dual F (X → F)) (c : Dual F (Y → F))
    (M : X → Y → F) :
    r (fun x => c (M x)) = c (fun y => r (fun x => M x y)) := by
  obtain ⟨u,hu⟩ := coefficients r
  simp_rw [hu]
  rw [show (fun y => ∑ x, u x * M x y) = ∑ x, u x • M x by
    funext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  simp only [map_sum, map_smul, smul_eq_mul]

section Corrections

variable [Fintype X] [Fintype Y]

private theorem matrix_coefficients (L : Dual F (X → Y → F)) :
    ∃ u : X → Y → F, ∀ M, L M = ∑ x, ∑ y, u x y * M x y := by
  choose u hu using fun x => coefficients
    (L.comp (LinearMap.single F (fun _ : X => Y → F) x))
  refine ⟨u,fun M => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single M, map_sum]
  exact Finset.sum_congr rfl fun x _ => hu x (M x)

/-- A linear combination of all the readings uses only one separable
summand per test, even when all its output coordinates are used. -/
private theorem reading_coefficients (r : Fin s → Dual F (X → F))
    (c : Fin t → Dual F (Y → F)) (L : Dual F ((Fin s → Y → F) × (Fin t → X → F))) :
    ∃ (a : Fin (s + t) → X → F) (b : Fin (s + t) → Y → F), ∀ M : X → Y → F,
      L (fun i => rowOutput (r i) M, fun j => colOutput (c j) M) =
        ∑ k, ∑ x, ∑ y, a k x * b k y * M x y := by
  choose u hu using fun i => coefficients (r i)
  choose v hv using fun j => coefficients (c j)
  obtain ⟨a,ha⟩ := matrix_coefficients (L.comp (LinearMap.inl F _ _))
  obtain ⟨b,hb⟩ := matrix_coefficients (L.comp (LinearMap.inr F _ _))
  refine ⟨Fin.append u b, Fin.append a v, fun M => ?_⟩
  have split (R : Fin s → Y → F) (C : Fin t → X → F) :
      L (R,C) = (∑ i, ∑ y, a i y * R i y) + ∑ j, ∑ x, b j x * C j x := by
    rw [← ha, ← hb]
    change L (R,C) = L (R,0) + L (0,C)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [split, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change a i y * r i (fun x => M x y) = _
    rw [hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, mul_comm (a i y)]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    change b j x * c j (M x) = _
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

/-- Arbitrary detecting lists suffice, over any field, including when
one of the lists is empty. The same retraction corrects every coordinate. -/
theorem detected_corrections (W : Submodule F (X → Y → F))
    (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F)) (detect : Detects W r c) :
    ∃ C : X × Y → Dual F (X → Y → F), span F (Set.range C) = W.dualAnnihilator ∧
      ∀ p, ∃ D : Matrix X Y F, D.rank ≤ 1 + s + t ∧
        ∀ M, C p M = ∑ x, ∑ y, D x y * M x y := by
  let E := (LinearMap.pi fun i => rowOutput (Y := Y) (r i)).prod
    (LinearMap.pi fun j => colOutput (X := X) (c j))
  have inj : LinearMap.ker (E.domRestrict W) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => Subtype.ext ?_
    have h : E M.val = 0 := LinearMap.mem_ker.mp hM
    exact detect M M.property (fun i => congrFun (congrArg Prod.fst h) i)
      (fun j => congrFun (congrArg Prod.snd h) j)
  obtain ⟨g,hg⟩ := (E.domRestrict W).exists_leftInverse_of_injective inj
  refine ⟨_,corrected_span W (g.comp E) (fun M => DFunLike.congr_fun hg M),fun p => ?_⟩
  obtain ⟨a,b,h⟩ := reading_coefficients r c ((coord p).comp (W.subtype.comp g))
  obtain ⟨D,rank,eq⟩ := correction_matrix p a b
  refine ⟨D,by omega,fun M => ?_⟩
  exact (congrArg (M p.1 p.2 - ·) (h M)).trans (eq M)

end Corrections

section Compression

variable (W : Submodule F (X → Y → F)) (P : (X → F) →ₗ[F] (A → F))
  (Q : (Y → F) →ₗ[F] (B → F))

theorem rowOutput_compressPair [Fintype A] (r : Dual F (A → F)) (M : X → Y → F) :
    rowOutput r (compressPair P Q M) = Q (rowOutput (r.comp P) M) := by
  funext b
  exact exchange r ((LinearMap.proj b).comp Q) (fun a y => P (fun x => M x y) a)

theorem colOutput_compressPair [Fintype X] (c : Dual F (B → F)) (M : X → Y → F) :
    colOutput c (compressPair P Q M) = P (colOutput (c.comp Q) M) := by
  funext a
  exact (exchange ((LinearMap.proj a).comp P) (c.comp Q) M).symm

variable [Fintype X] [Fintype A]
  (r : Fin s → Dual F (X → F)) (c : Fin t → Dual F (Y → F))
  (r' : Fin s → Dual F (A → F)) (c' : Fin t → Dual F (B → F))
  (detect : Detects W r c)
  (hr : ∀ i, r i = (r' i).comp P) (hc : ∀ j, c j = (c' j).comp Q)
  (hQ : ∀ i, Set.InjOn Q (W.map (rowOutput (r i))))
  (hP : ∀ j, Set.InjOn P (W.map (colOutput (c j))))

include detect hr hc hQ hP in
/-- Injectivity is needed only on each individual output space. The
compressed tests detect the image and no dimension of `W` is lost. -/
theorem restricted_detection :
    Detects (W.map (compressPair P Q)) r' c' ∧ Set.InjOn (compressPair P Q) W := by
  have lift (M : X → Y → F) (hM : M ∈ W)
      (R : ∀ i, rowOutput (r' i) (compressPair P Q M) = 0)
      (C : ∀ j, colOutput (c' j) (compressPair P Q M) = 0) : M = 0 := by
    apply detect M hM
    · intro i
      apply hQ i (show rowOutput (r i) M ∈ W.map _ from ⟨M,hM,rfl⟩) (Submodule.zero_mem _)
      rw [map_zero, hr, ← rowOutput_compressPair]
      exact R i
    · intro j
      apply hP j (show colOutput (c j) M ∈ W.map _ from ⟨M,hM,rfl⟩) (Submodule.zero_mem _)
      rw [map_zero, hc, ← colOutput_compressPair]
      exact C j
  constructor
  · rintro _ ⟨M,hM,rfl⟩ R C
    rw [lift M hM R C, map_zero]
  · intro M hM N hN eq
    have zero : compressPair P Q (M - N) = 0 := by rw [map_sub, eq, sub_self]
    exact sub_eq_zero.mp (lift _ (W.sub_mem hM hN)
      (fun i => by rw [zero, map_zero]) (fun j => by rw [zero, map_zero]))

include detect hr hc hQ hP in
/-- On the compressed rectangle the annihilator still has spanning
tests of rank at most one plus the original row and column budgets. -/
theorem restricted_corrections [Fintype B] :
    ∃ C : A × B → Dual F (A → B → F),
      span F (Set.range C) = (W.map (compressPair P Q)).dualAnnihilator ∧
      ∀ p, ∃ D : Matrix A B F, D.rank ≤ 1 + s + t ∧
        ∀ M, C p M = ∑ a, ∑ b, D a b * M a b :=
  detected_corrections _ r' c' (restricted_detection W P Q r c r' c' detect hr hc hQ hP).1

end Compression

#check restricted_detection
#print axioms restricted_detection
#check detected_corrections
#print axioms detected_corrections
#check restricted_corrections
#print axioms restricted_corrections

end SliceCore.Block.JointKernel

module
public import CornerProducts
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule Filter MvPolynomial

variable {K W J T P : Type} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}

/-- Density on the dual of the local basis plus one extra form, in the coordinates
of that very family. The empty local list is allowed. -/
def DenseExtra (test : W →ₗ[K] MvPolynomial P K) (S : J → W) (w : W) : Prop :=
  ∀ p : MvPolynomial (Option J) K, p ≠ 0 → ∃ z : P → K,
    eval (fun i => eval z (test (i.elim w S))) p ≠ 0

theorem DenseExtra.transcendental {test : W →ₗ[K] MvPolynomial P K} {S : J → W} {w : W}
    (h : DenseExtra test S w) :
    Transcendental (Algebra.adjoin K (Set.range (test ∘ S))) (test w) := by
  let x (i : Option J) := test (i.elim w S)
  have hi : AlgebraicIndependent K x := by
    refine algebraicIndependent_iff.mpr fun p hp => ?_
    by_contra ne
    obtain ⟨z,hz⟩ := h p ne
    have eq := congrArg (aeval z : MvPolynomial P K →ₐ[K] K) hp
    rw [comp_aeval_apply, map_zero] at eq
    exact hz eq
  have ht := hi.transcendental_adjoin (i := none) (s := Set.range some) (by simp)
  rw [← Set.range_comp] at ht
  exact ht

/-- Realize a full minor by an actual test parameter from the given polynomial
family. The local correction is supplied in the low tensor space, before testing. -/
theorem test_full_rank [Infinite K] [FiniteDimensional K W] (hn : 0 < n)
    (f : Filter T) [f.NeBot] (v : T → Fin n → K) (hav : Avoids f v)
    (test : W →ₗ[K] MvPolynomial P K) (S : J → W) (w : T → W)
    (hdense : ∀ t, DenseExtra test S (w t)) (C : T → Fin n → W)
    (hloc : ∀ t i, v t i • w t - C t i ∈ span K (Set.range S)) :
    ∃ (a : Fin n → T) (z : P → K), LinearIndependent K (v ∘ a) ∧
      (Matrix.of fun i j => eval z (test (C (a j) i))).rank = n := by
  let R := Algebra.adjoin K (Set.range (test ∘ S))
  have hs : span K (Set.range S) ≤ R.toSubmodule.comap test := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin (show test (S j) ∈ Set.range (test ∘ S) from ⟨j,rfl⟩)
  have hfin : span K (Set.range (test ∘ w)) ≤ LinearMap.range test := by
    apply span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact ⟨w t,rfl⟩
  let := Submodule.finiteDimensional_of_le hfin
  obtain ⟨a,ha,hdet⟩ := full_minor hn R f v hav (test ∘ w)
    (fun t => (hdense t).transcendental) (fun t i => test (C t i)) (by
      intro t i
      have he : test (v t i • w t - C t i) ∈ R := hs (hloc t i)
      rw [map_sub, map_smul, Algebra.smul_def, mul_comm] at he
      exact he)
  let M := Matrix.of fun i j => test (C (a j) i)
  obtain ⟨z,hz⟩ : ∃ z : P → K, eval z M.det ≠ 0 := by
    by_contra! h
    exact hdet (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  rw [RingHom.map_det] at hz
  exact ⟨a,z,ha,(Matrix.rank_of_det_ne_zero hz).trans (Fintype.card_fin _)⟩

/-- A cut contraction is a sum over the free high tuples. For each tuple,
the fixed low factor and the variable low factor multiply the same test flattening
on opposite sides. This also covers nonsplitting cuts with a singleton side. -/
def CutCost (M : Matrix (Fin n) (Fin n) K) (b r : ℕ) : Prop :=
  ∃ (d x y : ℕ) (A : Fin d → Matrix (Fin n) (Fin x) K)
    (D : Matrix (Fin x) (Fin y) K) (B : Fin d → Matrix (Fin y) (Fin n) K),
    d * b ≤ n ∧ D.rank ≤ r ∧ M = ∑ i, A i * D * B i

private theorem rank_sum {I : Type} [Fintype I] (M : I → Matrix (Fin n) (Fin n) K) :
    (∑ i, M i).rank ≤ ∑ i, (M i).rank := by
  let U (i : I) := span K (Set.range (M i).col)
  let sum : ((i : I) → U i) →ₗ[K] (Fin n → K) :=
    { toFun := fun u => ∑ i, (u i).val
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  simp only [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono (show _ ≤ LinearMap.range sum from ?_))
    (sum.finrank_range_le.trans_eq (Module.finrank_pi_fintype K))
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine ⟨fun i => ⟨(M i).col j, subset_span ⟨j,rfl⟩⟩, ?_⟩
  funext k
  simp [sum, Matrix.col, Matrix.sum_apply]

/-- The actual flattening calculation: a fixed tensor A on some high axes and
one side of the low cut, times a variable tensor B on the complementary axes.
`free` reads the tuple of free high coordinates. -/
theorem cut_of_flattening {d x y b r : ℕ} (free : Fin n → Fin d) (hd : d * b ≤ n)
    (A : Fin n → Fin x → K) (B : Fin n → Fin d → Fin y → K)
    (D : Matrix (Fin x) (Fin y) K) (hD : D.rank ≤ r) :
    CutCost (Matrix.of fun i j =>
      ∑ q, (∑ p, A i p * D p q) * B j (free i) q) b r := by
  refine ⟨d,x,y,fun k => Matrix.of fun i p => if free i = k then A i p else 0,
    D,fun k => Matrix.of fun q j => B j k q,hd,hD,?_⟩
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single (free i)]
  · simp [Matrix.mul_apply]
  · intro k _ hk
    simp [Matrix.mul_apply, Ne.symm hk]
  · simp

theorem CutCost.rank_le {M : Matrix (Fin n) (Fin n) K} {b r : ℕ} (h : CutCost M b r) :
    M.rank * b ≤ r * n := by
  obtain ⟨d,x,y,A,D,B,hd,hD,rfl⟩ := h
  have bound : (∑ i, A i * D * B i).rank ≤ r * d := by
    refine (rank_sum _).trans ((Finset.sum_le_sum (g := fun _ => r) fun i _ =>
      (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hD)).trans ?_)
    simp [mul_comm]
  exact (Nat.mul_le_mul_right b bound).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left r hd)

/-- Height obstruction for a low test family and localized high forms. Costs can
vary by generator, with no divisibility assumption on the minimum side. -/
theorem height [Infinite K] [FiniteDimensional K W] {I : Type} [Fintype I]
    (hn : 0 < n) (f : Filter T) [f.NeBot] (v : T → Fin n → K) (hav : Avoids f v)
    (test : W →ₗ[K] MvPolynomial P K) (S : J → W) (w : T → W)
    (hdense : ∀ t, DenseExtra test S (w t)) (C : I → T → Fin n → W)
    (hloc : ∀ t i, v t i • w t - ∑ k, C k t i ∈ span K (Set.range S))
    (b : ℕ) (r : I → ℕ) (hcut : ∀ (k : I) (a : Fin n → T) (z : P → K),
      CutCost (Matrix.of fun i j => eval z (test (C k (a j) i))) b (r k)) :
    b ≤ ∑ k, r k := by
  obtain ⟨a,z,_,he⟩ := test_full_rank hn f v hav test S w hdense
    (fun t i => ∑ k, C k t i) hloc
  let M (k : I) := Matrix.of fun i j => eval z (test (C k (a j) i))
  have eq : (Matrix.of fun i j => eval z (test (∑ k, C k (a j) i))) = ∑ k, M k := by
    ext i j
    simp [M, Matrix.sum_apply]
  rw [eq] at he
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Finset.sum_mul, mul_comm b, ← he]
  have hh := Nat.mul_le_mul_right b (rank_sum M)
  rw [Finset.sum_mul] at hh
  refine hh.trans (Finset.sum_le_sum fun k _ => ?_)
  rw [he]
  exact (hcut k a z).rank_le

/-- The paper's uniform split/nonsplit price. -/
theorem height_split [Infinite K] [FiniteDimensional K W] {h g : ℕ}
    (hn : 0 < n) (f : Filter T) [f.NeBot] (v : T → Fin n → K) (hav : Avoids f v)
    (test : W →ₗ[K] MvPolynomial P K) (S : J → W) (w : T → W)
    (hdense : ∀ t, DenseExtra test S (w t)) (C : Fin h ⊕ Fin g → T → Fin n → W)
    (hloc : ∀ t i, v t i • w t - ∑ k, C k t i ∈ span K (Set.range S))
    (b R : ℕ) (hcut : ∀ (k : Fin h ⊕ Fin g) (a : Fin n → T) (z : P → K),
      CutCost (Matrix.of fun i j => eval z (test (C k (a j) i))) b
        (Sum.elim (fun _ => R) (fun _ => 1) k)) :
    b ≤ h * R + g := by
  simpa [Fintype.sum_sum_type] using height hn f v hav test S w hdense C hloc b
    (Sum.elim (fun _ => R) (fun _ => 1)) hcut

#check cut_of_flattening
#print axioms cut_of_flattening
#check height_split
#print axioms height_split
#check DenseExtra.transcendental
#print axioms DenseExtra.transcendental
#check test_full_rank
#print axioms test_full_rank
#check CutCost.rank_le
#print axioms CutCost.rank_le
#check height
#print axioms height
end SliceCore.Corner

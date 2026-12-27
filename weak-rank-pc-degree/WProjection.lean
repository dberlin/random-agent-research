module

public import WTransport
public import WGramInject

@[expose] public section

/-! Orthogonal projection onto bounded-degree Gram products. Nondegeneracy
is needed only after substitution, not on the ambient polynomial space. -/
namespace WeakRank.Fischer
noncomputable section
open MvPolynomial Finset
variable {K : Type*} [Field K] {m r d : ℕ}

private theorem onto_dual {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : V →ₗ[K] Module.Dual K V) (hf : Function.Injective f) : Function.Surjective f := by
  classical
  let e := (Module.Basis.ofVectorSpace K V).toDualEquiv
  have h := LinearMap.surjective_of_injective (f := e.symm.toLinearMap.comp f)
    (e.symm.injective.comp hf)
  intro y
  obtain ⟨x,hx⟩ := h (e.symm y)
  exact ⟨x,e.symm.injective hx⟩

abbrev Slice (K : Type*) [Field K] (m d : ℕ) := ↥(restrictTotalDegree (Ix m) K d)

def tests (d : ℕ) (p : Poly K m r) : Module.Dual K (Slice K m d) where
  toFun Q := pair p (substG K m r Q.val)
  map_add' Q R := by simp only [Submodule.coe_add,map_add,pair_add]
  map_smul' c Q := by
    change pair p (substG K m r (c • Q.val)) = c * pair p (substG K m r Q.val)
    rw [map_smul,pair_smul]

def pairing (K : Type*) [Field K] (m r d : ℕ) : Slice K m d →ₗ[K] Module.Dual K (Slice K m d) where
  toFun P := tests d (substG K m r P.val)
  map_add' P Q := by
    ext R
    change pair (substG K m r (P.val + Q.val)) (substG K m r R.val) =
      pair (substG K m r P.val) (substG K m r R.val) + pair (substG K m r Q.val) (substG K m r R.val)
    rw [map_add,commute,pair_add,commute (substG K m r P.val),commute (substG K m r Q.val)]
  map_smul' c P := by
    ext R
    change pair (substG K m r (c • P.val)) (substG K m r R.val) =
      c * pair (substG K m r P.val) (substG K m r R.val)
    rw [map_smul,commute,pair_smul,commute]

theorem pairing_apply (P Q : Slice K m d) :
    pairing K m r d P Q = pair (substG K m r P.val) (substG K m r Q.val) := rfl

theorem tests_apply (p : Poly K m r) (Q : Slice K m d) :
    tests d p Q = pair p (substG K m r Q.val) := rfl

variable [CharZero K]

theorem unique {P : MvPolynomial (Ix m) K} (hd : P.totalDegree ≤ d) (hr : d ≤ r)
    (h : ∀ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ d →
      pair (substG K m r P) (substG K m r Q) = 0) : P = 0 := by
  apply gram_injective P r (hd.trans hr)
  exact Transport.separates P hd (fun Q hQ => (commute _ _).trans (h Q hQ))

set_option maxHeartbeats 800000 in
private theorem pairing_injective (hr : d ≤ r) : Function.Injective (pairing K m r d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  apply Subtype.ext
  apply unique ((mem_restrictTotalDegree _ _ _).mp P.property) hr
  intro Q hQ
  let R : Slice K m d := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr hQ⟩
  have ht := DFunLike.congr_fun hP R
  rw [pairing_apply,LinearMap.zero_apply] at ht
  exact ht

set_option maxHeartbeats 800000 in
theorem project (p : Poly K m r) (hr : d ≤ r) :
    ∃ P : MvPolynomial (Ix m) K, P.totalDegree ≤ d ∧
      ∀ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ d →
        pair (substG K m r P) (substG K m r Q) = pair p (substG K m r Q) := by
  obtain ⟨P,hP⟩ := onto_dual (pairing K m r d) (pairing_injective hr) (tests d p)
  refine ⟨P.val,(mem_restrictTotalDegree _ _ _).mp P.property,fun Q hQ => ?_⟩
  let R : Slice K m d := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr hQ⟩
  have ht := DFunLike.congr_fun hP R
  rw [pairing_apply,tests_apply] at ht
  exact ht

end
end WeakRank.Fischer

#print axioms WeakRank.Fischer.project

import HilbertDimBase

namespace SliceCore.Block.Rectangular.HilbertSeries

open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra

variable {V F : Type} [Fintype V] [Field F]

attribute [local instance] finiteGraded

theorem dim_bot (d : ℕ) :
    dim (⊥ : Ideal (MvPolynomial V F)) d = Nat.multichoose (Fintype.card V) d := by
  classical
  let P := homogeneousSubmodule V F d
  let q := (Ideal.Quotient.mkₐ F (⊥ : Ideal (MvPolynomial V F))).toLinearMap
  have hk : LinearMap.ker (q.domRestrict P) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hx : x.val ∈ (⊥ : Ideal (MvPolynomial V F)))
  have e := (q.domRestrict P).finrank_range_add_finrank_ker
  rw [hk, finrank_bot, add_zero, LinearMap.range_domRestrict] at e
  refine e.trans ?_
  let s := (Finset.univ : Finset V).finsuppAntidiag d
  have hs : {a : V →₀ ℕ | a.degree = d} = (s : Set (V →₀ ℕ)) := by
    ext a
    simp [s, Finsupp.degree_eq_sum]
  have he : P = AddMonoidAlgebra.supported F F (s : Set (V →₀ ℕ)) := by
    rw [← hs]
    exact homogeneousSubmodule_eq_finsupp_supported V F d
  refine (LinearEquiv.ofEq _ _ he).finrank_eq.trans ?_
  refine (AddMonoidAlgebra.supportedEquivFinsupp (R := F) (S := F)
    (s : Set (V →₀ ℕ))).finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self]
  refine (Fintype.card_coe s).trans ?_
  simp only [s, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

theorem dim_antitone {I J : Ideal (MvPolynomial V F)} (h : I ≤ J) (d : ℕ) :
    dim J d ≤ dim I d := by
  have e := Submodule.finrank_map_le (Ideal.Quotient.factorₐ F h).toLinearMap
    ((homogeneousSubmodule V F d).map (Ideal.Quotient.mkₐ F I).toLinearMap)
  rw [← Submodule.map_comp] at e
  exact e

private theorem dim_loss_bound {I J : Ideal (MvPolynomial V F)} (h : I ≤ J) (d : ℕ)
    (B : Submodule F (MvPolynomial V F ⧸ I)) [Module.Finite F B]
    (hb : ∀ p ∈ homogeneousSubmodule V F d, p ∈ J → Ideal.Quotient.mkₐ F I p ∈ B) :
    dim I d ≤ dim J d + finrank F B := by
  let P := (homogeneousSubmodule V F d).map (Ideal.Quotient.mkₐ F I).toLinearMap
  let q := (Ideal.Quotient.factorₐ F h).toLinearMap.domRestrict P
  have hl : (LinearMap.ker q).map P.subtype ≤ B := by
    rintro _ ⟨⟨x, hx⟩, hk, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact hb p hp (Ideal.Quotient.eq_zero_iff_mem.mp hk)
  have le := Submodule.finrank_mono hl
  rw [Submodule.finrank_map_subtype_eq] at le
  have e := q.finrank_range_add_finrank_ker
  dsimp only [q, P] at e
  rw [LinearMap.range_domRestrict, ← Submodule.map_comp] at e
  exact e.ge.trans (Nat.add_le_add_left le _)

#check dim_bot
#print axioms dim_bot
#check dim_antitone
#print axioms dim_antitone

theorem dim_loss {I : Ideal (MvPolynomial V F)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V F))
    {f : MvPolynomial V F} {j : ℕ} (hf : f.IsHomogeneous j) (d : ℕ) :
    dim I d ≤ dim (Ideal.span {f} ⊔ I) d + (if j ≤ d then dim I (d - j) else 0) := by
  let q := Ideal.Quotient.mkₐ F I
  let P := (homogeneousSubmodule V F (d - j)).map q.toLinearMap
  let L := LinearMap.mulRight F (q f)
  let B := if j ≤ d then P.map L else ⊥
  have : Module.Finite F B := by
    apply Module.Finite.iff_fg.mpr
    unfold B
    split
    · exact Module.Finite.iff_fg.mp inferInstance
    · exact Submodule.fg_bot
  have hB : finrank F B ≤ if j ≤ d then dim I (d - j) else 0 := by
    split
    · exact (Submodule.finrank_mono (show B ≤ P.map L by unfold B; split <;> simp)).trans
        (Submodule.finrank_map_le L P)
    · rename_i hj
      simp [B, hj]
  refine le_trans (dim_loss_bound (I := I) (J := Ideal.span {f} ⊔ I) le_sup_right d B ?_)
    (Nat.add_le_add_left hB _)
  intro p hp h
  obtain ⟨a, b, hb, he⟩ := Ideal.mem_span_singleton_sup.mp h
  have hzero : q (homogeneousComponent d b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hI hb d)
  change q p ∈ B
  rw [← homogeneousComponent_eq_self (show p.IsHomogeneous d from hp), ← he, map_add,
    map_add, hzero, add_zero, ← sum_homogeneousComponent a, Finset.sum_mul, map_sum, map_sum]
  apply Submodule.sum_mem
  intro r _
  have hr := (homogeneousComponent_isHomogeneous r a).mul hf
  rw [homogeneousComponent_of_mem (show homogeneousComponent r a * f ∈
    homogeneousSubmodule V F (r + j) from hr)]
  split_ifs with hdeg
  · have hj : j ≤ d := by omega
    have heq : d - j = r := by omega
    rw [map_mul]
    unfold B
    rw [ite_eq_left hj]
    exact ⟨q (homogeneousComponent r a), ⟨_, heq.symm ▸ homogeneousComponent_mem r a, rfl⟩, rfl⟩
  · rw [map_zero]
    exact B.zero_mem

#check dim_loss
#print axioms dim_loss

end SliceCore.Block.Rectangular.HilbertSeries

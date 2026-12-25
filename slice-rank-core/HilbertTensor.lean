import HilbertMatching
import MatchTransform

noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical Finset MvPolynomial HilbertSeries

private theorem strip_unit {V F : Type} [Field F] {I : Ideal (MvPolynomial V F)}
    {w : F} {p : MvPolynomial V F} (hw : w ≠ 0) (h : C w * p ∈ I) : p ∈ I := by
  simpa [← mul_assoc, ← map_mul, hw] using I.mul_mem_left (C w⁻¹) h

/-- Point-row lower bound, using Hilbert series rather than prime height. -/
theorem cover_of_admits_hilbert {I F : Type} [Fintype I] [Field F]
    {A : I → Type} [∀ i, Fintype (A i)] {R : Set (Pattern I)}
    {o : I} {row : A o → ∀ i, A i} {w : A o → F}
    (proper : ∀ p ∈ R, 1 < p.parts.card) (out : ∀ z, row z o = z)
    (hR : R.Nonempty) {m : ℕ} (h : Admits R (table o row w) m) :
    ∃ S, Covers o row w S ∧ S.card ≤ m := by
  have other : ∃ i, i ≠ o := by
    obtain ⟨p,hp⟩ := hR
    obtain ⟨B,_,unique⟩ := p.unique o
    obtain ⟨D,hD,ne⟩ := exists_mem_ne (proper p hp) B
    obtain ⟨i,hi⟩ := p.nonempty D hD
    exact ⟨i, fun eq => ne (unique D ⟨hD,eq ▸ hi⟩)⟩
  cases isEmpty_or_nonempty (A o) with
  | inl _ => exact ⟨∅, ⟨by simp, fun z => isEmptyElim z⟩, Nat.zero_le _⟩
  | inr nonempty =>
    obtain ⟨z₀⟩ := nonempty
    obtain ⟨f,k,hk,hf,rows⟩ := row_generators o (row z₀) proper h
    let edge (z : A o) := (univ.erase o).image fun i => (⟨i,row z i⟩ : Σ i, A i)
    let E := edge '' {z | w z ≠ 0}
    by_contra bad
    apply Nat.not_succ_le_self m
    apply point_bound f k hk hf E
    · rintro _ ⟨z,_,rfl⟩
      obtain ⟨i,hi⟩ := other
      exact ⟨_,mem_image_of_mem _ (mem_erase.mpr ⟨hi,mem_univ _⟩)⟩
    · rintro _ ⟨z,hz,rfl⟩
      unfold edge
      rw [prod_image (by intro i _ j _ eq; exact congrArg Sigma.fst eq)]
      apply strip_unit (show w z ≠ 0 from hz)
      have e : transform o z (table o row w) = C (w z) * monomialOn F (univ.erase o) (row z) := by
        unfold transform
        rw [sum_eq_single (row z)]
        · simp [table, out]
        · intro x _ ne
          by_cases hxo : x o = z <;> simp [table, hxo, ne]
        · simp
      exact e ▸ rows z
    intro S hit
    by_contra! small
    refine bad ⟨S.filter (fun v => v.1 ≠ o), ⟨fun v hv => (mem_filter.mp hv).2, ?_⟩,
      (card_filter_le _ _).trans (Nat.le_of_lt_succ small)⟩
    intro z hz
    obtain ⟨v,hv,hv'⟩ := hit _ ⟨z,hz,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨i,mem_filter.mpr ⟨hv',(mem_erase.mp hi).1⟩⟩

namespace Design
variable {r t b : ℕ} {U G D J F : Type} [Field F] [Fintype U] [Fintype G] [Fintype D] [Fintype J]

/-- Retract the extra output variables onto any input variable. No degree
changes and the row polynomials are unchanged. -/
theorem weighted_lower_hilbert (P : Design r t U G D) {R : Set (Pattern (Option (Fin r)))}
    (hR : R.Nonempty) (proper : ∀ p ∈ R, 1 < p.parts.card)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hp : P.Priced b) (hm : P.marked.Nonempty)
    {w : J → F} (hw : w ≠ 0) : b + fee r t D ≤ rank hR (P.weighted hr w) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  obtain ⟨z₀,_⟩ := hm
  let x₀ : Point r t U G D J := join (j,.inl z₀) (P.left hr (.inl z₀))
  obtain ⟨f,k,hk,hf,mem⟩ := row_generators none x₀ proper (ranked hR (P.weighted hr w))
  let i : Fin r := ⟨0,by omega⟩
  let : Nonempty (Fin r × Input r t U D) := ⟨(i,P.left hr (.inl z₀) i)⟩
  let ι := inputVar (r := r) (t := t) (U := U) (G := G) (D := D) J
  let g := fun v => (X (Function.invFun ι v) : MvPolynomial (Fin r × Input r t U D) F)
  let φ : Poly (Alphabet r t U G D J) F →ₐ[F] _ := aeval g
  have fix (v) : φ (X (ι v)) = X v := by simp [φ,g,Function.leftInverse_invFun ι.injective v]
  apply P.lower_hilbert hr ht hp (φ ∘ f) k hk
  · intro a
    simpa [φ] using (hf a).aeval g (fun v => isHomogeneous_X F (Function.invFun ι v))
  intro z
  have row := mem (j,z)
  rw [P.transform_weighted hr w j z] at row
  have h := Ideal.mem_map_of_mem φ (strip_unit (show w j ≠ 0 from hj) row)
  rw [Ideal.map_span, ← Set.range_comp] at h
  change φ (P.rowPoly hr ι z) ∈ Ideal.span (Set.range (φ ∘ f)) at h
  cases hz : P.right z <;> simpa [rowPoly,hz,map_prod,fix] using h

#check weighted_lower_hilbert
#print axioms weighted_lower_hilbert
end Design
#check cover_of_admits_hilbert
#print axioms cover_of_admits_hilbert
end SliceCore.Block.Rectangular.MonomialCover

import HilbertDimBase

noncomputable section
namespace SliceCore.Block.Rectangular.HilbertSeries
open Classical Finset MvPolynomial

variable {V F : Type} [Field F]

def quotientMonomial (I : Ideal (MvPolynomial V F)) (a : V →₀ ℕ) :=
  Ideal.Quotient.mkₐ F I (monomial a 1)

/-- The zero class is allowed, including when there are no earlier terms. -/
def Reduces (I : Ideal (MvPolynomial V F)) (r : (V →₀ ℕ) → (V →₀ ℕ) → Prop)
    (a : V →₀ ℕ) : Prop :=
  quotientMonomial I a ∈ Submodule.span F
    (quotientMonomial I '' {b | b.degree = a.degree ∧ r b a})

/-- Successive subtraction uses only well-foundedness, not multiplicativity. -/
theorem span_of_reduction (I : Ideal (MvPolynomial V F)) (d : ℕ)
    (r : (V →₀ ℕ) → (V →₀ ℕ) → Prop) (wf : WellFounded r) (P : (V →₀ ℕ) → Prop)
    (reduce : ∀ a, a.degree = d → ¬ P a → Reduces I r a) :
    (homogeneousSubmodule V F d).map (Ideal.Quotient.mkₐ F I).toLinearMap ≤
      Submodule.span F (quotientMonomial I '' {a | a.degree = d ∧ P a}) := by
  rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single,
    Submodule.map_span, Set.image_image, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  change a.degree = d at ha
  change quotientMonomial I a ∈ Submodule.span F _
  induction a using wf.induction with
  | h a ih =>
    by_cases h : P a
    · exact Submodule.subset_span ⟨a, ⟨ha, h⟩, rfl⟩
    refine Submodule.span_le.mpr ?_ (reduce a ha h)
    rintro _ ⟨b, ⟨hb, hr⟩, rfl⟩
    exact ih b hr (hb.trans ha)

private theorem quotientMonomial_add (I : Ideal (MvPolynomial V F)) (a b : V →₀ ℕ) :
    quotientMonomial I (a + b) = quotientMonomial I a * quotientMonomial I b := by
  rw [quotientMonomial, quotientMonomial, quotientMonomial, ← map_mul,
    monomial_mul_monomial, one_mul]

/-- Multiplying a relation by the complementary monomial preserves the degree
and order comparisons of its terms. -/
theorem Reduces.of_dvd {I : Ideal (MvPolynomial V F)}
    {r : (V →₀ ℕ) → (V →₀ ℕ) → Prop} {a b : V →₀ ℕ} (h : Reduces I r a)
    (shift : ∀ x y z, r x y → r (x + z) (y + z)) (dvd : a ≤ b) : Reduces I r b := by
  obtain ⟨c, rfl⟩ := exists_add_of_le dvd
  unfold Reduces
  rw [quotientMonomial_add, ← LinearMap.mulRight_apply (R := F), ← Submodule.mem_comap]
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨x, ⟨hx, hr⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply, ← quotientMonomial_add]
  exact Submodule.subset_span ⟨x + c, ⟨by rw [map_add, map_add, hx], shift x a c hr⟩, rfl⟩

/-- Standard monomials relative to *any* list of reducible terms span; no
Gröbner basis or linear independence assumption is needed. -/
theorem standard_monomials_span (I : Ideal (MvPolynomial V F)) (d : ℕ)
    (r : (V →₀ ℕ) → (V →₀ ℕ) → Prop) (wf : WellFounded r)
    (shift : ∀ x y z, r x y → r (x + z) (y + z))
    (L : Set (V →₀ ℕ)) (lead : ∀ b ∈ L, Reduces I r b) :
    (homogeneousSubmodule V F d).map (Ideal.Quotient.mkₐ F I).toLinearMap ≤
      Submodule.span F (quotientMonomial I '' {a | a.degree = d ∧
        ∀ b ∈ L, ¬ monomial b (1 : F) ∣ monomial a 1}) := by
  apply span_of_reduction I d r wf
  intro a _ h
  push Not at h
  obtain ⟨b, hb, dvd⟩ := h
  exact (lead b hb).of_dvd shift ((monomial_dvd_monomial.mp dvd).1.resolve_left one_ne_zero)

/-- A nonzero homogeneous ideal element gives a reduction of its leading
term, even if the leading coefficient is not one. -/
theorem Reduces.of_homogeneous (I : Ideal (MvPolynomial V F)) (m : MonomialOrder V)
    {p : MvPolynomial V F} {j : ℕ} (hp : p ∈ I) (hne : p ≠ 0) (hom : p.IsHomogeneous j) :
    Reduces I (fun x y => m.toSyn x < m.toSyn y) (m.degree p) := by
  have top : m.degree p ∈ p.support := MonomialOrder.degree_mem_support hne
  have deg (a) (ha : a ∈ p.support) : a.degree = j :=
    (Finsupp.degree_apply a).trans (hom.degree_eq_sum_deg_support ha).symm
  have zero : ∑ a ∈ p.support, p.coeff a • quotientMonomial I a = 0 := by
    simp_rw [quotientMonomial, ← map_smul, smul_eq_mul, mul_one]
    rw [← map_sum, ← p.as_sum, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  rw [← add_sum_erase _ _ top] at zero
  unfold Reduces
  rw [← Submodule.smul_mem_iff _ (MvPolynomial.mem_support_iff.mp top),
    eq_neg_of_add_eq_zero_left zero]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ fun a ha => ?_
  obtain ⟨ne, ha⟩ := mem_erase.mp ha
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨a, ⟨(deg a ha).trans (deg _ top).symm,
    lt_of_le_of_ne (MonomialOrder.le_degree ha) (m.toSyn.injective.ne ne)⟩, rfl⟩

/-- The exponent of the squarefree edge monomial. -/
def edgeExp (e : Finset V) : V →₀ ℕ := Finsupp.indicator e fun _ _ => 1

theorem edge_monomial (e : Finset V) : monomial (edgeExp e) (1 : F) = ∏ v ∈ e, X v := by
  rw [edgeExp, Finsupp.indicator_eq_sum_single e (fun _ => 1), monomial_sum_one]
  rfl

theorem edgeExp_le_iff (e : Finset V) (a : V →₀ ℕ) : edgeExp e ≤ a ↔ e ⊆ a.support := by
  simp only [Finsupp.le_def, edgeExp, Finsupp.indicator_apply]
  constructor
  · intro h v hv
    have le := h v
    rw [dite_eq_left hv] at le
    exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt le)
  · intro h v
    split
    · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h ‹v ∈ e›))
    · exact Nat.zero_le _

theorem edge_dvd_iff (e : Finset V) (a : V →₀ ℕ) :
    (∏ v ∈ e, X v) ∣ monomial a (1 : F) ↔ e ⊆ a.support := by
  rw [← edge_monomial, monomial_dvd_monomial, edgeExp_le_iff]
  simp

variable [Fintype V]

/-- Count all degree-`d` monomials on each permitted support. Repetitions
between supports can only increase the resulting bound. -/
theorem dim_le_of_reduction (I : Ideal (MvPolynomial V F)) (τ d : ℕ)
    (r : (V →₀ ℕ) → (V →₀ ℕ) → Prop) (wf : WellFounded r)
    (reduce : ∀ a : V →₀ ℕ, a.degree = d → Fintype.card V - τ < a.support.card →
      Reduces I r a) :
    dim I d ≤ ∑ s : Finset V with s.card ≤ Fintype.card V - τ, Nat.multichoose s.card d := by
  let S := univ.filter (fun s : Finset V => s.card ≤ Fintype.card V - τ)
  let A := S.biUnion fun s => s.finsuppAntidiag d
  let T := A.image (quotientMonomial I)
  have span : (homogeneousSubmodule V F d).map (Ideal.Quotient.mkₐ F I).toLinearMap ≤
      Submodule.span F (T : Set (MvPolynomial V F ⧸ I)) := by
    refine (span_of_reduction I d r wf (fun a => a.support.card ≤ Fintype.card V - τ)
      (fun a ha h => reduce a ha (not_le.mp h))).trans (Submodule.span_mono ?_)
    rintro _ ⟨a, ⟨ha, hs⟩, rfl⟩
    refine mem_image_of_mem _ (mem_biUnion.mpr ⟨a.support, mem_filter.mpr ⟨mem_univ _, hs⟩,
      mem_finsuppAntidiag.mpr ⟨?_, Subset.rfl⟩⟩)
    exact (Finsupp.degree_apply a).symm.trans ha
  calc
    dim I d ≤ T.card := (Submodule.finrank_mono span).trans (finrank_span_finset_le_card T)
    _ ≤ A.card := card_image_le
    _ ≤ ∑ s ∈ S, (s.finsuppAntidiag d).card := card_biUnion_le
    _ = _ := by simp only [S, card_finsuppAntidiag_nat_eq_multichoose]

/-- An oversized support contains a leading edge: otherwise its complement
is a cover that is too small. -/
theorem dim_le_of_leading_cover (I : Ideal (MvPolynomial V F)) (τ d : ℕ)
    (r : (V →₀ ℕ) → (V →₀ ℕ) → Prop) (wf : WellFounded r)
    (shift : ∀ x y z, r x y → r (x + z) (y + z)) (E : Set (Finset V))
    (edges : ∀ e ∈ E, Reduces I r (edgeExp e))
    (cover : ∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ e, v ∈ C) → τ ≤ C.card) :
    dim I d ≤ ∑ s : Finset V with s.card ≤ Fintype.card V - τ, Nat.multichoose s.card d := by
  apply dim_le_of_reduction I τ d r wf
  intro a _ large
  by_contra h
  have hits : ∀ e ∈ E, ∃ v ∈ e, v ∈ a.supportᶜ := by
    intro e he
    by_contra! miss
    apply h
    exact (edges e he).of_dvd shift ((edgeExp_le_iff e a).mpr fun v hv =>
      by simpa using miss v hv)
  have bound := cover _ hits
  rw [card_compl] at bound
  have := card_le_univ a.support
  omega

/-- Concrete leading-monomial version for homogeneous rows (including
binomials and killed variables) in any monomial order. -/
theorem dim_le_of_homogeneous_cover (I : Ideal (MvPolynomial V F)) (τ d : ℕ)
    (m : MonomialOrder V) (E : Set (Finset V))
    (edges : ∀ e ∈ E, ∃ p ∈ I, p ≠ 0 ∧ (∃ j, p.IsHomogeneous j) ∧ m.degree p = edgeExp e)
    (cover : ∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ e, v ∈ C) → τ ≤ C.card) :
    dim I d ≤ ∑ s : Finset V with s.card ≤ Fintype.card V - τ, Nat.multichoose s.card d := by
  refine dim_le_of_leading_cover I τ d (fun x y => m.toSyn x < m.toSyn y)
    (InvImage.wf m.toSyn m.wellFoundedLT_syn) ?_ E ?_ cover
  · intro x y z h
    rw [map_add, map_add]
    exact add_lt_add_left h _
  · intro e he
    obtain ⟨p, hp, hne, ⟨j, hom⟩, hlead⟩ := edges e he
    rw [← hlead]
    exact Reduces.of_homogeneous I m hp hne hom

/-- For point rows the edge monomials themselves vanish, so even the empty
relation suffices. -/
theorem dim_le_of_monomial_cover (I : Ideal (MvPolynomial V F)) (τ d : ℕ)
    (E : Set (Finset V)) (edges : ∀ e ∈ E, (∏ v ∈ e, X v) ∈ I)
    (cover : ∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ e, v ∈ C) → τ ≤ C.card) :
    dim I d ≤ ∑ s : Finset V with s.card ≤ Fintype.card V - τ, Nat.multichoose s.card d := by
  refine dim_le_of_leading_cover I τ d (fun _ _ => False)
    ⟨fun a => .intro a (fun _ h => h.elim)⟩ (fun _ _ _ h => h) E ?_ cover
  intro e he
  have zero : quotientMonomial I (edgeExp e) = 0 := by
    rw [quotientMonomial, edge_monomial, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact edges e he
  rw [Reduces, zero]
  exact Submodule.zero_mem _

#check standard_monomials_span
#print axioms standard_monomials_span
#check edge_dvd_iff
#print axioms edge_dvd_iff
#check dim_le_of_reduction
#print axioms dim_le_of_reduction
#check dim_le_of_leading_cover
#print axioms dim_le_of_leading_cover
#check dim_le_of_homogeneous_cover
#print axioms dim_le_of_homogeneous_cover
#check dim_le_of_monomial_cover
#print axioms dim_le_of_monomial_cover

end SliceCore.Block.Rectangular.HilbertSeries

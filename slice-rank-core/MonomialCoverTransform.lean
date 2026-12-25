module

public import MonomialCoverHeight
public import JointAdmits
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover
open Classical Finset MvPolynomial

variable {I F : Type} [Fintype I] [Field F] {A : I → Type} [∀ i, Fintype (A i)]

private theorem separate {R : Type} [CommSemiring R] (B : Finset I) (x₀ : ∀ i, A i)
    (a : (∀ i, A i) → R) (da : ∀ x y, (∀ i ∈ B, x i = y i) → a x = a y)
    (S : AddSubmonoid R) (ha : ∀ x, a x ∈ S) :
    ∃ g : R, g ∈ S ∧
      ∀ b : (∀ i, A i) → R, (∀ x y, (∀ i ∉ B, x i = y i) → b x = b y) →
        g ∣ ∑ x, b x * a x := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ B) A
  let u := fun t => a (e.symm (t, (e x₀).2))
  refine ⟨∑ t, u t, ?_, ?_⟩
  · exact S.sum_mem fun _ _ => ha _
  intro b db
  let v := fun t => b (e.symm ((e x₀).1, t))
  refine ⟨∑ t, v t, ?_⟩
  calc
    _ = ∑ t, u t.1 * v t.2 := Fintype.sum_equiv e _ _ fun x => by
      have ha : a x = u (e x).1 := da _ _ fun i hi => by
        simp [e, Equiv.piEquivPiSubtypeProd, hi]
      have hb : b x = v (e x).2 := db _ _ fun i hi => by
        simp [e, Equiv.piEquivPiSubtypeProd, hi]
      rw [ha, hb, mul_comm]
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul]; simp only [mul_sum]

abbrev Poly (A : I → Type) (F : Type) [Field F] := MvPolynomial (Σ i, A i) F

def monomialOn (F : Type) [Field F] (B : Finset I) (x : ∀ i, A i) : Poly A F :=
  ∏ i ∈ B, X ⟨i, x i⟩

def transform (o : I) (z : A o) (T : (∀ i, A i) → F) : Poly A F :=
  ∑ x, (if x o = z then C (T x) else 0) * monomialOn F (univ.erase o) x

/-- One block away from the output suffices: all remaining blocks can be
grouped into its multiplier, independently for each output row. -/
private theorem term (o : I) (x₀ : ∀ i, A i) (p : Pattern I) (hp : 1 < p.parts.card)
    (f : Finset I → (∀ i, A i) → F)
    (dep : ∀ B ∈ p.parts, ∀ x y, (∀ i ∈ B, x i = y i) → f B x = f B y) :
    ∃ (g : Poly A F) (k : ℕ), 1 ≤ k ∧ g.IsHomogeneous k ∧
      ∀ z, g ∣ transform o z (fun x => ∏ D ∈ p.parts, f D x) := by
  obtain ⟨O, _, uniq⟩ := p.unique o
  obtain ⟨B, hB, ne⟩ := exists_mem_ne hp O
  have ho : o ∉ B := fun h => ne (uniq B ⟨hB,h⟩)
  let U := univ.erase o
  have sub : B ⊆ U := fun i hi => mem_erase.mpr ⟨fun e => ho (e ▸ hi), mem_univ _⟩
  let a := fun x => C (f B x) * monomialOn F B x
  have da : ∀ x y, (∀ i ∈ B, x i = y i) → a x = a y := by
    intro x y h
    exact congrArg₂ (· * ·) (congrArg C (dep B hB x y h))
      (prod_congr rfl fun i hi => by rw [h i hi])
  have hom (x) : (a x).IsHomogeneous B.card := by
    apply IsHomogeneous.C_mul
    simpa [monomialOn] using IsHomogeneous.prod B
      (fun i => (X (⟨i,x i⟩ : Σ i, A i) : Poly A F)) (fun _ => 1)
      (fun i _ => isHomogeneous_X F _)
  obtain ⟨g, hg, divides⟩ := separate B x₀ a da
    (homogeneousSubmodule (Σ i, A i) F B.card).toAddSubmonoid hom
  refine ⟨g, B.card, card_pos.mpr (p.nonempty B hB), hg, ?_⟩
  intro z
  let b := fun x => (if x o = z then C (∏ D ∈ p.parts.erase B, f D x) else 0) *
    monomialOn F (U \ B) x
  have db : ∀ x y, (∀ i ∉ B, x i = y i) → b x = b y := by
    intro x y h
    have eq : (∏ D ∈ p.parts.erase B, f D x) = ∏ D ∈ p.parts.erase B, f D y := by
      apply prod_congr rfl
      intro D hD
      obtain ⟨diff, mem⟩ := mem_erase.mp hD
      apply dep D mem
      intro i hi
      exact h i fun h' => diff ((p.unique i).unique ⟨mem,hi⟩ ⟨hB,h'⟩)
    unfold b
    rw [eq, h o ho]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi => by rw [h i (mem_sdiff.mp hi).2])
  apply (divides b db).trans
  apply dvd_of_eq
  apply sum_congr rfl
  intro x _
  unfold a b monomialOn
  rw [mul_mul_mul_comm, prod_sdiff sub]
  by_cases hx : x o = z
  · rw [ite_eq_left hx, ite_eq_left hx, ← map_mul, prod_erase_mul _ (fun D => f D x) hB]
  · simp [hx]

/-- One positive-degree equation per term, shared by all output rows. -/
theorem row_generators (o : I) (x₀ : ∀ i, A i) {R : Set (Pattern I)}
    (proper : ∀ p ∈ R, 1 < p.parts.card) {T : (∀ i, A i) → F} {m : ℕ}
    (h : Admits R T m) :
    ∃ (g : Fin m → Poly A F) (k : Fin m → ℕ), (∀ j, 1 ≤ k j) ∧
      (∀ j, (g j).IsHomogeneous (k j)) ∧ ∀ z, transform o z T ∈ Ideal.span (Set.range g) := by
  obtain ⟨p, ok, f, dep, eq⟩ := h
  choose g k pos hom div using fun j => term o x₀ (p j) (proper _ (ok j)) (f j) (dep j)
  refine ⟨g,k,pos,hom,fun z => ?_⟩
  have add : transform o z T =
      ∑ j, transform o z (fun x => ∏ D ∈ (p j).parts, f j D x) := by
    unfold transform
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    apply sum_congr rfl
    intro x _
    by_cases hx : x o = z <;> simp [hx, eq x, map_sum, sum_mul]
  rw [add]
  let P := Ideal.span (Set.range g)
  exact P.sum_mem fun j _ => P.mem_of_dvd (div j z) (Ideal.subset_span (Set.mem_range_self j))

/-- A single prime of height at most the list length contains the polynomial
of every row of a rectangular partition decomposition. -/
theorem row_prime_height (o : I) (x₀ : ∀ i, A i) {R : Set (Pattern I)}
    (proper : ∀ p ∈ R, 1 < p.parts.card) {T : (∀ i, A i) → F} {m : ℕ}
    (h : Admits R T m) :
    ∃ P : Ideal (Poly A F), P.IsPrime ∧ (∀ z, transform o z T ∈ P) ∧ P.height ≤ m := by
  obtain ⟨g,k,pos,hom,rows⟩ := row_generators o x₀ proper h
  have zero (i) : constantCoeff (g i) = 0 := by
    rw [constantCoeff_eq]
    exact (hom i).coeff_eq_zero (by rw [map_zero]; exact (Nat.ne_of_gt (pos i)).symm)
  obtain ⟨P, prime, mem, bound⟩ := small_prime_height g zero
  have sub : Ideal.span (Set.range g) ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr mem)
  exact ⟨P,prime,fun z => sub (rows z),bound⟩

#check row_generators
#print axioms row_generators

#check row_prime_height
#print axioms row_prime_height
end SliceCore.Block.Rectangular.MonomialCover

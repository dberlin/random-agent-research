import CornerProductsRank
import HilbertCount

noncomputable section
namespace SliceCore.Corner
open Classical Module Submodule MvPolynomial Block.Rectangular.HilbertSeries
open scoped Pointwise
attribute [local instance] finiteGraded

variable {F E J : Type} [Field F] [CommRing E] [Algebra F E] [Fintype J]

private theorem free_dim (F J : Type) [Field F] [Fintype J] (n : ℕ) :
    finrank F (homogeneousSubmodule J F n) = Nat.multichoose (Fintype.card J) n := by
  let q := (Ideal.Quotient.mkₐ F (⊥ : Ideal (MvPolynomial J F))).toLinearMap
  have inj : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun _ h => Ideal.Quotient.eq_zero_iff_mem.mp h
  exact (equivMapOfInjective q inj _).finrank_eq.trans (dim_bot n)

omit [Fintype J] in
private theorem power_image (x : J → E) (n : ℕ) :
    (span F (Set.range x)) ^ n = (homogeneousSubmodule J F n).map (aeval x).toLinearMap := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X,
    Submodule.map_span, ← Set.range_comp]
  simp [Function.comp_def]

private theorem span_basis (A : Submodule F E) [FiniteDimensional F A] :
    ∃ x : Fin (finrank F A) → E, span F (Set.range x) = A := by
  refine ⟨A.subtype ∘ finBasis F A, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, map_subtype_top]

private theorem mul_dim (A B : Submodule F E) [FiniteDimensional F A] [FiniteDimensional F B] :
    finrank F (A * B) ≤ finrank F A * finrank F B := by
  obtain ⟨x,hx⟩ := span_basis A
  obtain ⟨y,hy⟩ := span_basis B
  let z := fun p : Fin (finrank F A) × Fin (finrank F B) => x p.1 * y p.2
  have eq : A * B = span F (Set.range z) := by
    calc
      _ = span F (Set.range x) * span F (Set.range y) := by rw [hx,hy]
      _ = _ := by
        rw [span_mul_span]
        congr 1
        ext a
        constructor
        · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
          exact ⟨(i,j),rfl⟩
        rintro ⟨⟨i,j⟩,rfl⟩
        exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rw [eq]
  exact (finrank_range_le_card z).trans (by simp)

/-- The product identity at level `m+1` propagates to all higher powers,
with only `m` unrestricted factors. This includes the zero local space. -/
theorem power_upper (L : Submodule F E) [FiniteDimensional F L] (x : J → E) (m : ℕ)
    (drop : L^(m+1) ≤ span F (Set.range x) * L^m) (n : ℕ) :
    finrank F ↥(L^(n+m)) ≤ Nat.multichoose (Fintype.card J) n * finrank F ↥(L^m) := by
  let A := span F (Set.range x)
  have inc : L^(n+m) ≤ A^n * L^m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add, pow_succ, pow_succ, mul_assoc]
      apply (mul_le_mul' ih (le_refl L)).trans
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul' le_rfl drop
  have a : (A^n).FG := (fg_span (Set.finite_range x)).pow n
  have b : (L^m).FG := (Module.Finite.iff_fg.mp inferInstance : L.FG).pow m
  let := Module.Finite.of_fg a
  let := Module.Finite.of_fg b
  let := Module.Finite.of_fg (a.mul b)
  apply (finrank_mono inc).trans
  apply (mul_dim _ _).trans
  apply Nat.mul_le_mul_right
  rw [show A = span F (Set.range x) from rfl, power_image, ← free_dim F J]
  exact finrank_map_le _ _

theorem power_lower (L : Submodule F E) [FiniteDimensional F L] (y : J → E)
    (ind : AlgebraicIndependent F y) (inside : ∀ i, y i ∈ L) (n : ℕ) :
    Nat.multichoose (Fintype.card J) n ≤ finrank F ↥(L^n) := by
  have sub : span F (Set.range y) ≤ L := span_le.mpr (Set.range_subset_iff.mpr inside)
  have inc : (span F (Set.range y))^n ≤ L^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ]; exact mul_le_mul' ih sub
  let := Module.Finite.of_fg ((Module.Finite.iff_fg.mp inferInstance : L.FG).pow n)
  apply le_trans _ (finrank_mono inc)
  rw [power_image, ← free_dim F J]
  exact (equivMapOfInjective (aeval y).toLinearMap ind _).finrank_eq.le

/-- The binomial growth comparison in the high-corner argument. The
local family has D members, while the extension has D+1 independent ones. -/
theorem power_gap (L : Submodule F E) [FiniteDimensional F L] (x : J → E)
    (y : Option J → E) (ind : AlgebraicIndependent F y) (inside : ∀ i, y i ∈ L) (m : ℕ) :
    ¬ L^(m+1) ≤ span F (Set.range x) * L^m := by
  intro drop
  let D := Fintype.card J
  have H : Steps (D+1) 0 (fun _ => Nat.multichoose (D+1)) (fun _ => 1) := by
    exact ⟨fun _ => rfl, by simp, by simp, by simp⟩
  apply Nat.not_succ_le_zero 0
  apply Steps.comparison_of_counts (τ := 1) (fun _ : Fin (finrank F ↥(L^m)) => 0) (fun _ => D) H
    (by omega) (by intro; omega)
  intro n
  have low := power_lower L y ind inside (n+m)
  rw [Fintype.card_option] at low
  have mono : Nat.multichoose (D+1) n ≤ Nat.multichoose (D+1) (n+m) := by
    rw [Nat.multichoose_eq, Nat.multichoose_eq,
      Nat.choose_symm_of_eq_add (show D+1+n-1 = n+D by omega),
      Nat.choose_symm_of_eq_add (show D+1+(n+m)-1 = n+m+D by omega)]
    exact Nat.choose_le_choose _ (by omega)
  simpa [shift,D,mul_comm] using mono.trans (low.trans (power_upper L x m drop n))

#check power_upper
#print axioms power_upper
#check power_lower
#print axioms power_lower
#check power_gap
#print axioms power_gap
end SliceCore.Corner

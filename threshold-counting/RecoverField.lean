module
public import ImplicitRecovery
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic

/-!
# Rational and real distances in implicit recovery

A rational linear functional can preserve a chosen nonzero coordinate of a
real word without enlarging its support. Applying it to the coefficients
also transports column relations, so scalar extension preserves rank.
-/

@[expose] public section
namespace ThresholdCounting.ImplicitRecovery
noncomputable section
open Matrix Module Submodule

universe v
variable {ι : Type*} {κ : Type v}

/-- A strict minimum-weight bound over the reals, true at every threshold
for the zero space. -/
def RealDistanceAbove [Fintype ι] (U : Submodule ℝ (ι → ℝ)) (t : ℕ) : Prop :=
  ∀ x ∈ U, x ≠ 0 → t < hammingNorm x

variable [Fintype κ]

private theorem project_mulVec (L : Matrix ι κ ℚ) (φ : Dual ℚ ℝ) (x : κ → ℝ) :
    φ ∘ (L.map (Rat.castHom ℝ) *ᵥ x) = L *ᵥ (φ ∘ x) := by
  funext i
  change φ (∑ j, (L i j : ℝ) * x j) = ∑ j, L i j * φ (x j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private theorem cast_mulVec (L : Matrix ι κ ℚ) (x : κ → ℚ) :
    Rat.castHom ℝ ∘ (L *ᵥ x) = L.map (Rat.castHom ℝ) *ᵥ (Rat.castHom ℝ ∘ x) :=
  funext ((Rat.castHom ℝ).map_mulVec L x)

/-- Every selected column family has the same independence over both fields. -/
theorem col_independent_iff_real (L : Matrix ι κ ℚ) :
    LinearIndependent ℚ L.col ↔ LinearIndependent ℝ (L.map (Rat.castHom ℝ)).col := by
  rw [← mulVec_injective_iff, ← mulVec_injective_iff]
  constructor
  · intro h x y hxy
    funext j
    by_contra hj
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hj)
    have he : φ ∘ x = φ ∘ y := h (by rw [← project_mulVec, ← project_mulVec, hxy])
    have he' : φ (x j) = φ (y j) := congrFun he j
    rw [map_sub, he', sub_self] at hφ
    exact zero_ne_one hφ
  · intro h x y hxy
    have he : Rat.castHom ℝ ∘ x = Rat.castHom ℝ ∘ y := h (by rw [← cast_mulVec, ← cast_mulVec, hxy])
    exact funext fun j => (Rat.castHom ℝ).injective (congrFun he j)

private theorem rank_le_of_col_independent {K F : Type} [Field K] [Field F]
    (A : Matrix ι κ K) (B : Matrix ι κ F)
    (h : ∀ (J : Type v) [Fintype J] (a : J → κ),
      LinearIndependent K (A.col ∘ a) → LinearIndependent F (B.col ∘ a)) :
    A.rank ≤ B.rank := by
  obtain ⟨J, a, ha, hspan, hi⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective a ha
  have hb : LinearIndependent F (B.submatrix id a).col := h J a hi
  refine le_trans ?_ (B.rank_submatrix_le id a)
  rw [rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hi,
    rank_eq_finrank_span_cols, finrank_span_eq_card hb]

/-- Rank is unchanged by entrywise rational-to-real casting. -/
theorem rank_cast_real (L : Matrix ι κ ℚ) : (L.map (Rat.castHom ℝ)).rank = L.rank := by
  apply le_antisymm
  · exact rank_le_of_col_independent _ _ fun _ _ a =>
      (col_independent_iff_real (L.submatrix id a)).mpr
  · exact rank_le_of_col_independent _ _ fun _ _ a =>
      (col_independent_iff_real (L.submatrix id a)).mp

variable [Fintype ι]

/-- The column minimum distance is unchanged at every threshold, including
when there are no nonzero words. -/
theorem col_distanceAbove_iff_real (L : Matrix ι κ ℚ) (t : ℕ) :
    DistanceAbove (span ℚ (Set.range L.col)) t ↔
      RealDistanceAbove (span ℝ (Set.range (L.map (Rat.castHom ℝ)).col)) t := by
  rw [← range_mulVecLin, ← range_mulVecLin]
  constructor
  · intro hd z hz hn
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one ℚ (show z i ≠ 0 from hi)
    have hp : φ ∘ z ≠ 0 := by
      intro h
      exact one_ne_zero (hφ.symm.trans (congrFun h i))
    have hm : φ ∘ z ∈ L.mulVecLin.range := by
      obtain ⟨x, rfl⟩ := hz
      exact ⟨φ ∘ x, (project_mulVec L φ x).symm⟩
    exact lt_of_lt_of_le (hd _ hm hp)
      (hammingNorm_comp_le_hammingNorm (fun _ => φ) (x := z) (fun _ => map_zero φ))
  · intro hd z hz hn
    have hw : hammingNorm (Rat.castHom ℝ ∘ z) = hammingNorm z :=
      hammingNorm_comp (fun _ => Rat.castHom ℝ) (x := z)
        (fun _ => (Rat.castHom ℝ).injective) (fun _ => map_zero _)
    have hm : Rat.castHom ℝ ∘ z ∈ (L.map (Rat.castHom ℝ)).mulVecLin.range := by
      obtain ⟨x, rfl⟩ := hz
      exact ⟨Rat.castHom ℝ ∘ x, (cast_mulVec L x).symm⟩
    rw [← hw]
    exact hd _ hm (hammingNorm_ne_zero_iff.mp (hw ▸ hammingNorm_ne_zero_iff.mpr hn))

/-- The same threshold equivalence for the row space. -/
theorem row_distanceAbove_iff_real (L : Matrix ι κ ℚ) (t : ℕ) :
    DistanceAbove (span ℚ (Set.range L.row)) t ↔
      RealDistanceAbove (span ℝ (Set.range (L.map (Rat.castHom ℝ)).row)) t :=
  col_distanceAbove_iff_real Lᵀ t

#print axioms col_independent_iff_real
#print axioms rank_cast_real
#print axioms col_distanceAbove_iff_real
#print axioms row_distanceAbove_iff_real

end
end ThresholdCounting.ImplicitRecovery

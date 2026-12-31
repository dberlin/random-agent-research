module

public import GuardSparse2Core

@[expose] public section

/-!
# The sparse-difference extension of Theorem 7

`GuardSparse.lean` assumes that every row of the residual matrix `E` has at
most `d` nonzero entries, and conditions on the union of the residual supports
of the selected rows.  The paper's extension replaces that by the weaker
hypothesis recorded in `SparseDiff`: for each independent set `I` one is given
at most `d * |I|` coordinates whose removal leaves every difference
`E j - α E I` supported on at most `d` coordinates, for the dependent rows
`L j = α L I`.  Individual residual rows may now be dense, so the selected
offsets are *not* determined by the conditioned bits and no `Keys` structure
exists.

The construction here follows the paper.  Take the centre
`u = (T, T^2, …, T^v)` with `T` large, before the small perturbation.  Every
multiplier and every slack of an unselected row splits as a constant depending
on the offsets plus a pairing of a fixed nonzero vector with the centre
(`Sparse2.coeff_eq_dual`, `Sparse2.row_slack`); the pairing dominates, so the
leading power of `T` fixes the sign independently of the input.  The exception
is a row in the span of the selected rows, whose slack has no centre part at
all and reduces to the sparse difference; the perturbation keeps it nonzero.
-/

namespace ThresholdCounting.ProjectionGuard
namespace Sparse2

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

/-- The sparse-difference hypothesis: `pin I` are the coordinates conditioned
on for the independent set `I`, and after removing them every difference of a
dependent row from its combination is supported on at most `d` coordinates. -/
structure SparseDiff (L E : ι → D → ℝ) (d : ℕ) where
  pin : IndependentSet L → Finset D
  pin_card : ∀ I : IndependentSet L, (pin I).card ≤ d * I.val.card
  sparse : ∀ (I : IndependentSet L) (j : ι) (α : ι → ℝ), j ∉ I.val →
    L j = ∑ i ∈ I.val, α i • L i →
      ∃ S : Finset D, S.card ≤ d ∧
        ∀ k ∉ pin I, k ∉ S → E j k - ∑ i ∈ I.val, α i * E i k = 0

/-- Row sparsity is the special case: pin the union of the selected residual
supports, and the difference agrees with `E j` off that union. -/
def SparseDiff.ofRowSparse (L E : ι → D → ℝ) {d : ℕ}
    (hd : ∀ i, (rowSupport E i).card ≤ d) : SparseDiff L E d where
  pin I := keySupport E I.val
  pin_card I := keySupport_card_le hd I.val
  sparse I j α _ _ := by
    refine ⟨rowSupport E j, hd j, fun k hk hk' => ?_⟩
    have hj : E j k = 0 := by
      by_contra h
      exact hk' (by simp [rowSupport, h])
    have hi : ∀ i ∈ I.val, α i * E i k = 0 := by
      intro i hi
      have : E i k = 0 := by
        by_contra h
        exact hk (mem_biUnion.mpr ⟨i, hi, by simp [rowSupport, h]⟩)
      rw [this, mul_zero]
    rw [hj, sum_eq_zero hi, sub_zero]

/-- The paper's example, out of reach of row sparsity: all bottom rows equal
one nonzero row, and `E i = E₀ + F i` with a common *dense* row `E₀` and
one-coordinate rows `F i`.  No pinning is necessary and every relevant
difference is supported on at most two coordinates. -/
def SparseDiff.ofCommonRow (ℓ : D → ℝ) (hl : ℓ ≠ 0) (E₀ : D → ℝ) (F : ι → D → ℝ)
    (hF : ∀ i, (rowSupport F i).card ≤ 1) :
    SparseDiff (fun _ : ι => ℓ) (fun i => E₀ + F i) 2 where
  pin _ := ∅
  pin_card I := by simp
  sparse I j α _ hspan := by
    have hcard : I.val.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      exact congrArg Subtype.val
        (I.property.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) rfl)
    by_cases hI : I.val = ∅
    · rw [hI] at hspan
      simp only [sum_empty] at hspan
      exact absurd hspan hl
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      have hIeq : I.val = {i₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi₀, fun b hb => Finset.card_le_one.mp hcard b hb i₀ hi₀⟩
      rw [hIeq, sum_singleton] at hspan
      have hα : α i₀ = 1 := by
        have h0 : (α i₀ - 1) • ℓ = 0 := by rw [sub_smul, ← hspan, one_smul, sub_self]
        rcases smul_eq_zero.mp h0 with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hl
      refine ⟨rowSupport F j ∪ rowSupport F i₀, ?_, ?_⟩
      · refine (Finset.card_union_le _ _).trans ?_
        have h1 := hF j
        have h2 := hF i₀
        omega
      · intro k _ hk
        rw [hIeq, sum_singleton, hα, one_mul]
        have h1 : F j k = 0 := by
          by_contra h
          exact hk (Finset.mem_union_left _ (by simp [rowSupport, h]))
        have h2 : F i₀ k = 0 := by
          by_contra h
          exact hk (Finset.mem_union_right _ (by simp [rowSupport, h]))
        simp [h1, h2]

/-- The guard data produced by the extension: the conditioned coordinates, the
centre, the perturbation, the projections, and the local tables giving every
remaining answer from the conditioned bits and at most `d` further bits. -/
structure SparseGuard (L E : ι → D → ℝ) (θ : ι → ℝ) (e : ι → ℕ) (weak : ι → Bool)
    (d : ℕ) where
  pin : IndependentSet L → Finset D
  pin_card : ∀ I : IndependentSet L, (pin I).card ≤ d * I.val.card
  base : D → ℝ
  param : ℝ
  param_pos : 0 < param
  proj : ∀ (I : IndependentSet L) (x : D → Bool),
    Projection L (perturb e weak (sparseOffsets E θ x) param) base I.val
  offSet : ∀ I x, (proj I x).OffSet
  realized : ∀ (x : D → Bool) (i : ι),
    if originalAnswer weak (L + E) θ (bitVector x) i
      then perturb e weak (sparseOffsets E θ x) param i < L i ⬝ᵥ bitVector x
      else L i ⬝ᵥ bitVector x < perturb e weak (sparseOffsets E θ x) param i
  orient : ∀ (I : IndependentSet L) (x y : D → Bool) (i : ι), i ∈ I.val →
    (proj I x).orientation i = (proj I y).orientation i
  scope : IndependentSet L → ι → Finset D
  scope_card : ∀ I j, (scope I j).card ≤ d
  table : ∀ (I : IndependentSet L), (pin I → Bool) → ∀ j : ι, (scope I j → Bool) → Bool
  table_eq : ∀ (I : IndependentSet L) (x : D → Bool) (j : ι), j ∉ I.val →
    table I (restrictBits (pin I) x) j (restrictBits (scope I j) x) = (proj I x).answer j

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
/-- The offsets of a combination of selected rows, minus one row, split into a
part free of the input and the difference row applied to the input. -/
theorem offsets_combo (E : ι → D → ℝ) (θ : ι → ℝ) (e : ι → ℕ) (weak : ι → Bool)
    (t : ℝ) (α : ι → ℝ) (I : Finset ι) (j : ι) (x : D → Bool) :
    (∑ i ∈ I, α i * perturb e weak (sparseOffsets E θ x) t i) -
        perturb e weak (sparseOffsets E θ x) t j =
      ((∑ i ∈ I, α i * (θ i + (if weak i then -1 else 1) * t ^ (e i + 1))) -
        (θ j + (if weak j then -1 else 1) * t ^ (e j + 1))) +
      (E j - ∑ i ∈ I, α i • E i) ⬝ᵥ bitVector x := by
  have hd : (E j - ∑ i ∈ I, α i • E i) ⬝ᵥ bitVector x =
      E j ⬝ᵥ bitVector x - ∑ i ∈ I, α i * (E i ⬝ᵥ bitVector x) := by
    rw [sub_dotProduct, sum_dotProduct]
    congr 1
    exact sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul]
  have hs : ∑ i ∈ I, α i * perturb e weak (sparseOffsets E θ x) t i =
      (∑ i ∈ I, α i * (θ i + (if weak i then -1 else 1) * t ^ (e i + 1))) -
        ∑ i ∈ I, α i * (E i ⬝ᵥ bitVector x) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by simp only [perturb, sparseOffsets]; ring
  rw [hd, hs]
  simp only [perturb, sparseOffsets]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluating a difference row only reads the pinned and the sparse
coordinates. -/
theorem diffRow_congr (E : ι → D → ℝ) (α : ι → ℝ) (I : Finset ι) (j : ι)
    {P S : Finset D} {x y : D → Bool}
    (hz : ∀ k ∉ P, k ∉ S → E j k - ∑ i ∈ I, α i * E i k = 0)
    (hP : ∀ k ∈ P, x k = y k) (hS : ∀ k ∈ S, x k = y k) :
    (E j - ∑ i ∈ I, α i • E i) ⬝ᵥ bitVector x =
      (E j - ∑ i ∈ I, α i • E i) ⬝ᵥ bitVector y := by
  have entry : ∀ k : D, (E j - ∑ i ∈ I, α i • E i) k =
      E j k - ∑ i ∈ I, α i * E i k := by
    intro k
    simp [Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : (E j - ∑ i ∈ I, α i • E i) k = 0
  · rw [hk, zero_mul, zero_mul]
  · have hmem : k ∈ P ∨ k ∈ S := by
      by_contra hc
      have h1 : k ∉ P := fun h => hc (Or.inl h)
      have h2 : k ∉ S := fun h => hc (Or.inr h)
      exact hk (by rw [entry k]; exact hz k h1 h2)
    have : x k = y k := by
      rcases hmem with h | h
      · exact hP k h
      · exact hS k h
    rw [bitVector, bitVector, this]

/-- **Sparse differences suffice.** Under the hypothesis of `SparseDiff` the
construction of Theorem 7 still goes through with the same conditioning sets
and local tables, even when individual residual rows are dense. -/
theorem exists_sparseGuard (L E : ι → D → ℝ) (θ : ι → ℝ) (weak : ι → Bool) {d : ℕ}
    (H : SparseDiff L E d) {e : ι → ℕ} (inj : Function.Injective e) :
    Nonempty (SparseGuard L E θ e weak d) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : D → ℕ, Function.Injective m :=
    ⟨fun j => (Fintype.equivFin D j : ℕ),
      fun a b h => (Fintype.equivFin D).injective (Fin.val_injective h)⟩
  -- the perturbation parameter, chosen with the zero centre
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ,
      (∀ x : D → Bool,
        (∀ i, |perturb e weak (sparseOffsets E θ x) t i - sparseOffsets E θ x i| < 1 ∧
          if originalAnswer weak L (sparseOffsets E θ x) (bitVector x) i
            then perturb e weak (sparseOffsets E θ x) t i < L i ⬝ᵥ bitVector x
            else L i ⬝ᵥ bitVector x < perturb e weak (sparseOffsets E θ x) t i) ∧
        ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) →
          ∀ p : Projection L (perturb e weak (sparseOffsets E θ x) t) 0 I, p.OffSet) ∧
      0 < t := by
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    exact ((eventually_perturb_family weak L (0 : D → ℝ) inj
      (fun x : D → Bool => sparseOffsets E θ x) (fun x => bitVector x)
      (zero_lt_one)).and hpos).exists
  -- the affine data of the rows, independent of the offsets and the centre
  obtain ⟨alpha, wv, hwv, halpha⟩ : ∃ (alpha : IndependentSet L → ι → ι → ℝ)
      (wv : IndependentSet L → ι → D → ℝ),
      (∀ I j, wv I j = L j - ∑ i ∈ I.val, alpha I j i • L i) ∧
      (∀ (I : IndependentSet L) (j : ι) (b : ι → ℝ) (c : D → ℝ)
        (p : Projection L b c I.val),
        L j ⬝ᵥ p.point - b j = ((∑ i ∈ I.val, alpha I j i * b i) - b j) + wv I j ⬝ᵥ c) := by
    choose alpha halpha using fun (I : IndependentSet L) (j : ι) => row_slack I.property j
    exact ⟨alpha, fun I j => L j - ∑ i ∈ I.val, alpha I j i • L i, fun _ _ => rfl, halpha⟩
  -- the dual splitting of the multipliers
  obtain ⟨Acf, dv, hdv, hAcf⟩ : ∃ (Acf : IndependentSet L → ι → (D → Bool) → ℝ)
      (dv : IndependentSet L → ι → D → ℝ),
      (∀ (I : IndependentSet L) (i : ι), i ∈ I.val → dv I i ≠ 0) ∧
      (∀ (I : IndependentSet L) (i : ι), i ∈ I.val → ∀ (x : D → Bool) (c : D → ℝ)
        (p : Projection L (perturb e weak (sparseOffsets E θ x) t) c I.val),
        p.coeff i = Acf I i x + dv I i ⬝ᵥ c) := by
    refine ⟨fun I i x => ∑ k ∈ I.val, (dualPoint L I.property i).coeff k *
        perturb e weak (sparseOffsets E θ x) t k,
      fun I i => -(dualPoint L I.property i).point, ?_, ?_⟩
    · exact fun I i hi => neg_ne_zero.mpr (dualPoint_ne_zero I.property hi)
    · intro I i hi x c p
      rw [coeff_eq_dual I.property hi _ c p, neg_dotProduct]
      ring
  -- the offset part of the slack of an arbitrary row
  obtain ⟨Asl, hAsl, hAslLoc⟩ : ∃ Asl : IndependentSet L → ι → (D → Bool) → ℝ,
      (∀ (I : IndependentSet L) (j : ι) (x : D → Bool) (c : D → ℝ)
        (p : Projection L (perturb e weak (sparseOffsets E θ x) t) c I.val),
        L j ⬝ᵥ p.point - perturb e weak (sparseOffsets E θ x) t j =
          Asl I j x + wv I j ⬝ᵥ c) ∧
      (∀ (I : IndependentSet L) (j : ι) (x y : D → Bool),
        (E j - ∑ i ∈ I.val, alpha I j i • E i) ⬝ᵥ bitVector x =
          (E j - ∑ i ∈ I.val, alpha I j i • E i) ⬝ᵥ bitVector y → Asl I j x = Asl I j y) := by
    refine ⟨fun I j x =>
      (∑ i ∈ I.val, alpha I j i * perturb e weak (sparseOffsets E θ x) t i) -
        perturb e weak (sparseOffsets E θ x) t j,
      fun I j x c p => halpha I j _ c p, fun I j x y h => ?_⟩
    dsimp only
    rw [offsets_combo E θ e weak t (alpha I j) I.val j x,
      offsets_combo E θ e weak t (alpha I j) I.val j y, h]
  -- the sparse residual scopes
  obtain ⟨scp, hscpCard, hscp⟩ : ∃ scp : IndependentSet L → ι → Finset D,
      (∀ I j, (scp I j).card ≤ d) ∧
      (∀ (I : IndependentSet L) (j : ι), j ∉ I.val → L j = ∑ i ∈ I.val, alpha I j i • L i →
        ∀ k ∉ H.pin I, k ∉ scp I j → E j k - ∑ i ∈ I.val, alpha I j i * E i k = 0) := by
    have key : ∀ (I : IndependentSet L) (j : ι), ∃ S : Finset D, S.card ≤ d ∧
        (j ∉ I.val → L j = ∑ i ∈ I.val, alpha I j i • L i →
          ∀ k ∉ H.pin I, k ∉ S → E j k - ∑ i ∈ I.val, alpha I j i * E i k = 0) := by
      intro I j
      by_cases hj : j ∈ I.val
      · exact ⟨∅, by simp, fun hc => absurd hj hc⟩
      by_cases h : L j = ∑ i ∈ I.val, alpha I j i • L i
      · obtain ⟨S, hS, hS'⟩ := H.sparse I j (alpha I j) hj h
        exact ⟨S, hS, fun _ _ => hS'⟩
      · exact ⟨∅, by simp, fun _ hc => absurd hc h⟩
    choose scp h1 h2 using key
    exact ⟨scp, h1, h2⟩
  -- the centre, chosen large
  have hTev : ∀ᶠ T : ℝ in atTop,
      (∀ (I : IndependentSet L) (i : ι), i ∈ I.val → ∀ x : D → Bool,
        ((0 < Acf I i x + dv I i ⬝ᵥ centre m T) ↔ (0 < dv I i ⬝ᵥ centre m T))) ∧
      (∀ (I : IndependentSet L) (j : ι), wv I j ≠ 0 → ∀ x : D → Bool,
        ((0 < Asl I j x + wv I j ⬝ᵥ centre m T) ↔ (0 < wv I j ⬝ᵥ centre m T)) ∧
          Asl I j x + wv I j ⬝ᵥ centre m T ≠ 0) := by
    refine Filter.Eventually.and ?_ ?_
    · refine Filter.eventually_all.mpr fun I => Filter.eventually_all.mpr fun i => ?_
      by_cases hi : i ∈ I.val
      · filter_upwards [eventually_dominate_family hm (hdv I i hi) (Acf I i)] with T hT _ x
        exact (hT x).1
      · exact Filter.Eventually.of_forall fun _ h => absurd h hi
    · refine Filter.eventually_all.mpr fun I => Filter.eventually_all.mpr fun j => ?_
      by_cases hw : wv I j = 0
      · exact Filter.Eventually.of_forall fun _ h => absurd hw h
      · filter_upwards [eventually_dominate_family hm hw (Asl I j)] with T hT _ x
        exact hT x
  obtain ⟨T, hT1, hT2⟩ := hTev.exists
  -- the projections at the chosen centre
  obtain ⟨P⟩ : Nonempty (∀ (I : IndependentSet L) (x : D → Bool),
      Projection L (perturb e weak (sparseOffsets E θ x) t) (centre m T) I.val) :=
    ⟨fun I x => Classical.choice (projection_exists I.property _ _)⟩
  -- every answer is the sign of the split slack
  have ans : ∀ (I : IndependentSet L) (j : ι) (x : D → Bool),
      (P I x).answer j = decide (0 < Asl I j x + wv I j ⬝ᵥ centre m T) := by
    intro I j x
    rw [Projection.answer, ← hAsl I j x (centre m T) (P I x)]
    exact decide_eq_decide.mpr sub_pos.symm
  -- the offset part alone is nonzero for a row in the selected span
  have hzero : ∀ (I : IndependentSet L) (j : ι), j ∉ I.val → ∀ x : D → Bool,
      Asl I j x ≠ 0 := by
    intro I j hj x
    have h0 := (ht x).2 I.val I.property
      (Classical.choice (projection_exists I.property
        (perturb e weak (sparseOffsets E θ x) t) 0)) j hj
    have := hAsl I j x 0 (Classical.choice (projection_exists I.property
      (perturb e weak (sparseOffsets E θ x) t) 0))
    rw [dotProduct_zero, add_zero] at this
    exact fun hc => h0 (sub_eq_zero.mp (this.trans hc))
  -- locality of the remaining answers
  have locality : ∀ (I : IndependentSet L) (j : ι), j ∉ I.val → ∀ x y : D → Bool,
      (∀ k ∈ H.pin I, x k = y k) → (∀ k ∈ scp I j, x k = y k) →
      (P I x).answer j = (P I y).answer j := by
    intro I j hj x y hP hS
    rw [ans I j x, ans I j y]
    by_cases hw : wv I j = 0
    · have hspan : L j = ∑ i ∈ I.val, alpha I j i • L i := by
        have := hwv I j
        rw [hw] at this
        exact (sub_eq_zero.mp this.symm)
      have := hAslLoc I j x y
        (diffRow_congr E (alpha I j) I.val j (hscp I j hj hspan) hP hS)
      rw [this]
    · exact decide_eq_decide.mpr (((hT2 I j hw x).1).trans ((hT2 I j hw y).1).symm)
  refine ⟨{
    pin := H.pin
    pin_card := H.pin_card
    base := centre m T
    param := t
    param_pos := ht0
    proj := P
    offSet := ?_
    realized := ?_
    orient := ?_
    scope := scp
    scope_card := hscpCard
    table := fun I a j u => (P I (fun k =>
      if h : k ∈ H.pin I then a ⟨k, h⟩
      else if h' : k ∈ scp I j then u ⟨k, h'⟩ else false)).answer j
    table_eq := ?_ }⟩
  · intro I x j hj
    rw [← sub_ne_zero, hAsl I j x (centre m T) (P I x)]
    by_cases hw : wv I j = 0
    · rw [hw, zero_dotProduct, add_zero]
      exact hzero I j hj x
    · exact (hT2 I j hw x).2
  · intro x i
    rw [← sparse_originalAnswer weak L E θ x]
    exact ((ht x).1 i).2
  · intro I x y i hi
    simp only [Projection.orientation, hAcf I i hi x (centre m T) (P I x),
      hAcf I i hi y (centre m T) (P I y)]
    exact decide_eq_decide.mpr ((hT1 I i hi x).trans (hT1 I i hi y).symm)
  · intro I x j hj
    refine locality I j hj _ x ?_ ?_
    · intro k hk
      simp [hk, restrictBits]
    · intro k hk
      by_cases h : k ∈ H.pin I <;> simp [h, hk, restrictBits]

end
end Sparse2
end ThresholdCounting.ProjectionGuard

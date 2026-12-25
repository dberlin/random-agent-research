module

public import MinCostVanishing
public import RankValue
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
noncomputable section
namespace SliceCore.Rect
open Classical Module

variable {I F : Type} [Field F] {X : I → Type} {T : (∀ i, X i) → F} {k : ℕ}

/-- The family retains the original indices, including repetitions. -/
def Decomp.factorsAt (D : Decomp T k) (i : I) (j : {j // D.slot j = i}) : X i → F :=
  j.property ▸ D.factor j.val

def Decomp.factorSpan (D : Decomp T k) (i : I) :=
  Submodule.span F (Set.range (D.factorsAt i))

variable [∀ i, Fintype (X i)]

def Decomp.annihilator (D : Decomp T k) (i : I) := dotPerp (D.factorSpan i)

theorem Decomp.mem_annihilator (D : Decomp T k) (i : I) (x : X i → F) :
    x ∈ D.annihilator i ↔ ∀ j, D.factorsAt i j ⬝ᵥ x = 0 := by
  rw [annihilator, mem_dotPerp]
  constructor
  · exact fun h j => h _ (Submodule.subset_span (Set.mem_range_self j))
  · intro h y hy
    rw [dotProduct_comm]
    exact kill_span (A := D.factorsAt i) (fun j => (dotProduct_comm _ _).trans (h j)) hy

theorem Decomp.codim_annihilator (D : Decomp T k) (i : I) :
    finrank F ((X i → F) ⧸ D.annihilator i) = finrank F (D.factorSpan i) := by
  rw [← finrank_dotPerp, annihilator, dotPerp_dotPerp]

variable [Fintype I]

/-- The cost in the paper: only the input spaces, not `H s`, enter. -/
def contractionCost (T : (∀ i, X i) → F) (s : I) (H : ∀ i, Submodule F (X i → F)) :=
  (∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ H i)) + finrank F (contractedSpace T s H)

private theorem split_sum (s : I) (f : I → ℕ) :
    (∑ i : {i // i ≠ s}, f i) + f s = ∑ i, f i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i = s) f, add_comm]
  simp

omit [∀ i, Fintype (X i)] in
private theorem Decomp.count (D : Decomp T k) (s : I) :
    (∑ i : {i // i ≠ s}, Fintype.card {j // D.slot j = i.val}) +
      Fintype.card {j // D.slot j = s} = k := by
  rw [split_sum s (fun i => Fintype.card {j // D.slot j = i}), ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv D.slot), Fintype.card_fin]

/-- Contraction against vectors killing all input factors leaves only output factors. -/
theorem Decomp.contractedSpace_le (D : Decomp T k) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (hH : ∀ i, i ≠ s → H i ≤ D.annihilator i) :
    contractedSpace T s H ≤ D.factorSpan s := by
  apply (contractedSpace_le_iff T s H _).mpr
  intro h hh hs
  have all (i : I) : h i ∈ D.annihilator i := by
    by_cases hi : i = s
    · subst i; exact hs
    · exact hH i hi (hh i hi)
  apply (uses_iff_vanishes T D.slot D.factor).mp ⟨D.rest, D.away, D.eq_sum⟩ h
  intro j
  exact (D.mem_annihilator _ _).mp (all (D.slot j)) ⟨j, rfl⟩

private theorem Decomp.input_bound (D : Decomp T k) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (hH : ∀ i, i ≠ s → D.annihilator i = H i) :
    (∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ H i)) ≤
      ∑ i : {i // i ≠ s}, Fintype.card {j // D.slot j = i.val} := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hH i i.property, D.codim_annihilator]
  exact finrank_range_le_card (D.factorsAt i)

/-- Necessity requires *equality* of the input kernels. Just killing the
input factors on `H` need not pay the codimensions of those smaller spaces. -/
theorem Decomp.contractionCost_le (D : Decomp T k) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (hH : ∀ i, i ≠ s → D.annihilator i = H i) :
    contractionCost T s H ≤ k := by
  have incl := D.contractedSpace_le s H (fun i hi => (hH i hi).ge)
  exact (Nat.add_le_add (D.input_bound s H hH) ((Submodule.finrank_mono incl).trans
    (finrank_range_le_card (D.factorsAt s)))).trans (D.count s).le

private theorem spanning_list {A : Type} [Fintype A] (W : Submodule F (A → F))
    (n : ℕ) (hn : finrank F W ≤ n) :
    ∃ f : Fin n → A → F, Submodule.span F (Set.range f) = W := by
  let b := Module.finBasis F W
  let f (j : Fin n) := if hj : j.val < finrank F W then (b ⟨j.val, hj⟩).val else 0
  refine ⟨f, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j, rfl⟩
    unfold f
    split
    · exact Subtype.property _
    · exact W.zero_mem
  · intro y hy
    let z : W := ⟨y, hy⟩
    have eq := congrArg W.subtype (b.sum_repr z)
    rw [map_sum] at eq
    change W.subtype z ∈ _
    rw [← eq]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castLE hn, ?_⟩)
    simp [f, j.isLt]

/-- Realize prescribed factor spans using padded bases, not merely an abstract
rank bound. The dependent sum indexes factors from unequal alphabets. -/
private theorem realize_spans (T : (∀ i, X i) → F) (W : ∀ i, Submodule F (X i → F))
    (van : ∀ h : ∀ i, X i → F, (∀ i, h i ∈ dotPerp (W i)) →
      (∑ x, T x * ∏ i, h i (x i)) = 0)
    (n : I → ℕ) (hn : ∀ i, finrank F (W i) ≤ n i) (size : (∑ i, n i) = k) :
    ∃ D : Decomp T k, ∀ i, D.factorSpan i = W i := by
  choose b hb using fun i => spanning_list (W i) (n i) (hn i)
  let e : Fin k ≃ (Σ i, Fin (n i)) := (Fintype.equivFinOfCardEq (by
    simp [Fintype.card_sigma, size])).symm
  let slot := fun j => (e j).1
  let f := fun j => b (e j).1 (e j).2
  have used : Uses T slot f := by
    apply (uses_iff_vanishes T slot f).mpr
    intro h hh
    apply van
    intro i
    rw [← hb, mem_dotPerp]
    intro y hy
    rw [dotProduct_comm]
    apply kill_span _ hy
    intro j
    rw [dotProduct_comm]
    have all (p : Σ i, Fin (n i)) : b p.1 p.2 ⬝ᵥ h p.1 = 0 := by
      obtain ⟨l, rfl⟩ := e.surjective p
      exact hh l
    exact all ⟨i, j⟩
  obtain ⟨r, away, eq⟩ := used
  let D : Decomp T k := ⟨slot, f, r, away, eq⟩
  refine ⟨D, fun i => ?_⟩
  rw [← hb i, Decomp.factorSpan]
  apply congrArg (Submodule.span F)
  ext y
  constructor
  · rintro ⟨⟨j, rfl⟩, rfl⟩
    exact ⟨(e j).2, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨l, hl⟩ := e.surjective ⟨i, j⟩
    refine ⟨⟨l, congrArg Sigma.fst hl⟩, ?_⟩
    have transport (p : Σ i, Fin (n i)) (hp : p = ⟨i, j⟩) :
        ((show p.1 = i from congrArg Sigma.fst hp) ▸ b p.1 p.2 : X i → F) = b i j := by
      subst p
      rfl
    exact transport _ hl

/-- A prescribed input annihilator tuple admits a decomposition of exactly `k`
slices iff `a + m ≤ k`. Even at larger lengths the output span can be exactly
`U(H)`; all slack can be filled with zero slices. -/
theorem contractionCost_realize (T : (∀ i, X i) → F) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (fit : contractionCost T s H ≤ k) :
    ∃ D : Decomp T k, (∀ i, i ≠ s → D.annihilator i = H i) ∧
      D.factorSpan s = contractedSpace T s H := by
  let W := Function.update (fun i => dotPerp (H i)) s (contractedSpace T s H)
  have out : W s = contractedSpace T s H := Function.update_self _ _ _
  have inp (i : I) (hi : i ≠ s) : W i = dotPerp (H i) := Function.update_of_ne hi _ _
  have van : ∀ h : ∀ i, X i → F, (∀ i, h i ∈ dotPerp (W i)) →
      (∑ x, T x * ∏ i, h i (x i)) = 0 := by
    intro h hh
    apply (contractedSpace_le_iff T s H (W s)).mp out.ge h _ (hh s)
    intro i hi
    simpa only [inp i hi, dotPerp_dotPerp] using hh i
  let n (i : I) := finrank F (W i) + if i = s then k - contractionCost T s H else 0
  have size : (∑ i, n i) = k := by
    have cost : (∑ i, finrank F (W i)) = contractionCost T s H := by
      rw [← split_sum s, out]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
      rw [inp i i.property, finrank_dotPerp]
    simp only [n, Finset.sum_add_distrib, cost, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Nat.add_sub_of_le fit]
  obtain ⟨D, hd⟩ := realize_spans T W van n (fun _ => Nat.le_add_right _ _) size
  refine ⟨D, fun i hi => ?_, (hd s).trans out⟩
  rw [Decomp.annihilator, hd, inp i hi, dotPerp_dotPerp]

theorem exists_decomp_iff_contractionCost_le (T : (∀ i, X i) → F) (s : I)
    (H : ∀ i, Submodule F (X i → F)) (k : ℕ) :
    (∃ D : Decomp T k, ∀ i, i ≠ s → D.annihilator i = H i) ↔ contractionCost T s H ≤ k := by
  refine ⟨fun ⟨D, h⟩ => D.contractionCost_le s H h, fun fit => ?_⟩
  obtain ⟨D, h, _⟩ := contractionCost_realize T s H fit
  exact ⟨D, h⟩

/-- At the exact fixed-input cost we can use bases in every direction, even
when the chosen inputs do not minimize the cost over all tuples. -/
theorem contractionCost_basis (T : (∀ i, X i) → F) (s : I)
    (H : ∀ i, Submodule F (X i → F)) :
    ∃ D : Decomp T (contractionCost T s H), (∀ i, i ≠ s → D.annihilator i = H i) ∧
      D.factorSpan s = contractedSpace T s H ∧ ∀ i, LinearIndependent F (D.factorsAt i) := by
  obtain ⟨D, hH, out⟩ := contractionCost_realize T s H (le_refl _)
  have total : (∑ i, finrank F (D.factorSpan i)) = contractionCost T s H := by
    rw [← split_sum s, out]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← D.codim_annihilator, hH i i.property]
  refine ⟨D, hH, out, fun i => ?_⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change _ ≤ finrank F (D.factorSpan i)
  rw [← split_sum i] at total
  have cnt := D.count i
  have other := D.input_bound i D.annihilator (fun _ _ => rfl)
  simp_rw [D.codim_annihilator] at other
  omega

/-- A minimum decomposition attains the lower bound in every orientation. -/
theorem Decomp.minimal_cost (D : Decomp T k) (hmin : HasRank T k) (s : I) :
    (∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ D.annihilator i)) +
      finrank F (contractedSpace T s D.annihilator) = k := by
  refine le_antisymm (D.contractionCost_le s D.annihilator (fun _ _ => rfl)) ?_
  obtain ⟨D', _, _⟩ := contractionCost_realize T s D.annihilator (le_refl _)
  exact hmin.2 _ ⟨D'⟩

/-- Neither a redundant output factor nor a proper excess over the contraction
space is possible at minimum length. Each input direction has the same
property by choosing it as the output instead. -/
theorem Decomp.minimal_output (D : Decomp T k) (hmin : HasRank T k) (s : I) :
    D.factorSpan s = contractedSpace T s D.annihilator ∧
    Fintype.card {j // D.slot j = s} = finrank F (contractedSpace T s D.annihilator) ∧
    (∑ i : {i // i ≠ s}, Fintype.card {j // D.slot j = i.val}) =
      ∑ i : {i // i ≠ s}, finrank F ((X i → F) ⧸ D.annihilator i) := by
  have cost := D.minimal_cost hmin s
  have cnt := D.count s
  have inp := D.input_bound s D.annihilator (fun _ _ => rfl)
  have incl := D.contractedSpace_le s D.annihilator (fun _ _ => le_rfl)
  have low := Submodule.finrank_mono incl
  have high : finrank F (D.factorSpan s) ≤ Fintype.card {j // D.slot j = s} :=
    finrank_range_le_card (D.factorsAt s)
  exact ⟨(Submodule.eq_of_le_of_finrank_le incl (by omega)).symm, by omega, by omega⟩

/-- Paper, line 32: independence of the indexed factors, not just the distinct
vectors, separately in each direction of each minimum decomposition. -/
theorem Decomp.minimal_independent (D : Decomp T k) (hmin : HasRank T k) (s : I) :
    LinearIndependent F (D.factorsAt s) := by
  obtain ⟨eq, card, _⟩ := D.minimal_output hmin s
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change _ = finrank F (D.factorSpan s)
  rwa [eq]

/-- Minimization over all input spaces, with no restriction on the unused
output entry of the tuple. The minimum is attained even for the zero table. -/
theorem rank_isLeast_contractionCost [Nonempty I] (T : (∀ i, X i) → F) (s : I) :
    IsLeast (Set.range (contractionCost T s)) (rank T) := by
  obtain ⟨D⟩ := (has_rank T).1
  refine ⟨⟨D.annihilator, D.minimal_cost (has_rank T) s⟩, ?_⟩
  rintro _ ⟨H, rfl⟩
  obtain ⟨D', _, _⟩ := contractionCost_realize T s H (le_refl _)
  exact (has_rank T).2 _ ⟨D'⟩

#check Decomp.contractedSpace_le
#print axioms Decomp.contractedSpace_le
#check contractionCost_realize
#print axioms contractionCost_realize
#check exists_decomp_iff_contractionCost_le
#print axioms exists_decomp_iff_contractionCost_le
#check contractionCost_basis
#print axioms contractionCost_basis
#check Decomp.minimal_cost
#print axioms Decomp.minimal_cost
#check Decomp.minimal_output
#print axioms Decomp.minimal_output
#check Decomp.minimal_independent
#print axioms Decomp.minimal_independent
#check rank_isLeast_contractionCost
#print axioms rank_isLeast_contractionCost
end SliceCore.Rect

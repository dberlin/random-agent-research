module

public import PowerIteration
public import MinCost

/-! The starting potential, the largest rank on a valid box and the least
rank of a single completion. Validity is quantified over tuples, so all
empty boxes are included even if some other sides have a conflict. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags PivotSchedule

variable {I L F : Type} [Fintype I] [Field F] {X : I → Type} [∀ i, Fintype (X i)]
  {R : I → I → Prop} {label : ∀ i, X i → L} {s : ℝ}

/-- A nonzero product coefficient must detect a singleton factor. -/
private theorem detects {T : (∀ i, X i) → F} {k : ℕ} (D : Rect.Decomp T k)
    (b : ∀ i, Basis (X i) F (X i → F)) (e : ∀ i, X i) (ne : coeff b T e ≠ 0) :
    ∃ j, (b (D.slot j)).repr (D.factor j) (e (D.slot j)) ≠ 0 := by
  let h := fun i (x : X i) => (b i).equivFun (Pi.basisFun F (X i) x) (e i)
  have pairing (i : I) (v : X i → F) : v ⬝ᵥ h i = (b i).repr v (e i) := by
    have eq := congrArg (fun f => (b i).equivFun f (e i)) ((Pi.basisFun F (X i)).sum_repr v)
    simpa only [dotProduct,h,Pi.basisFun_repr,map_sum,Finset.sum_apply,map_smul,
      Pi.smul_apply,smul_eq_mul,Basis.equivFun_apply] using eq
  by_contra! kill
  apply ne
  rw [coeff,productBasis,Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]
  change act (fun i => (b i).equivFun.toLinearMap) T e = 0
  exact (Rect.uses_iff_vanishes T D.slot D.factor).mp ⟨D.rest,D.away,D.eq_sum⟩ h
    (fun j => (pairing _ _).trans (kill j))

variable [Nonempty I]

/-- Transport the singleton factors, each with unit weight, to bases of the
original function spaces. Dependent or zero factors can only lower cost. -/
theorem energy_le_rank (hs : 1 < s) (T : (∀ i, X i) → F) :
    energy s (fun _ => 1) (fun _ : Unit => T) ≤ Rect.rank T := by
  obtain ⟨D⟩ := (Rect.has_rank T).1
  choose b w _ tr _ using fun i => exists_common_transport (Pi.basisFun F (X i))
    (D.factorsAt i) (fun _ => 1) (D.factorsAt i) (fun _ => 1)
  have cov : Simultaneous b (fun _ : Unit => T) w := by
    refine ⟨fun i => (tr i).nonneg,fun _ e ne => ?_⟩
    obtain ⟨j,hj⟩ := detects D b e ne
    have one : 1 ≤ w (D.slot j) (e (D.slot j)) :=
      (tr (D.slot j)).le_of_repr_ne_zero (i:=⟨j,rfl⟩) hj
    exact one.trans (single_le_sum (f:=fun i => w i (e i))
      (fun i _ => (tr i).nonneg _) (mem_univ _))
  refine (cov.energy_le hs (fun _ => zero_lt_one)).trans ?_
  have cnt : (∑ i, Fintype.card {j // D.slot j = i}) = Rect.rank T := by
    rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv D.slot),Fintype.card_fin]
  rw [← cnt,Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  have cost := (tr i).sum_le (fun _ => zero_le_one) (fun x => x^s)
    (Real.zero_rpow (by linarith : s ≠ 0)) (fun x hx => Real.rpow_nonneg hx.le _)
  simp only [Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at cost
  simp only [one_mul]
  exact cost.trans (Nat.cast_le.mpr (card_le_univ _))

def ValidBox (R : I → I → Prop) (label : ∀ i, X i → L) (S : ∀ i, Finset (X i)) : Prop :=
  ∀ x : ∀ i, S i, Valid R label (fun i => (x i).val)

theorem rank_maximizer (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    ∃ S, ValidBox R label S ∧ ∀ C, ValidBox R label C →
      Rect.rank (box T C ()) ≤ Rect.rank (box T S ()) := by
  let tests := univ.filter (ValidBox R label)
  have ne : tests.Nonempty := ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun x =>
    (notMem_empty _ (x (Classical.arbitrary I)).property).elim⟩⟩
  obtain ⟨S,hs,max⟩ := tests.exists_max_image (fun C => Rect.rank (box T C ())) ne
  exact ⟨S,(mem_filter.mp hs).2,fun C h => max C (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def testRank (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) : ℕ :=
  Rect.rank (box T (rank_maximizer R label T).choose ())

theorem testRank_greatest (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    IsGreatest {n | ∃ S, ValidBox R label S ∧ Rect.rank (box T S ()) = n} (testRank R label T) := by
  have h := (rank_maximizer R label T).choose_spec
  refine ⟨⟨_,h.1,rfl⟩,?_⟩
  rintro _ ⟨S,ok,rfl⟩
  exact h.2 S ok

theorem maximum_le_testRank (hs : 1 < s) (R : I → I → Prop) (label : ∀ i, X i → L)
    (T : (∀ i, X i) → F) : testMaximum s R label T ≤ testRank R label T := by
  let S := (maximizing_test s R label T).choose
  have ok : Admissible R label S := (maximizing_test s R label T).choose_spec.1
  have valid : ValidBox R label S := fun x i j h =>
    ok i _ (x i).property j (mem_univ _) h _ (x j).property
  exact (energy_le_rank hs (box T S ())).trans
    (Nat.cast_le.mpr ((testRank_greatest R label T).2 ⟨S,valid,rfl⟩))

theorem completion_exists (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    ∃ n, ∃ W : (∀ i, X i) → F, (∀ x, Valid R label x → W x = T x) ∧ Rect.rank W = n :=
  ⟨_,T,fun _ _ => rfl,rfl⟩

def completionRank (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) : ℕ :=
  Nat.find (completion_exists R label T)

theorem completionRank_least (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    IsLeast {n | ∃ W : (∀ i, X i) → F, (∀ x, Valid R label x → W x = T x) ∧ Rect.rank W = n}
      (completionRank R label T) :=
  ⟨Nat.find_spec (completion_exists R label T),fun _ h => Nat.find_min' (completion_exists R label T) h⟩

theorem testRank_le_completionRank (R : I → I → Prop) (label : ∀ i, X i → L) (T : (∀ i, X i) → F) :
    testRank R label T ≤ completionRank R label T := by
  obtain ⟨W,agree,hW⟩ := (completionRank_least R label T).1
  obtain ⟨S,ok,hS⟩ := (testRank_greatest R label T).1
  rw [← hW,← hS]
  obtain ⟨D⟩ := (Rect.has_rank W).1
  exact (Rect.has_rank _).2 _ ⟨⟨D.slot,fun j v => D.factor j v.val,
    fun j x => D.rest j (fun i => (x i).val),
    fun j x y h => D.away j _ _ (fun i hi => congrArg Subtype.val (h i hi)),
    fun x => (agree _ (ok x)).symm.trans (D.eq_sum _)⟩⟩

#check energy_le_rank
#print axioms energy_le_rank
#check rank_maximizer
#print axioms rank_maximizer
#check completion_exists
#print axioms completion_exists
#check testRank_greatest
#print axioms testRank_greatest
#check maximum_le_testRank
#print axioms maximum_le_testRank
#check completionRank_least
#print axioms completionRank_least
#check testRank_le_completionRank
#print axioms testRank_le_completionRank
end SliceCore.TensorTransport.Power

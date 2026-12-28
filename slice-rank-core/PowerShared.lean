module

public import PowerIteration
public import MinCost

/-! A prescribed singleton list shared by all members. Partners may depend
on the member; no slice can use the member index as its singleton. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module TwoFlags

variable {I F R : Type} [Fintype I] [Field F] {X : I → Type} [∀ i, Fintype (X i)]
  {T : R → (∀ i, X i) → F} {n : ℕ} {s : ℝ}

/-- A nonzero product coefficient must detect a singleton factor. -/
theorem uses_detects {T : (∀ i, X i) → F} {k : ℕ} {slot : Fin k → I}
    {factor : ∀ j, X (slot j) → F} (use : Rect.Uses T slot factor)
    (b : ∀ i, Basis (X i) F (X i → F)) (e : ∀ i, X i) (ne : coeff b T e ≠ 0) :
    ∃ j, (b (slot j)).repr (factor j) (e (slot j)) ≠ 0 := by
  let h := fun i (x : X i) => (b i).equivFun (Pi.basisFun F (X i) x) (e i)
  have pairing (i : I) (v : X i → F) : v ⬝ᵥ h i = (b i).repr v (e i) := by
    have eq := congrArg (fun f => (b i).equivFun f (e i)) ((Pi.basisFun F (X i)).sum_repr v)
    simpa only [dotProduct,h,Pi.basisFun_repr,map_sum,Finset.sum_apply,map_smul,
      Pi.smul_apply,smul_eq_mul,Basis.equivFun_apply] using eq
  by_contra! kill
  apply ne
  rw [coeff,productBasis,Basis.map_repr,LinearEquiv.trans_apply,Pi.basisFun_repr]
  change act (fun i => (b i).equivFun.toLinearMap) T e = 0
  exact (Rect.uses_iff_vanishes T slot factor).mp use h
    (fun j => (pairing _ _).trans (kill j))

def Shared (T : R → (∀ i, X i) → F) (n : ℕ) : Prop :=
  ∃ (slot : Fin n → I) (f : ∀ j, X (slot j) → F), ∀ r, Rect.Uses (T r) slot f

/-- A single system of flags for the whole member family. Charge only the
sum of weights, so fractional covers can add their demands before clipping. -/
theorem Shared.cover (h : Shared T n) :
    ∃ (a : ∀ i, Basis (X i) F (X i → F)) (w : ∀ i, X i → ℝ),
      Simultaneous a T w ∧ (∑ i, ∑ x, w i x) ≤ (n : ℝ) := by
  obtain ⟨slot,f,uses⟩ := h
  let g := fun i (j : {j // slot j = i}) => (j.property ▸ f j.val : X i → F)
  choose a w _ tr _ using fun i => exists_common_transport (Pi.basisFun F (X i))
    (g i) (fun _ => 1) (g i) (fun _ => 1)
  refine ⟨a,w,⟨fun i => (tr i).nonneg,fun r e ne => ?_⟩,?_⟩
  · obtain ⟨j,hj⟩ := uses_detects (uses r) a e ne
    have one : 1 ≤ w (slot j) (e (slot j)) :=
      (tr (slot j)).le_of_repr_ne_zero (i:=⟨j,rfl⟩) hj
    exact one.trans (single_le_sum (f:=fun i => w i (e i))
      (fun i _ => (tr i).nonneg _) (mem_univ _))
  · have cnt : (∑ i, Fintype.card {j // slot j = i}) = n := by
      rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv slot),Fintype.card_fin]
    conv_rhs => rw [← cnt,Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have cost := (tr i).sum_le (fun _ => zero_le_one) (fun x => x) rfl (fun _ hx => hx.le)
    simp only [sum_const,nsmul_eq_mul,mul_one] at cost
    exact cost.trans (Nat.cast_le.mpr (card_le_univ _))

/-- Clipping is performed after the demands have been combined. -/
theorem Simultaneous.energy_le_mass [Nonempty I] {a : ∀ i, Basis (X i) F (X i → F)}
    {w : ∀ i, X i → ℝ} (h : Simultaneous a T w) (hs : 1 < s) :
    energy s (fun _ => 1) T ≤ ∑ i, ∑ x, w i x := by
  let v := fun i x => min (w i x) 1
  have nn : 0 ≤ v := fun i x => le_min (h.1 i x) zero_le_one
  have cov : Simultaneous a T v := by
    refine ⟨nn,fun r e ne => ?_⟩
    by_cases small : ∀ i, w i (e i) ≤ 1
    · simpa only [v,fun i => min_eq_left (small i)] using h.2 r e ne
    push Not at small
    obtain ⟨i,hi⟩ := small
    exact (show 1 ≤ v i (e i) from le_min hi.le le_rfl).trans
      (single_le_sum (f := fun j => v j (e j)) (fun j _ => nn j _) (mem_univ i))
  refine (cov.energy_le hs (fun _ => zero_lt_one)).trans
    (sum_le_sum fun i _ => sum_le_sum fun x _ => ?_)
  rw [one_mul]
  exact (Real.rpow_le_self_of_le_one (nn i x) (min_le_right _ _) hs.le).trans (min_le_left _ _)

#print axioms uses_detects
#print axioms Shared.cover
#print axioms Simultaneous.energy_le_mass

end SliceCore.TensorTransport.Power

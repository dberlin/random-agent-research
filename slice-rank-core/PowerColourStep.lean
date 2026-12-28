module

public import PowerColourCount

/-! One recursive reduction: choose all pivots first, then bound the
maximum over every test of the same residual table. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module PivotSchedule

variable {I K L F : Type} [Fintype I] [Nonempty I] [Fintype K] [Field F] {X : I → Type}
  [∀ i, Fintype (X i)] {R : I → I → Prop} {label : ∀ i, X i → L}
  {C : ∀ i, Finset (X i)} {s a : ℝ}

omit [Nonempty I] [Fintype K] in
theorem patch_admissible (symm : ∀ {i j}, R i j → R j i) (hc : Admissible R label C)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j) (k : K) :
    Admissible R label (patch c C (side R label C) k) := by
  let U := univ.filter fun i => c i = k
  have indep : ∀ i ∈ U, ∀ j ∈ U, ¬ R i j := fun i hi j hj h =>
    proper i j h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  unfold patch
  simpa only [U,mem_filter,mem_univ,true_and] using colour_box (R:=R) symm hc U indep

/-- No choice of reference flags or pivots depends on the later test.
The outer cardinality in the maximum is that of the same colour type. -/
theorem interpolate_core (hs : 1 < s) (hs' : s ≤ 2)
    (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j)
    (T : (∀ i, X i) → F) (hc : Admissible R label C)
    (core : (1-colourTolerance s (Fintype.card K))*testMaximum s R label T ≤ boxEnergy s T C) :
    ∃ (V : ∀ i, Submodule F (↥(side R label C i) → F)) (p : Plan R label C V),
      ((∑ i, (p.piv i).card : ℕ) : ℝ) ≤ pivotFactor s (Fintype.card I)*testMaximum s R label T ∧
      testMaximum s R (fun i (x : p.finalSide i) => label i x.val) (p.residual T) ≤
        testMaximum s R label T/2 := by
  let D := side R label C
  choose d z opt _ using fun k => exists_optimum hs (fun _ => zero_le_one) (box T (patch c C D k))
  have price (k : K) : boxEnergy s T (patch c C D k) ≤ testMaximum s R label T :=
    box_le_maximum s T (patch_admissible (R:=R) symm hc c proper k)
  let V := high s c C D d z
  obtain ⟨p⟩ := plan_exists (R:=R) (label:=label) (C:=C) (F:=F) symm irr V
  refine ⟨V,p,(Nat.cast_le.mpr p.size).trans (high_total hs c T d z opt price),?_⟩
  apply residual_maximum (R:=R) hs symm hc p T
  intro Y Z hz inc q hq M kill
  exact patch_contraction hs hs' c T d z opt price core (box_le_maximum s T hz) inc q hq M kill

/-- The full geometric step, including maximization and the floor cap.
`Plan.complete` restores the original table from any completion of this
particular residual, with the cardinal charges given here. -/
theorem colour_step (ha : 1 ≤ a) (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j) (label : ∀ i, X i → L)
    (T : (∀ i, X i) → F) :
    let s := 1+1/a
    let d := (Fintype.card I : ℝ)
    let A := testMaximum s R label T
    let b := ⌊8*a^2*(2*d)^s*Fintype.card K*A⌋₊
    ∃ (C : ∀ i, Finset (X i)) (V : ∀ i, Submodule F (↥(side R label C i) → F)) (p : Plan R label C V),
      Admissible R label C ∧ (∀ i, (C i).card ≤ b) ∧
      ((∑ i, (p.piv i).card : ℕ) : ℝ) ≤ pivotFactor s (Fintype.card I)*A ∧
      testMaximum s R (fun i (x : p.finalSide i) => label i x.val) (p.residual T) ≤ A/2 := by
  have : Nonempty K := Nonempty.map c inferInstance
  have hc : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have ap : 0 < a := by linarith
  have sp : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr ap)
  have le : 1+1/a ≤ 2 := by linarith only [(div_le_one ap).mpr ha]
  obtain ⟨C,adm,small,core⟩ := maximizing_core ha hc R label T
  obtain ⟨V,p,cost,half⟩ := interpolate_core (R:=R) (label:=label) (C:=C) sp le symm irr c proper T adm core
  exact ⟨C,V,p,adm,small,cost,half⟩

#check patch_admissible
#print axioms patch_admissible
#check interpolate_core
#print axioms interpolate_core
#check colour_step
#print axioms colour_step
end SliceCore.TensorTransport.Power

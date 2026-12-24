module

public import JointOne

@[expose] public section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

/-- A fresh test charges the column support against the dimension lost. -/
theorem half_step {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    (W : Submodule F (X → Y → F)) (y : Unit → Y → F) (e : ℕ)
    (price : ∀ U : Submodule F (X → F),
      finrank F (W ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤ finrank F U + e)
    (dy : Partials W (columnKernel W y) (Function.uncurry y) (fun _ : Empty => 0)) :
    2 * finrank F (columnKernel W y) ≤ finrank F W + e := by
  have support : finrank F (columns (columnKernel W y)) ≤
      finrank F (W.map (columnEvaluation y)) := by
    let U := columns (columnKernel W y)
    have inj : Function.Injective (U.subtype.compLeft Unit) :=
      fun _ _ h => funext fun t => Subtype.ext (congrFun h t)
    have dim := (LinearEquiv.ofInjective _ inj).finrank_eq
    rw [LinearMap.range_compLeft, range_subtype, Module.finrank_pi_fintype] at dim
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul] at dim
    rw [dim]
    exact Submodule.finrank_mono (column_image W y dy)
  let f := (columnEvaluation y).comp W.subtype
  have rank := f.finrank_range_add_finrank_ker
  have nullity := Submodule.finrank_map_le W.subtype f.ker
  unfold f at rank nullity
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp] at rank
  rw [LinearMap.ker_comp, map_comap_eq, range_subtype] at nullity
  have bound := finrank_columnKernel_le W y e price
  unfold columnKernel at *
  omega

/-- Iterate the rounded halving inequality, including initial dimensions below `e`. -/
theorem iterate_half (d : ℕ → ℕ) (h e : ℕ)
    (step : ∀ i < h, 2 * d (i+1) ≤ d i + e) :
    d h ≤ e + (d 0 - e) / 2^h := by
  induction h with
  | zero => simp; omega
  | succ h ih =>
    have prev := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    have last := step h (Nat.lt_succ_self h)
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega

#check half_step
#print axioms half_step
#check iterate_half
#print axioms iterate_half

end SliceCore.Block.JointKernel

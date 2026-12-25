module
public import Colored

@[expose] public section
namespace PartialComposition.Secret.Linear

abbrev Kept {I L W : Type} (F : Family I L W) := {w : W // F.used w = true}

variable {I L W T A S D : Type} [Fintype L] [DecidableEq S]
variable (F : Family I L W) (R : Type) (decode : (T → A) → S) (label : Option I → Unit → S)
    (pick : ∀ s, D ≃ {a : T → A // decode a = s})

/-- Each retained expansion chooses a row and a digit in the prescribed
decoder fiber independently for each old literal. -/
def retainedEquiv : (Kept F × (L → R × D)) ≃ Kept (F.expand R decode label) where
  toFun x := ⟨(x.1.val, fun l => (x.2 l).1,
    fun l k => (pick (label (some (F.key x.1.val l)) k) (x.2 l).2).val), by
      simp only [Family.expand, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨x.1.property, fun l k => (pick _ (x.2 l).2).property⟩⟩
  invFun z := by
    have h := z.property
    simp only [Family.expand, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (⟨z.val.1, h.1⟩, fun l => (z.val.2.1 l,
      (pick (label (some (F.key z.val.1 l)) ())).symm ⟨z.val.2.2 l (), h.2 l ()⟩))
  left_inv x := by
    refine Prod.ext rfl ?_
    funext l
    exact Prod.ext rfl ((pick (label (some (F.key x.1.val l)) ())).symm_apply_apply (x.2 l).2)
  right_inv z := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    funext l k
    cases k
    simp only [Equiv.apply_symm_apply]

theorem retainedEquiv_key (x : Kept F × (L → R × D)) (i : L × Unit × T) :
    (F.expand R decode label).key (retainedEquiv F R decode label pick x).val i =
      (((x.2 i.1).1, i.2.1), i.2.2,
        (pick (label (some (F.key x.1.val i.1)) i.2.1) (x.2 i.1).2).val i.2.2) := rfl

theorem retainedEquiv_color (x : Kept F × (L → R × D)) :
    (F.expand R decode label).color (retainedEquiv F R decode label pick x).val =
      F.color x.1.val := rfl

#check Kept
#check retainedEquiv
#check retainedEquiv_key
#check retainedEquiv_color
#print axioms retainedEquiv
#print axioms retainedEquiv_key
#print axioms retainedEquiv_color
end PartialComposition.Secret.Linear

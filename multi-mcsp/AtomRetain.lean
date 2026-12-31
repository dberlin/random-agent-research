module

public import AtomLogic

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Schedule
variable {X : Type} {Γ : X → Env} {s : X → ℕ} {v : ∀ x, Slot (s x)} {z : ∀ x, Point (s x)}

lemma value_code (h : Size Γ s) (g : Site (s:=s) Γ v) (input : Input (s:=s) Γ z) :
    P Γ (fun x => value (s x) (v x) (z x)) := by
  have sideBit := guard_code (b:=fun x => (v x).2.2.1) g.side input
  have left := guard_code (b:=fun _ => 0) (N.const 0) input
  have right := guard_code (b:=fun _ => 1) (N.const 1) input
  have cut := term_code (z:=z) (r:=fun x => (v x).2.1) h g.row (g.stage.add (N.const 1)) input.mask
  have sidePart := union_code (z:=z) (i:=fun x => (v x).2.2.2) h g.atom (g.row.add (N.const 1)) input.mask
  have allPart := union_code (z:=z) (i:=fun x => (v x).2.2.2) h g.atom h.rows input.mask
  have finalGate := (left.and allPart).or (right.and allPart)
  have early := g.stage.lt h.width
  have late := g.stage.eq h.width
  have inner := (late.and (sideBit.and sidePart)).or (late.not.and finalGate)
  refine ((early.and (sideBit.and cut)).or (early.not.and inner)).congr fun x => ?_
  by_cases a : (v x).1.val < dim (s x)
  · simp [value,column,a,both]
  by_cases b : (v x).1.val = dim (s x)
  · simp [value,column,b,side,both]
  simp [value,column,a,b,atom,either,side,both]

lemma first_code_at (h : Size Γ s) {j : ∀ x, Fin (slots (s x))} (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => first (s x) ((numbering (s x)).symm (j x))) := by
  let u := fun x => slots (s x)
  let t := fun y : Σ x, Fin (u x) => cube (s y.1)
  let v := fun x => (numbering (s x)).symm (j x)
  let other := fun y : Σ x, Fin (u x) => (numbering (s y.1)).symm y.2
  have g := location (j:=j) h hj
  have h' := h.up u
  have f := location (X:=Σ x, Fin (u x)) (j:=fun y => y.2) h' (N.idx Γ u)
  have h'' := h'.up t
  have p := point (X:=Σ y, Fin (t y)) (j:=fun z => z.2) h'' (N.idx (ext Γ u) t)
  have diff := (h'.volume.all (fun y a =>
    value (s y.1) (other y) ((coordinates (s y.1)).symm a) ↔
    value (s y.1) (v y.1) ((coordinates (s y.1)).symm a))
    ((value_code h'' (f.up t) p).iff (value_code h'' ((g.up u).up t) p))).not
  have num : N Γ (fun x => (numbering (s x) (v x)).val) :=
    hj.congr fun x => (congrArg Fin.val ((numbering (s x)).apply_symm_apply (j x))).symm
  refine (enabled_code h g).and (h.total.all (fun x a =>
    a.val < (numbering (s x) (v x)).val → enabled (s x) ((numbering (s x)).symm a) →
    ¬ ∀ b : Fin (cube (s x)), value (s x) ((numbering (s x)).symm a) ((coordinates (s x)).symm b) ↔
      value (s x) (v x) ((coordinates (s x)).symm b)) ?_)
  exact ((N.idx Γ u).lt (num.up u)).imp ((enabled_code h' f).imp diff)

end Multi.UnorderedGap.Atoms

module

public import CoverSource

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Source
open Exec Classical Finset

abbrev row (x : Source) (r : Fin x.layout.h) := x.data.row (finCongr (row_count x.data) r)

variable {X : Type} {z : X → Source} {Γ : X → Env} {k : ℕ}
    {r : ∀ x, Fin (z x).layout.h} {i : ∀ x, Fin (z x).E.card}

private lemma splitRow {D : Type} {b a : ℕ} (e : D ≃ Fin b) (h : a = 2*2^b) (j : Fin a) :
    j.val % 2^b = (maskEquiv e ((rowEquiv e).symm (finCongr h j)).2).val ∧
    (j.val / 2^b = 1 ↔ ((rowEquiv e).symm (finCongr h j)).1 = true) := by
  have m := rowMod e ((rowEquiv e).symm (finCongr h j))
  have d := rowDiv e ((rowEquiv e).symm (finCongr h j))
  rw [Equiv.apply_symm_apply] at m d
  change j.val / 2^b = _ at d
  exact ⟨m,by rw [d,Bool.toNat_eq_one]⟩

lemma row_address (under : Under Γ ports z k) (hr : N Γ (fun x => (r x).val)) :
    N Γ (fun x => (rankMask (z x).n ((z x).row (r x)).2).val) ∧
    P Γ (fun x => ((z x).row (r x)).1 = true) := by
  have power := masks (under.lift vertices) (fun x => (z x).hn)
  have eq (x : X) := splitRow (coord (z x).n) (row_count (z x).data) (r x)
  refine ⟨(hr.mod power).congr ?_, ((hr.div power).eq (N.const 1)).congr ?_⟩
  · intro x
    dsimp only [rankMask,row,Check.Data.row,data,witness]
    exact (eq x).1
  · intro x
    dsimp only [row,Check.Data.row,data,witness]
    exact (eq x).2

lemma read_member (under : Under Γ ports z k) (hi : N Γ (fun x => (i x).val))
    {v : ∀ x, Fin (z x).n} (hv : N Γ (fun x => (v x).val)) :
    P Γ (fun x => (z x).layout.incidence (i x) (v x)) := by
  let a := fun x => (v x).val + (z x).n*(i x).val
  have pos : N Γ a := hv.add ((under.lift vertices).mul hi)
  have bit : N Γ (fun x => bitAt (z x).incidence (a x)) :=
    (N.read (k+3) pos).congr fun x => congrFun (under x 3) (a x)
  refine (bit.eq (N.const 1)).congr ?_
  intro x
  have h := read_block (z x).layout.incidence (i x) (v x) [] []
  rw [List.nil_append,List.append_nil,List.length_nil,zero_add] at h
  exact h

private lemma edge_rule {D V : Type} (S : V → Finset D) (e : Finset V)
    (b : Bool) (s : Finset D) : edge S e b s ↔ b = true ∧ ∀ v ∈ e, S v ⊆ s :=
  and_congr Iff.rfl biUnion_subset_iff_forall_subset

lemma eval_edge (x : Source) (t : Fin x.E.card) (u : Fin x.layout.h) :
    x.layout.edgeAt t u ↔ (x.row u).1 = true ∧
      ∀ v, x.layout.incidence t v → code x.n v ⊆ (x.row u).2 := by
  let e := (enumerate x.E (x.order t)).val
  have h := congrArg (fun p : x.data.Row => edge (code x.n) e p.1 p.2)
    (verifier_row x.data u)
  exact (Iff.of_eq h).trans (edge_rule (code x.n) e _ _)

lemma compute_edge (under : Under Γ ports z k) (hi : N Γ (fun x => (i x).val))
    (hr : N Γ (fun x => (r x).val)) : P Γ (fun x => (z x).layout.edgeAt (i x) (r x)) := by
  obtain ⟨mask,guard⟩ := row_address (r:=r) under hr
  let n := fun x => (z x).n
  have size := under.lift vertices
  have next : Under (ext Γ n) ports (fun y => z y.1) (k+1) := by
    intro y j; rw [Nat.add_right_comm]; exact under y.1 j
  have mem := read_member (i:=fun y => i y.1) (v:=fun y => y.2) next (hi.up n) (N.idx Γ n)
  have sub := labelSubset (size.up n) (fun y => (z y.1).hn) (fun y => y.2)
    (fun y => ((z y.1).row (r y.1)).2) (N.idx Γ n) (mask.up n)
  exact (guard.and (size.all (fun x v => (z x).layout.incidence (i x) v →
    code (z x).n v ⊆ ((z x).row (r x)).2) (mem.imp sub))).congr fun x => (eval_edge ..).symm

end Multi.CoverScan.Source

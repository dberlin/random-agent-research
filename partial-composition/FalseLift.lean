module

public import FalseDegree
public import LiftFiber

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.FalseSide
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {f : Cube I → Prop}

private def pad (z : Cube I) (a : Cube ↥(zeros z)) (i : I) : Bool :=
  if h : i ∈ zeros z then a ⟨i,h⟩ else true

private def row (z : Cube I) (a : Cube ↥(zeros z)) : Alice I (Fin 2) :=
  fun p => pad z a p.1

private def col (z : Cube I) (a : Cube ↥(zeros z)) : Bob I (Fin 2) :=
  (fun _ => 0,fun i => if z i then true else !(pad z a i))

private lemma pinned (z : Cube I) (a b : Cube ↥(zeros z)) (i : I) (h : z i = true) :
    gadget (row z a) (col z b) i = true := by
  simp [gadget,row,col,pad,zeros,h]

private lemma free (z : Cube I) (a b : Cube ↥(zeros z)) (i : ↥(zeros z)) :
    gadget (row z a) (col z b) i.val = false ↔ a i = b i := by
  have k := (mem_filter.mp i.property).2
  change (pad z a i.val == (if z i.val then true else !(pad z b i.val))) = false ↔ _
  rw [k]
  simp only [pad,dite_eq_left i.property,Bool.false_eq_true,ite_false]
  cases a i <;> cases b i <;> decide

/-- On the zeros of a maximal false point the lift embeds disequality;
    every fixed coordinate, including any unused coordinate, is pinned high. -/
theorem diagonal {z : Cube I} (hz : Maximal (fun y => ¬ f y) z) :
    ∃ A : Cube ↥(zeros z) → Alice I (Fin 2), ∃ B : Cube ↥(zeros z) → Bob I (Fin 2),
      ∀ a b, ¬ f (gadget (A a) (B b)) ↔ a = b := by
  refine ⟨row z,col z,fun a b => ⟨fun h => ?_,fun e => ?_⟩⟩
  · have le : z ≤ gadget (row z a) (col z b) := by
      intro i
      cases k : z i with
      | false => exact bot_le
      | true => exact le_of_eq (pinned z a b i k).symm
    have eq := le_antisymm (hz.2 h le) le
    funext i
    exact (free z a b i).mp (by rw [eq]; exact (mem_filter.mp i.property).2)
  · subst b
    have e : gadget (row z a) (col z a) = z := by
      funext i
      cases k : z i with
      | true => exact pinned z a a i k
      | false => exact (free z a a ⟨i,mem_filter.mpr ⟨mem_univ i,k⟩⟩).mpr rfl
    rw [e]
    exact hz.1

/-- No uniqueness or disjointness requirement is imposed on the cover. -/
def Costs (f : Cube I → Prop) (n : ℕ) :=
  ∀ (T : Type) [Fintype T] (A : T → Alice I (Fin 2) → Prop) (B : T → Bob I (Fin 2) → Prop),
    (∀ x y, ¬f (gadget x y) ↔ ∃ j, A j x ∧ B j y) → n ≤ Fintype.card T

lemma cover {z : Cube I} (hz : Maximal (fun y => ¬ f y) z) : Costs f (2^(zeros z).card) := by
  obtain ⟨X,Y,h⟩ := diagonal hz
  intro T _ A B all
  have diag (a) := (all _ _).mp ((h a a).mpr rfl)
  choose t ha hb using diag
  have inj : Function.Injective t := by
    intro a b e
    exact (h a b).mp ((all _ _).mpr ⟨t a,ha a,e.symm ▸ hb b⟩)
  simpa only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective t inj

end PartialComposition.Pattern.FalseSide

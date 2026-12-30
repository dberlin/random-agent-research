module

public import DenseHCJoin
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace DenseHC.Join
variable {A H I B : Type} [Fintype H]

/-- Equal row cardinalities suffice: swap the two directed differences and
    fix everything else, including every position present on all inputs. -/
theorem stable_of_card {r : (A → Bool) → H → Prop}
    (h : ∀ x, Nat.card {i // r x i} = Nat.card {i // r (fun _ => false) i}) : Stable r := by
  classical
  intro x
  let p := r x
  let q := r (fun _ => false)
  let L := fun i => p i ∧ ¬q i
  let R := fun i => q i ∧ ¬p i
  have eq : Fintype.card {i // L i} = Fintype.card {i // R i} := by
    have split (a b : H → Prop) :
        (Finset.univ.filter (fun i => a i ∧ b i)).card +
        (Finset.univ.filter (fun i => a i ∧ ¬b i)).card = (Finset.univ.filter a).card := by
      simpa only [Finset.filter_filter] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ.filter a) b
    have pq : (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using h x
    have common : Finset.univ.filter (fun i => p i ∧ q i) = Finset.univ.filter (fun i => q i ∧ p i) := by
      ext i
      simp only [Finset.mem_filter,and_comm (a := p i) (b := q i)]
    have hp := split p q
    rw [common] at hp
    have hq := split q p
    simp only [Fintype.card_subtype,L,R]
    omega
  let e := Fintype.equivOfCardEq eq
  let f := fun i => if l : L i then (e ⟨i,l⟩).val else if d : R i then (e.symm ⟨i,d⟩).val else i
  have left (i : {k // L k}) : f i.val = (e i).val := by simp [f,i.property]
  have right (i : {k // R k}) : f i.val = (e.symm i).val := by
    have ne : ¬L i.val := fun h => i.property.2 h.1
    simp [f,ne,i.property]
  have inv (i) : f (f i) = i := by
    by_cases hi : L i
    · rw [left ⟨i,hi⟩,right,e.symm_apply_apply]
    by_cases he : R i
    · rw [right ⟨i,he⟩,left,e.apply_symm_apply]
    simp [f,hi,he]
  refine ⟨⟨f,f,inv,inv⟩,?_,?_⟩
  · intro i
    change p i ↔ q (f i)
    by_cases hi : L i
    · rw [left ⟨i,hi⟩]
      exact iff_of_true hi.1 (e ⟨i,hi⟩).property.1
    by_cases he : R i
    · rw [right ⟨i,he⟩]
      exact iff_of_false he.2 (e.symm ⟨i,he⟩).property.2
    simp only [f,dite_eq_right hi,dite_eq_right he]
    exact ⟨fun h => Classical.byContradiction fun n => hi ⟨h,n⟩,
      fun h => Classical.byContradiction fun n => he ⟨h,n⟩⟩
  · intro i hi
    have hl : ¬L i := fun z => z.2 (hi _)
    have hr : ¬R i := fun z => z.2 (hi x)
    change f i = i
    simp [f,hl,hr]

theorem uniform_of_reduction {u : Bool} (r : SignedReduction I B H u) :
    Uniform (fun x => graphOf (r.p x)) := by
  refine ⟨fun x => (r.legal x).1,?_,fun i => stable_of_card (fun x => (r.fixed x i).1),
    fun i => stable_of_card (fun x => (r.fixed x i).2)⟩
  intro i j
  obtain ⟨b,f,h⟩ := r.signed (i,j)
  exact Or.inr ⟨b,fun v => f v = true,fun x => (congrArg (fun v => v = true) (h x)).to_iff⟩

end DenseHC.Join

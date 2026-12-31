module

public import BranchHistory
import all BranchProjection
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan Classical Finset
variable {n d t p q : ℕ} {w : Writer}

private lemma fan_count {L : List (LNode n)} (inv : StateInv d L)
    (bound : ∀ i : Fin L.length, (L[i.val]'i.isLt).layer ≤ t)
    (j : Fin L.length) : (snapshot inv bound).children j = fanoutOf L j.val := by
  unfold fanoutOf
  rw [← card_range_filter_eq_list_filter]
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ e => Fin.ext e) ?_
  · intro i hi
    have u : uses (L[i.val]'i.isLt).parents j.val := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_range.mpr i.isLt,i.isLt,?_⟩
    cases e : (L[i.val]'i.isLt).parents with
    | none => rw [e] at u; contradiction
    | some x =>
      obtain ⟨a,b,c⟩ := x
      rw [e] at u
      exact decide_eq_true u
  · intro i hi
    obtain ⟨h,hit⟩ := (mem_filter.mp hi).2
    refine ⟨⟨i,h⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change uses L[i].parents j.val
    cases e : L[i].parents with
    | none => rw [e] at hit; contradiction
    | some x =>
      obtain ⟨a,b,c⟩ := x
      rw [e] at hit
      change a = j.val ∨ b = j.val
      exact of_decide_eq_true hit

private lemma intersects {L : List (LNode n)} (inv : StateInv d L)
    (bound : ∀ i : Fin L.length, (L[i.val]'i.isLt).layer ≤ t)
    (i j : Fin L.length) : (snapshot inv bound).meets i j ↔
      ((L[i.val]'i.isLt).formula.supp ∩ (L[j.val]'j.isLt).formula.supp).Nonempty := by
  simp only [Prefix.meets,snapshot,Finset.Nonempty,mem_inter]

private lemma valid_iff {L : List (LNode n)} (ok : Correct w) (inv : StateInv d L)
    (bound : ∀ i : Fin L.length, (L[i.val]'i.isLt).layer ≤ t) :
    Choose w n d t (L.map entry) p q ↔ ValidStep d t L p q := by
  rw [Choose,List.length_map,raw_word inv bound,ok (snapshot inv bound)]
  by_cases hp : p < L.length
  · by_cases hq : q < L.length
    · let a : Fin L.length := ⟨p,hp⟩
      let b : Fin L.length := ⟨q,hq⟩
      have equiv : (if t = 1 then L[q].layer = 0 else L[q].layer ≤ t-2) ↔ L[q].layer ≤ t-2 := by
        split <;> omega
      have bit : bitAt (snapshot inv bound).menu (q+L.length*p) = 1 ↔
          (snapshot inv bound).allowed a b := (snapshot inv bound).menu_bit a b
      rw [and_iff_right hp,and_iff_right hq,bit]
      change (L[p].layer = t-1 ∧ L[q].layer ≤ t-2 ∧
        (snapshot inv bound).children a < d ∧ (snapshot inv bound).children b < d ∧
        ∀ z : Fin L.length, ¬ ((snapshot inv bound).meets z a ∧ (snapshot inv bound).meets z b)) ↔ _
      rw [fan_count inv bound a,fan_count inv bound b]
      constructor
      · rintro ⟨x,y,i,j,no⟩
        refine ⟨hp,hq,x,equiv.mpr y,i,j,?_⟩
        intro z hz meet
        obtain ⟨u,hu,rfl⟩ := List.mem_iff_getElem.mp hz
        exact no ⟨u,hu⟩ ⟨(intersects inv bound _ _).mpr meet.1,(intersects inv bound _ _).mpr meet.2⟩
      · rintro ⟨_,_,x,y,i,j,no⟩
        refine ⟨x,equiv.mp y,i,j,fun z h => ?_⟩
        exact no _ (List.getElem_mem z.isLt) ⟨(intersects inv bound z a).mp h.1,
          (intersects inv bound z b).mp h.2⟩
    · simp [ValidStep,hq]
  · simp [ValidStep,hp]

private lemma project_add {L : List (LNode n)} (hp : p < L.length) (hq : q < L.length) (t : ℕ) (b : Bool) :
    (addNode t L p q b).map entry = append (L.map entry) t p q b := by
  simp [addNode,hp,hq,append,entry]

private lemma lift_prefix {r : List Entry} (ok : Correct w) (ac : Accepted w n d r) :
    ∃ L : List (LNode n), StateInv d L ∧ L.map entry = r := by
  induction ac with
  | root =>
    refine ⟨initNodes n,initNodes_inv _ _,?_⟩
    simp [initial,initNodes,List.map_const',entry,Function.comp_def]
  | @take r t p q b _ ht hmax step ih =>
    obtain ⟨L,inv,rfl⟩ := ih
    have bound (i : Fin L.length) : (L[i.val]'i.isLt).layer ≤ t :=
      hmax _ (List.mem_map.mpr ⟨(L[i.val]'i.isLt),List.getElem_mem i.isLt,rfl⟩)
    have v := (valid_iff ok inv bound).mp step
    have hp : p < L.length := by simpa using step.1
    have hq : q < L.length := by simpa using step.2.1
    exact ⟨_,addNode_inv ht inv v b,project_add hp hq _ _⟩

end Multi.UnorderedGap.Branch

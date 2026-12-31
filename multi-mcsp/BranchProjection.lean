module

public import BranchHistory
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan Classical Finset
variable {n d t : ℕ}

private def entry (v : LNode n) : Entry := ⟨v.layer,v.parents⟩

private lemma recurse {L : List (LNode n)} : StateInv d L → ∀ i : Fin L.length, ∀ a : Fin n,
    (a ∈ (ReadOnce.supp (L[i.val]'i.isLt).formula : Finset (Fin n)) ↔
      i.val = a.val ∨ ∃ j : Fin L.length,
      j.val < i.val ∧ uses (L[i.val]'i.isLt).parents j.val ∧
        a ∈ (ReadOnce.supp (L[j.val]'j.isLt).formula : Finset (Fin n))) := by
  intro inv i a
  have h := StateInv.parents_spec inv i.val i.isLt
  cases e : (L[i.val]'i.isLt).parents with
  | none =>
    rw [e] at h
    have lt : i.val < n := h
    have atom := StateInv.init_atoms inv ⟨i.val,lt⟩
    simp only [uses,false_and,and_false,exists_false,or_false,atom,ReadOnce.supp,mem_singleton]
    exact ⟨fun h => (congrArg Fin.val h).symm,fun h => Fin.ext h.symm⟩
  | some z =>
    obtain ⟨p,q,b⟩ := z
    rw [e] at h
    obtain ⟨hp,hq,form,_⟩ := h
    have ne : i.val ≠ a.val := by
      intro eq
      have same : (L[i.val]'i.isLt) = ⟨.atom a,0,none⟩ := by
        have u := StateInv.init_atoms inv a
        have key : i = (⟨a.val,lt_of_lt_of_le a.isLt (StateInv.init_le inv)⟩ : Fin L.length) := Fin.ext eq
        exact (congrArg L.get key).trans u
      rw [same] at e
      contradiction
    rw [form,ReadOnce.supp,mem_union,or_iff_right ne]
    constructor
    · rintro (left|right)
      · exact ⟨⟨p,hp.trans i.isLt⟩,hp,Or.inl rfl,left⟩
      · exact ⟨⟨q,hq.trans i.isLt⟩,hq,Or.inr rfl,right⟩
    · rintro ⟨j,_,par,mem⟩
      change p = j.val ∨ q = j.val at par
      rcases par with h|h
      · subst p; exact Or.inl mem
      · subst q; exact Or.inr mem

private def snapshot {L : List (LNode n)} (inv : StateInv d L)
    (bound : ∀ i : Fin L.length, (L[i.val]'i.isLt).layer ≤ t) : Prefix :=
  ⟨L.length,n,d,t,fun i j => uses (L[i.val]'i.isLt).parents j.val,fun i => (L[i.val]'i.isLt).layer,
    bound,fun i a => a ∈ (ReadOnce.supp (L[i.val]'i.isLt).formula : Finset (Fin n)),
    recurse inv⟩

private lemma raw_word {L : List (LNode n)} (inv : StateInv d L)
    (bound : ∀ i : Fin L.length, (L[i.val]'i.isLt).layer ≤ t) :
    word n d t (L.map entry) = (snapshot inv bound).tape := by
  unfold word
  rw [List.length_map]
  apply congrArg MatrixInput.tape
  let g (i : ℕ) := ((L.map entry)[i]?).getD ⟨0,none⟩
  have get (i : Fin L.length) : g i.val = entry (L[i.val]'i.isLt) := by
    simp only [g,List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,Option.getD_some]
  have p : (fun i j : Fin L.length => uses (g i.val).gate j.val) =
      (fun i j : Fin L.length => uses (L[i.val]'i.isLt).parents j.val) := by
    funext i j; rw [get]; rfl
  have r : (fun (i : Fin L.length) (j : Fin t) => j.val < (g i.val).level) =
      (fun (i : Fin L.length) (j : Fin t) => j.val < (L[i.val]'i.isLt).layer) := by
    funext i j; rw [get]; rfl
  change layout n d t L.length g = _
  rw [layout,p,r]
  rfl

end Multi.UnorderedGap.Branch

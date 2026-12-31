module

public import CloneLabels
public import PermuteSelector

@[expose] public section
noncomputable section
namespace Multi.Clone
open Finset Classical Lookup
variable {n : ℕ} {E : Finset (Finset (Fin n))}

abbrev Header (E : Finset (Finset (Fin n))) := Addr (E.card+(aux (n^2)).card)
abbrev Payload (E : Finset (Finset (Fin n))) := Pins (CodeBit (n^2)) (Header E) (Addr n)

def names (E : Finset (Finset (Fin n))) : (↥E ⊕ ↥(aux (n^2))) ↪ Finset (Header E) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe])).toEmbedding.trans
    (binaryTag _)

def edgeName (e : ↥E) := names E (.inl e)

def auxName (E : Finset (Finset (Fin n))) (a : Finset (CodeBit (n^2))) : Finset (Header E) :=
  if h : a ∈ aux (n^2) then names E (.inr ⟨a,h⟩) else ∅

def scalar (G : Edges (Fin n) E) : Table (Payload E) :=
  selected G (cloneLabels n) (aux (n^2)) edgeName (auxName E) (binaryTag n)

def pack (h : Finset (Header E)) (a b : Finset (Addr n)) (D : Finset (CodeBit (n^2))) :
    Finset (Payload E) := univ.filter fun pin => match pin with
  | .inl i => i ∈ D
  | .inr (.inl i) => i ∈ h
  | .inr (.inr (.inl i)) => i ∈ a
  | .inr (.inr (.inr i)) => i ∈ b

def sectionAt (G : Edges (Fin n) E) (h : Finset (Header E)) (a b : Finset (Addr n)) :
    Table (CodeBit (n^2)) := fun x D => scalar G x (pack (E:=E) h a b D)

lemma decode (G : Edges (Fin n) E) (h : Finset (Header E)) (a b : Finset (Addr n))
    (x : Bool) (D : Finset (CodeBit (n^2))) :
    sectionAt G h a b x D ↔
      (∃ (e : ↥E) (i j : Fin n), h = edgeName e ∧ a = binaryTag n i ∧ b = binaryTag n j ∧
        edge (cloneLabels n) (pair G (e,i,j)) x D) ∨
      (∃ u : ↥(aux (n^2)), h = names E (.inr u) ∧ a = ∅ ∧ b = ∅ ∧ mono u.val x D) := by
  let R := pack (E:=E) h a b D
  have header_eq (v : Finset (Header E)) : matchBits header v x R ↔ h = v := by
    simp [matchBits,R,pack,header,Finset.ext_iff]
  have first_eq (v : Finset (Addr n)) : matchBits first v x R ↔ a = v := by
    simp [matchBits,R,pack,first,Finset.ext_iff]
  have second_eq (v : Finset (Addr n)) : matchBits second v x R ↔ b = v := by
    simp [matchBits,R,pack,second,Finset.ext_iff]
  have row (dec : DecidablePred (fun i => (Sum.inl i : Payload E) ∈ R)) :
      @Finset.filter _ (fun i => (Sum.inl i : Payload E) ∈ R) dec univ = D := by
    ext
    simp [R,pack]
  have read := lookup G (cloneLabels n) (aux (n^2)) edgeName (auxName E) (binaryTag n) x R
  simp only [header_eq,first_eq,second_eq,row] at read
  refine read.trans (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨u,hu,hh,ha,hb,hm⟩
    exact ⟨⟨u,hu⟩,by simpa only [auxName,dite_eq_left hu] using hh,ha,hb,hm⟩
  · rintro ⟨u,hh,ha,hb,hm⟩
    exact ⟨u.val,u.property,by simpa only [auxName,dite_eq_left u.property] using hh,ha,hb,hm⟩

lemma edge_section (G : Edges (Fin n) E) (e : ↥E) (i j : Fin n) :
    sectionAt G (edgeName e) (binaryTag n i) (binaryTag n j) =
      edge (cloneLabels n) (pair G (e,i,j)) := by
  funext x D
  apply propext
  rw [decode]
  simp [edgeName]

lemma aux_section (G : Edges (Fin n) E) (u : ↥(aux (n^2))) :
    sectionAt G (names E (.inr u)) ∅ ∅ = mono u.val := by
  funext x D
  apply propext
  rw [decode]
  simp [edgeName]

/-- Addresses not assigned to one of the actual sections return false on
    the entire original cube, even with two unused clone indices. -/
lemma unused_zero (G : Edges (Fin n) E) (h : Finset (Header E)) (a b : Finset (Addr n))
    (noEdge : ¬∃ (e : ↥E) (i j : Fin n), h = edgeName e ∧ a = binaryTag n i ∧ b = binaryTag n j)
    (noAux : ¬∃ u : ↥(aux (n^2)), h = names E (.inr u) ∧ a = ∅ ∧ b = ∅) :
    sectionAt G h a b = fun _ _ => False := by
  funext x D
  apply propext
  rw [decode,iff_false]
  rintro (⟨e,i,j,hh,ha,hb,_⟩ | ⟨u,hh,ha,hb,_⟩)
  · exact noEdge ⟨e,i,j,hh,ha,hb⟩
  · exact noAux ⟨u,hh,ha,hb⟩

end Multi.Clone

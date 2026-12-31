module

public import GapColumns
public import GapFrame

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Classical

lemma joined (v : Check.Data) (l k : List (Bits v.D)) {a e h : ℕ}
    (f : Fin a → Fin h → Prop) (g : Fin e → Fin h → Prop)
    (hl : l.length = a) (hk : k.length = e) (hh : h = v.height)
    (left : ∀ i r, f i r ↔ l.get (finCongr hl.symm i) (v.row (finCongr hh r)) = true)
    (right : ∀ i r, g i r ↔ k.get (finCongr hk.symm i) (v.row (finCongr hh r)) = true)
    (i : Fin (l++k).length) (r : Fin v.height) :
    bitAt (block f ++ block g) (r.val + v.height*i.val) = 1 ↔ (l++k).get i (v.row r) = true := by
  subst a e h
  rw [List.get_eq_getElem]
  by_cases p : i.val < l.length
  · rw [List.getElem_append_left p]
    let u : Fin l.length := ⟨i,p⟩
    have hit := (read_block f u r [] (block g)).trans (left u r)
    simp only [List.nil_append,List.length_nil,zero_add] at hit
    exact hit
  have le := le_of_not_gt p
  rw [List.getElem_append_right le]
  have bound : i.val < l.length + k.length := i.isLt.trans_eq List.length_append
  let j : Fin k.length := ⟨i.val-l.length,by omega⟩
  have hit := (read_block g j r (block f) []).trans (right j r)
  have pos : (block f).length + (r.val+v.height*j.val) = r.val+v.height*i.val := by
    have t : v.height*(l.length+j.val) = v.height*i.val := congrArg (v.height*·) (Nat.add_sub_of_le le)
    rw [Nat.mul_add] at t
    rw [block_length,Nat.mul_comm l.length]
    omega
  rw [List.append_nil,pos] at hit
  exact hit

private lemma batch_get {X Y : Type} {A : Finset X} (L : Fin A.card ≃ ↥A) (f : X → Y)
    (i : Fin A.card) :
    (batch L f).get (finCongr (batch_size L f).symm i) = f (L i).val := by
  have hi : i.val < (batch L f).length := i.isLt.trans_eq (batch_size L f).symm
  change (batch L f)[i.val]'hi = _
  simp [batch]

namespace SourceData
variable (z : Source)

abbrev edges := z.order.trans (enumerate z.E)
abbrev data (s : ℕ) : Check.Data := {z.data with out := outputs z.E (edges z), s := s}

def tables := block z.layout.auxAt ++ block z.layout.edgeAt

lemma encode_tables (s : ℕ) :
    frame z.data.b (base z.E) s (tables z) = encode (coord z.n) (outputs z.E (edges z)) s := by
  let v := data z s
  have hl : (auxList z.n).length = (aux z.n).card := batch_size ..
  have hk : (edgeList (edges z)).length = z.E.card := batch_size ..
  have length : v.out.length = base z.E := (permutes z.E (edges z)).length_eq.trans (columns_length _)
  rw [← length]
  refine encode_frame v _ ?_ ?_
  · rw [length,tables,List.length_append,block_length,block_length,base,Nat.add_mul]
    change (aux z.n).card * rows z.data.D + z.E.card * rows z.data.D = _
    rw [row_count z.data]
  refine joined z.data (auxList z.n) (edgeList (edges z)) z.layout.auxAt z.layout.edgeAt
    hl hk (row_count z.data) ?_ ?_
  · intro i r
    let a := (enumerate (aux z.n) (auxOrder z.n i)).val
    let u := (Fintype.equivFin z.data.Row).symm (verifierRows z.data r)
    change mono a u.1 u.2 ↔ (auxList z.n).get (finCongr hl.symm i) (z.row r) = true
    have e : u = z.row r := verifier_row z.data r
    rw [e]
    have eq := batch_get ((auxOrder z.n).trans (enumerate (aux z.n)))
      (fun b => printBits (mono b)) i
    change (auxList z.n).get (finCongr hl.symm i) = printBits (mono a) at eq
    rw [eq]
    simp [printBits]
  intro i r
  let a := (enumerate z.E (z.order i)).val
  let u := (Fintype.equivFin z.data.Row).symm (verifierRows z.data r)
  change edge (code z.n) a u.1 u.2 ↔ (edgeList (edges z)).get (finCongr hk.symm i) (z.row r) = true
  have e : u = z.row r := verifier_row z.data r
  rw [e]
  have eq := batch_get (edges z) (fun b => printBits (edge (code z.n) b)) i
  change (edgeList (edges z)).get (finCongr hk.symm i) = printBits (edge (code z.n) a) at eq
  rw [eq]
  simp [printBits]

end SourceData
end Multi.CoverScan.Gap

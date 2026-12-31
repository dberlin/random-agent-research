module

public import GapPrinter

@[expose] public section
noncomputable section
namespace Multi.CoverScan.Gap
open Exec Classical OrderReversal
variable {n : ℕ} {E : Finset (Finset (Fin n))} {V W : List Bool → List Bool}

lemma output_spec (hn : 2 ≤ n) (he : Graph E) (L : Fin E.card ≃ ↥E) :
    outputs E L ≠ [] ∧ (outputs E L).Nodup ∧ (∀ u ∈ outputs E L, Positive u) ∧
      (outputs E L).length = base E := by
  obtain ⟨ne,nd,pos,len,_⟩ := vertex_cover hn he
  have p := permutes E L
  have size := p.length_eq.trans len
  have nonempty : 0 < (outputs E L).length := p.length_eq.symm ▸ List.length_pos_iff.mpr ne
  exact ⟨List.length_pos_iff.mp nonempty,p.nodup_iff.mpr nd,fun u h => pos u (p.mem_iff.mp h),size⟩

/-- Agreement is on each certificate, not only on existence of some
    certificate. Neither gate order nor gate multiplicity is changed. -/
theorem same_word (writer : Reduces W) (reader : ReadsWitness V) (hn : 2 ≤ n) (he : Graph E)
    (k : ℕ) (L : Fin E.card ≃ ↥E) (c : List Bool) :
    V (TM.pair (W (request E k L)) c) = [true] ↔
      V (TM.pair (encode (coord n) (columns E) (base E+k)) c) = [true] := by
  let v := witness E (base E+k) []
  let u : Check.Data := {v with out := outputs E L}
  rw [writer E hn k L]
  refine (reader.2 u (output_spec hn he L).1 c).trans (Iff.trans ?_
    (reader.2 v (vertex_cover hn he).1 c).symm)
  refine exists_congr fun l => and_congr Iff.rfl ?_
  exact same_check E L _ l

lemma printed_yes (writer : Reduces W) (reader : ReadsWitness V) (hn : 2 ≤ n) (he : Graph E)
    (k : ℕ) (L : Fin E.card ≃ ↥E) :
    YesTape (W (request E k L)) ↔ ∃ C, Cover E C ∧ C.card ≤ k := by
  rw [(word_correct reader _).1]
  simp_rw [same_word writer reader hn he k L]
  rw [← (word_correct reader _).1,yes_encode _ _ _ (vertex_cover hn he).1,
    (vertex_cover hn he).2.2.2.2.2.2]
  simp only [Nat.add_le_add_iff_left]

/-- Obtain a program with budget equal to the number of checked whole
    columns, even when the printed budget is larger. -/
lemma actual (writer : Reduces W) (reader : ReadsWitness V) (hn : 2 ≤ n) (he : Graph E)
    (k : ℕ) (L : Fin E.card ≃ ↥E) {c : List Bool}
    (ok : V (TM.pair (W (request E k L)) c) = [true]) :
    let g := c.length / rows (CodeBit n)
    c.length = g * rows (CodeBit n) ∧ g ≤ base E+k ∧ realizes (columns E) g := by
  intro g
  have accepted := (same_word writer reader hn he k L c).mp ok
  let v := witness E (base E+k) []
  obtain ⟨l,eq,check⟩ := (reader.2 v (vertex_cover hn he).1 c).mp accepted
  have len : c.length = l.length * rows (CodeBit n) := by
    rw [eq,Check.Data.pack_length]
    exact congrArg (l.length * ·) (row_count v).symm
  have p : 0 < rows (CodeBit n) := Fintype.card_pos
  have eg : g = l.length := by unfold g; rw [len,Nat.mul_div_cancel _ p]
  rw [eg]
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at check
  refine ⟨len,check.1.1,(verify_iff _ _).mpr ⟨l,le_rfl,?_⟩⟩
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨le_rfl,check.1.2⟩,check.2⟩

end Multi.CoverScan.Gap

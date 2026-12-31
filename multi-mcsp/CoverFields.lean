module

public import CoverTape

@[expose] public section
noncomputable section
namespace Multi.CoverScan.MatrixInput
open Exec Classical

def input (z : MatrixInput) := TM.wordEnv z.tape

private lemma run {z : MatrixInput} {a b : List Bool} {k : ℕ}
    (eq : z.tape = a ++ (TM.unary k ++ false :: b)) {i : ℕ} (hi : i ≤ k) :
    bitAt z.tape (a.length+i) = 1 ↔ i < k := by
  rw [eq,bitAt,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rcases hi.eq_or_lt with rfl|hlt
  · simp
  · rw [List.getElem?_append_left (by simpa using hlt)]
    simp [TM.unary,hlt]

private lemma field {a : MatrixInput → List Bool} {k : MatrixInput → ℕ}
    (start : N input (fun z => (a z).length))
    (decomp : ∀ z, ∃ b, z.tape = a z ++ (TM.unary (k z) ++ false :: b)) : N input k := by
  let L (z : MatrixInput) := z.tape.length
  let ones (z) (j : Fin (L z)) := ∀ i : Fin (j.val+1), bitAt z.tape ((a z).length+i.val) = 1
  have len : N input L := N.read 0 (N.const 0)
  have test : P (ext input L) (fun y => ones y.1 y.2) := by
    apply ((N.idx input L).add (N.const 1)).all (fun y i => bitAt y.1.tape ((a y.1).length+i.val) = 1)
    exact (N.read 3 (((start.up L).up _).add (N.idx _ _))).eq (N.const 1)
  refine (len.count ones test).congr fun z => ?_
  obtain ⟨b,hb⟩ := decomp z
  have le : k z ≤ L z := by unfold L; rw [hb]; simp; omega
  trans (Finset.univ.filter fun j : Fin (L z) => j.val < k z).card
  · apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_contra! he
      exact (Nat.lt_irrefl _) ((run hb le_rfl).mp (h ⟨k z,by omega⟩))
    · intro hj i
      exact (run hb (by omega : i.val ≤ k z)).mpr (by omega)
  · rw [Fin.card_filter_val_lt]; omega

def next (a : List Bool) (k : ℕ) := a ++ (TM.unary k ++ [false])
private lemma advance {a : MatrixInput → List Bool} {k : MatrixInput → ℕ}
    (x : N input (fun z => (a z).length)) (y : N input k) :
    N input (fun z => (next (a z) (k z)).length) := by
  exact (x.add (y.add (N.const 1))).congr fun _ => by simp [next]

theorem dimensions : N input n ∧ N input a ∧ N input e ∧ N input g ∧ N input h := by
  let p₀ := fun _ : MatrixInput => ([] : List Bool)
  let p₁ := fun z => next (p₀ z) z.n
  let p₂ := fun z => next (p₁ z) z.a
  let p₃ := fun z => next (p₂ z) z.e
  let p₄ := fun z => next (p₃ z) z.g
  have zero : N input (fun z => (p₀ z).length) := N.const 0
  have hn : N input n := by
    apply field zero
    intro z; simp [tape,fields,p₀]
  have one : N input (fun z => (p₁ z).length) := advance zero hn
  have ha : N input a := by
    apply field one
    intro z; simp [tape,fields,p₁,p₀,next]
  have two : N input (fun z => (p₂ z).length) := advance one ha
  have he : N input e := by
    apply field two
    intro z; simp [tape,fields,p₂,p₁,p₀,next]
  have three : N input (fun z => (p₃ z).length) := advance two he
  have hg : N input g := by
    apply field three
    intro z; simp [tape,fields,p₃,p₂,p₁,p₀,next]
  have four : N input (fun z => (p₄ z).length) := advance three hg
  have hh : N input h := by
    apply field four
    intro z; simp [tape,fields,p₄,p₃,p₂,p₁,p₀,next]
  exact ⟨hn,ha,he,hg,hh⟩

end Multi.CoverScan.MatrixInput

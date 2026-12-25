module

public import PrismModel
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V I : Type}

abbrev Reach (E : Finset (Finset V)) :=
  Relation.ReflTransGen (fun x y : V => ({x,y} : Finset V) ∈ E)

def Connected (E : Finset (Finset V)) : Prop := ∀ x y, Reach E x y

def Cycles (s : Equiv.Perm I) : Prop := ∀ i j, ∃ n : ℕ, s^[n] i = j

theorem cycles_finRotate (a : ℕ) : Cycles (finRotate a) := by
  intro i j
  have := i.neZero
  refine ⟨(j - i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel]

theorem reach_symm {E : Finset (Finset V)} {x y : V} (h : Reach E x y) : Reach E y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .head (by rw [pair_comm]; exact he) ih

/-- Allowed to use a concrete decidable equality, e.g. on a product of finite types. -/
theorem reach_of_path [d : DecidableEq V] {E : Finset (Finset V)} {x y : V}
    (h : Relation.ReflTransGen (fun u v => ({u,v} : Finset V) ∈ E) x y) : Reach E x y := by
  rw [Subsingleton.elim d (fun a b => propDecidable (a = b))] at h
  exact h

theorem reach_of_eq_or_edge [DecidableEq V] {E : Finset (Finset V)} {x y : V}
    (h : x = y ∨ {x,y} ∈ E) : Reach E x y := by
  apply reach_of_path
  rcases h with rfl | he
  · exact .refl
  · exact .single he

variable [Fintype I] (m : Marks V I) (E : Finset (Finset V))

/-- The two triangles on a mark's own side of its links attach via p and q. -/
theorem reach_new (i : I) (j : Fin 8) : Reach (graph m E) (old (m.mark i)) (new i j) := by
  let x := new (V := V) i
  have step {u v} (h : {u,v} ∈ block m i) : Reach (graph m E) u v :=
    reach_of_path (.single ((mem_graph m).mpr (.inr ⟨i,h⟩)))
  have p : Reach (graph m E) (old (m.mark i)) (x 0) := step (by simp [block, x])
  have q := p.trans (step (v := x 1) (by simp [block, x]))
  have a := p.trans (step (v := x 2) (by simp [block, x]))
  have b := q.trans (step (v := x 5) (by simp [block, x]))
  fin_cases j
  · exact p
  · exact q
  · exact a
  · exact a.trans (step (by simp [block, x]))
  · exact a.trans (step (by simp [block, x]))
  · exact b
  · exact b.trans (step (by simp [block, x]))
  · exact b.trans (step (by simp [block, x]))

theorem reach_port (e : Finset V) (x : V) : Reach (graph m E) (old x) (port m e x) := by
  rcases port_cases m e x with h | ⟨i,rfl,_,h⟩
  · rw [h]
  · rw [h]; exact reach_new m E i 1

/-- Traverse an original walk via its representative edges and their ports. -/
theorem reach_old {x y : V} (h : Reach E x y) : Reach (graph m E) (old x) (old y) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ he ih =>
    refine ((ih.trans (reach_port m E {u,v} u)).trans (reach_of_path (.single ?_))).trans
      (reach_symm (reach_port m E {u,v} v))
    exact (mem_graph m).mpr (.inl ⟨{u,v}, he, by simp [rep]⟩)

theorem reach_marks (hc : Cycles m.next) (i j : I) :
    Reach (graph m E) (old (m.mark i)) (old (m.mark j)) := by
  obtain ⟨n,rfl⟩ := hc i j
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let k := m.next^[n] i
    refine ((ih.trans (reach_new m E k 6)).trans (reach_of_path (.single ?_))).trans
      (reach_symm (reach_new m E (m.next k) 3))
    exact (mem_graph m).mpr (.inr ⟨k, by simp [block]⟩)

theorem graph_connected (hc : Cycles m.next) (hm : ∀ v, ∃ i, Reach E v (m.mark i)) :
    Connected (graph m E) := by
  have toMark (x : Vertex V I) : ∃ i, Reach (graph m E) x (old (m.mark i)) := by
    rcases x with v | ⟨i,j⟩
    · obtain ⟨i,h⟩ := hm v
      exact ⟨i, reach_old m E h⟩
    · exact ⟨i, reach_symm (reach_new m E i j)⟩
  intro x y
  obtain ⟨i,hi⟩ := toMark x
  obtain ⟨j,hj⟩ := toMark y
  exact (hi.trans (reach_marks m E hc i j)).trans (reach_symm hj)

#check cycles_finRotate
#check reach_of_path
#check reach_of_eq_or_edge
#check reach_old
#check graph_connected
#print axioms cycles_finRotate
#print axioms reach_of_path
#print axioms reach_of_eq_or_edge
#print axioms reach_old
#print axioms graph_connected
end Multi.Prism

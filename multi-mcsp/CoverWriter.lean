module

public import CoverLoops
public import BitCost

@[expose] public section
noncomputable section
namespace Multi.CoverScan
open Exec Classical Finset SignedRepair

open MatrixInput in
lemma MatrixInput.writer : ∃ w : Writer, ∀ z : MatrixInput,
    TM.emitted w z.tape = List.ofFn fun v => decide (z.selected v) := by
    have under : Under (ext input n) input (fun y => y.1) 1 := by intro y j; rw [Nat.add_comm]; rfl
    have test := scan_selection (v:=fun y => y.2) under (N.idx input n)
    obtain ⟨size,len⟩ := dimensions.1
    obtain ⟨bit,read⟩ := test
    refine ⟨⟨size,bit⟩,fun z => ?_⟩
    rw [TM.emitted,Writer.correct]
    change (List.range (size.eval (input z))).map _ = _
    rw [len]
    apply List.ext_getElem
    · simp
    intro i hi _
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    have lt : i < z.n := by simpa using hi
    have eq : bit.eval (push (fun _ => i) (TM.wordEnv z.tape)) =
        if z.selected ⟨i,lt⟩ then 1 else 0 := read ⟨z,⟨i,lt⟩⟩
    rw [eq]
    apply decide_eq_decide.mpr
    split <;> simp_all

def Charged (w : Writer) : Prop := ∃ p, Poly p ∧ ∀ x : List Bool,
  (w.run (TM.wordEnv x)).2 ≤ p x.length ∧ bitCost (w.words (TM.wordEnv x)) ≤ p x.length ∧
  ∀ k ∈ w.words (TM.wordEnv x), k ≤ p x.length

lemma charged (w : Writer) : Charged w := by
  obtain ⟨p,hp,clock⟩ := w.polynomial
  obtain ⟨q,hq,bits⟩ := w.bit_polynomial (Poly.arg.add (.const 1))
  refine ⟨_,hp.add hq,fun x => ?_⟩
  have h : Small (TM.wordEnv x) (x.length+1) := by
    intro j i
    match j with
    | 0 => exact Nat.le_succ _
    | 1 => exact (Bool.toNat_le _).trans (by omega)
    | _+2 => exact Nat.zero_le _
  obtain ⟨b,c⟩ := bits x.length _ h
  exact ⟨(clock _ _ h).2.trans (Nat.le_add_right ..),b.trans (Nat.le_add_left ..),
    fun k hk => (c k hk).trans (Nat.le_add_left ..)⟩

/-- Compare columns in precisely the representation used by `Program`
    and `Has`, independently of the enumeration of the row type. -/
@[instance_reducible] def columnEq {D : Type} : DecidableEq (Table D) := inferInstance

attribute [local instance high] columnEq

lemma print_selected {w : Writer}
    (hw : ∀ z : MatrixInput, TM.emitted w z.tape = List.ofFn fun v => decide (z.selected v))
    (z : MatrixInput) (C : Finset (Fin z.n)) (eq : ∀ i, z.selected i ↔ i ∈ C) :
    TM.emitted w z.tape = List.ofFn (fun i : Fin z.n => decide (i ∈ C)) :=
  (hw z).trans (congrArg (fun p : Fin z.n → Bool => List.ofFn p)
    (funext fun i => decide_eq_decide.mpr (eq i)))

/-- All column comparisons, extra detection, intersections and least
    endpoint tests are performed by the writer itself. The one-tape
    polynomial clock is on every input, not just valid certificates. -/
theorem extractor : ∃ w : Writer, TM.Prints (TM.emitted w) ∧ Charged w ∧
    ∀ {n : ℕ} {D : Type} [Fintype D] {S : Fin n → Finset D} {A : Finset (Finset D)}
      {E : Finset (Finset (Fin n))} {l : List (Table D)},
      Separates S → Graph E → Dictionary S A → Program l →
      (∀ f ∈ targets S A E, Has l.toFinset f) →
      ∃ C : Finset (Fin n), TM.emitted w (matrix S A E l).tape = List.ofFn (fun i : Fin n => decide (i ∈ C)) ∧
        Cover E C ∧ A.card + E.card + C.card ≤ l.length := by
  obtain ⟨w,hw⟩ := MatrixInput.writer
  refine ⟨w,TM.writer_simulation w,charged w,?_⟩
  intro n D inst S A E l hs he ha legal read
  exact ⟨recovered S A E l,
    print_selected hw (matrix S A E l) (recovered S A E l) (selected_iff S A E l),
    covers hs he ha legal read,price (l:=l) hs he ha read⟩

end Multi.CoverScan

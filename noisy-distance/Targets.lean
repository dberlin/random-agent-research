module

public import Circuits
public import TargetRows
public import WalshBit

@[expose] public section

namespace Noise
noncomputable section
open Finset
open scoped Classical

variable {q a d s : ℕ}

private theorem parity_step (b : Bool) (n : ℕ) :
    decide (Odd ((if b then 1 else 0) + n)) = (decide (Odd n) ^^ b) := by
  cases b
  · simp
  · simp only [↓reduceIte, Nat.add_comm 1, Nat.odd_add_one, decide_not, Bool.xor_true]

private theorem small_walsh (i : Bits a) : Small (4*a) (walshBit i) := by
  have aux (t : Finset (Fin a)) : Small (4*t.card) (fun x : Bits a =>
      decide (Odd (∑ j ∈ t, if i j && x j then 1 else 0 : ℕ))) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Small.const (V := Fin a) false)
    | @insert j t hj ih =>
      have hj' : Small 0 (fun x : Bits a => i j && x j) := by
        cases i j
        · simpa using (Small.const (V := Fin a) false)
        · simpa using Small.var j
      rw [card_insert_of_notMem hj, Nat.mul_succ]
      simp only [sum_insert hj, parity_step]
      exact ih.xor hj'
  simpa only [card_univ, Fintype.card_fin] using! aux univ

private theorem small_minterm (y : Bits q) :
    Small (2*q) (fun x : Bits q => decide (x = y)) := by
  have aux (t : Finset (Fin q)) : Small (2*t.card) (fun x : Bits q =>
      decide (∀ j ∈ t, x j = y j)) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Small.const (V := Fin q) true)
    | @insert j t hj ih =>
      have lit : Small 1 (fun x : Bits q => decide (x j = y j)) := by
        cases y j
        · simpa using (Small.var j).not
        · simpa using (Small.var j).mono (Nat.zero_le 1)
      rw [card_insert_of_notMem hj, Nat.mul_succ]
      simpa [Bool.and_comm, Nat.add_assoc] using ih.and lit
  simpa [← funext_iff] using aux univ

private abbrev Core (q a d : ℕ) := Unit ⊕ Fin q ⊕ Unit ⊕ Fin a ⊕ Fin d

private def coreRow (b : Bool) (y : Bits q) (e : Bool) (x : Bits a) (r : Bits d) :
    Cube (Core q a d) :=
  Sum.elim (fun _ => b) (Sum.elim y (Sum.elim (fun _ => e) (Sum.elim x r)))

private def hardInput (u : Cube (Core q a d)) : Bits q := fun j => u (.inr (.inl j))

private def queryInput (u : Cube (Core q a d)) : Bits a :=
  fun j => u (.inr (.inr (.inr (.inl j))))

/-- At switch zero we see the masked Walsh bit. At switch one and enable one
we see the characteristic function of S. The other slice keeps the initial
circuit nontrivial even when the Walsh mask is empty. -/
private def stage (i : Bits a) (S : Finset (Bits q)) (u : Cube (Core q a d)) : Bool :=
  let b := u (.inl ())
  let e := u (.inr (.inr (.inl ())))
  (!e && (b || walshBit i (queryInput u))) || (b && decide (hardInput u ∈ S))

private theorem stage_row (i : Bits a) (S : Finset (Bits q)) (b : Bool) (y : Bits q)
    (e : Bool) (x : Bits a) (r : Bits d) :
    stage i S (coreRow b y e x r) =
      ((!e && (b || walshBit i x)) || (b && decide (y ∈ S))) := rfl

private theorem stage_empty (i : Bits a) (hs : 4*a+4 ≤ s) :
    Small s (stage (q := q) (d := d) i ∅) := by
  have hw := (small_walsh i).subst (queryInput (q := q) (d := d)) (fun _ => Small.var _)
  have hb := Small.var (V := Core q a d) (.inl ())
  have he := Small.var (V := Core q a d) (.inr (.inr (.inl ())))
  unfold stage
  simpa using (he.not.and (hb.or hw)).mono (show _ ≤ s by omega)

private theorem stage_insert (i : Bits a) (y : Bits q) (S : Finset (Bits q)) {k : ℕ}
    (h : Small k (stage (d := d) i S)) :
    Small (k + (2*q+2)) (stage (d := d) i (insert y S)) := by
  have hm := (small_minterm y).subst (hardInput (a := a) (d := d)) (fun _ => Small.var _)
  have hb := Small.var (V := Core q a d) (.inl ())
  unfold stage
  simpa [stage, Bool.and_or_distrib_left, Bool.or_assoc, Bool.or_left_comm,
    Bool.or_comm, Nat.add_assoc] using h.or (hb.and hm)

private theorem stage_positive (i : Bits a) {y : Bits q} {S : Finset (Bits q)} (hy : y ∉ S) :
    ¬ Small 0 (stage (d := d) i S) := by
  intro h
  let row := fun v : Cube Unit => coreRow true y (v ()) (fun _ : Fin a => false)
    (fun _ : Fin d => false)
  have hr : ∀ j, Small 0 (fun v => row v j) := by
    rintro (_ | (j | (_ | (j | j))))
    · exact Small.const true
    · exact Small.const (y j)
    · exact Small.var ()
    · exact Small.const false
    · exact Small.const false
  have hn : Small 0 (fun v : Cube Unit => !(v ())) := by
    simpa [row, stage_row, hy] using h.subst row hr
  rcases hn.zero_cases with ⟨b, hb⟩ | ⟨j, hj⟩
  · have h₁ := congrFun hb (fun _ => false)
    have h₂ := congrFun hb (fun _ => true)
    exact Bool.noConfusion (h₁.trans h₂.symm)
  · exact Bool.noConfusion (congrFun hj (fun _ => true))

private theorem stage_hard (i : Bits a) (g : Bits q → Bool) (hg : ¬ Small s g) :
    ¬ Small s (stage (d := d) i (univ.filter fun y => g y)) := by
  intro h
  let row := fun y : Bits q => coreRow true y true (fun _ : Fin a => false)
    (fun _ : Fin d => false)
  have hr : ∀ j, Small 0 (fun v => row v j) := by
    rintro (_ | (j | (_ | (j | j))))
    · exact Small.const true
    · exact Small.var j
    · exact Small.const true
    · exact Small.const false
    · exact Small.const false
  apply hg
  simpa [row, stage_row] using h.subst row hr

/-- Find a crossing of the budget by inserting one minterm at a time. -/
private theorem crossing (i : Bits a) (hs : 4*a+4 ≤ s) (T : Finset (Bits q))
    (hT : ¬ Small s (stage (d := d) i T)) :
    ∃ (y : Bits q) (S : Finset (Bits q)), y ∉ S ∧ Small s (stage (d := d) i S) ∧
      ¬ Small s (stage (d := d) i (insert y S)) := by
  induction T using Finset.induction_on with
  | empty => exact (hT (stage_empty i hs)).elim
  | @insert y S hy ih =>
    by_cases h : Small s (stage (d := d) i S)
    · exact ⟨y, S, hy, h, hT⟩
    · exact ih h

/-- A target of minimum gate count exactly s, with the prescribed values
on the zero high prefix, independent of the repetition coordinates. -/
theorem exists_target (i : Bits a) (hs : 4*a+4 ≤ s)
    (hh : ∃ g : Bits q → Bool, ¬ Small s g) :
    ∃ f : Cube (Tail q a d) → Bool, Small s f ∧ ¬ Small (s-1) f ∧
      ∀ e x rep, f (tailRow (fun _ => false) false (fun _ => false) e x rep) =
        if e then false else walshBit i x := by
  obtain ⟨g, hg⟩ := hh
  obtain ⟨y, S, hy, hS, hnext⟩ := crossing i hs _ (stage_hard (d := d) i g hg)
  have hex : ∃ k, Small k (stage (d := d) i S) := ⟨s, hS⟩
  let k := Nat.find hex
  have hk : Small k (stage (d := d) i S) := Nat.find_spec hex
  have hks : k ≤ s := Nat.find_min' hex hS
  have hk0 : k ≠ 0 := fun h => stage_positive i hy (h ▸ hk)
  have hmin : ¬ Small (k-1) (stage (d := d) i S) :=
    Nat.find_min hex (show k-1 < k by omega)
  have hgap : ¬ k + (2*q+2) ≤ s := fun h => hnext ((stage_insert i y S hk).mono h)
  obtain ⟨f, hf, hminf, hrow⟩ := pad_exact hk hmin hks (show s-k ≤ 2*q+3 by omega)
  refine ⟨f, hf, hminf, ?_⟩
  intro e x rep
  unfold tailRow
  rw [hrow]
  change stage i S (coreRow false (fun _ => false) e x rep) = _
  cases e <;> simp [stage_row]

end
end Noise

module

public import Enumerate
public import EdgeProg
public import Execution

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open SignedRepair (Machine Word)

variable {X : Type} {Γ : X → Env} {s a n : ℕ} {m : X → ℕ}

/-- The specification uses the same columns, order, and threshold as the graph
    theorem. Neither the graph nor its labels are supplied as program input. -/
def target (M : Machine s a) (d : ℕ) (w : Word n) : Check.Data :=
  let v := order s a d n
  let E := graphOf M d w
  ⟨CodeBit v,inferInstance,128*(Nat.log 2 v + 1),coord v,columns E,base E + (v - need d n),[]⟩

private theorem pairOrder (s a d n : ℕ) : 2 ≤ order s a d n :=
  (order_bounds s a d n).1.trans (order_bounds s a d n).2

private def hit {D : Type} (l : List (Bits D)) (j : ℕ) (r : Bool × Finset D) :=
  ∃ u, l[j]? = some u ∧ u r = true

private theorem hit_append {D : Type} (l k : List (Bits D)) (j : ℕ) (r : Bool × Finset D) :
    hit (l ++ k) j r ↔ hit l j r ∨ (l.length ≤ j ∧ hit k (j-l.length) r) := by
  by_cases h : j < l.length
  · simp [hit,List.getElem?_append_left h,not_le.mpr h]
  · have h' := le_of_not_gt h
    simp [hit,List.getElem?_append_right h',h']

private theorem array_hit (v : Check.Data) (i : ℕ) :
    v.array v.out i = 1 ↔ hit v.out (i / v.height)
      (v.row ⟨i % v.height, Nat.mod_lt _ (by unfold Check.Data.height; positivity)⟩) := by
  unfold Check.Data.array hit
  split
  · rename_i h; simp [List.getElem?_eq_getElem h]
  · rename_i h; simp [List.getElem?_eq_none (le_of_not_gt h)]

/-- Translate a flat address to column and row. A candidate is at position j
    exactly when it has j smaller members in its segment. -/
private theorem tableAt (M : Machine s a) (d : ℕ) (w : ∀ x, Word (m x))
    (hm : N Γ m) (hw : Reads Γ w) {i : X → ℕ} (hi : N Γ i) :
    P Γ (fun x => (target M d (w x)).array (target M d (w x)).out (i x) = 1) := by
  let v x := order s a d (m x)
  have hv : N Γ v := orderN hm s a d
  have h2 : ∀ x, 2 ≤ v x := fun _ => pairOrder ..
  have hpow := masks hv h2
  let H x := (target M d (w x)).height
  have hH : N Γ H := (N.const 2).mul hpow
  let row x : Fin (H x) := ⟨i x % H x, Nat.mod_lt _ (by unfold H Check.Data.height; positivity)⟩
  let u x := (rowEquiv (coord (v x))).symm (row x)
  have hr : N Γ (fun x => (maskEquiv (coord (v x)) (u x).2).val) := by
    refine ((hi.mod hH).mod hpow).congr fun x => ?_
    have h := rowMod (coord (v x)) (u x)
    rw [show rowEquiv (coord (v x)) (u x) = row x from Equiv.apply_symm_apply ..] at h
    exact h
  have hg : P Γ (fun x => (u x).1 = true) := by
    refine (((hi.mod hH).div hpow).eq (N.const 1)).congr fun x => ?_
    have h := rowDiv (coord (v x)) (u x)
    rw [show rowEquiv (coord (v x)) (u x) = row x from Equiv.apply_symm_apply ..] at h
    change (row x).val / _ = 1 ↔ _
    rw [h]; simp
  have hj := hi.div hH
  have ha := sizeAux hv h2
  have left := auxAt hv h2 hj (fun x => (u x).2) hr (fun x => (u x).1)
  have right := edgeAt M d w hm hw (hj.sub ha) (fun x => (u x).2) hr (fun x => (u x).1) hg
  refine (left.or ((ha.le hj).and right)).congr fun x => ?_
  rw [array_hit]
  let l := (ordered index (aux (v x))).map (fun a => printBits (mono a))
  let k := (ordered Fin.val (graphOf M d (w x))).map (fun e => printBits (edge (code (v x)) e))
  change _ ↔ hit (l ++ k) (i x / H x) (u x)
  rw [hit_append,show l.length = (aux (v x)).card by simp [l]]
  rfl

private theorem dimensions (M : Machine s a) (d : ℕ) (w : ∀ x, Word (m x))
    (hm : N Γ m) (hw : Reads Γ w) :
    N Γ (fun x => (target M d (w x)).b) ∧ N Γ (fun x => (target M d (w x)).out.length) ∧
    N Γ (fun x => (target M d (w x)).s) ∧ N Γ (fun x => (target M d (w x)).height) := by
  have hv := orderN hm s a d
  have h2 := fun x => pairOrder s a d (m x)
  have hm' := (sizeAux hv h2).add (sizeEdges M d w hm hw)
  exact ⟨width hv,hm'.congr (fun x => (columns_length (graphOf M d (w x))).symm),
    hm'.add (hv.sub (needN hm d)),(N.const 2).mul (masks hv h2)⟩

private theorem sizeN (M : Machine s a) (d : ℕ) (w : ∀ x, Word (m x))
    (hm : N Γ m) (hw : Reads Γ w) :
    N Γ (fun x => inputSize (target M d (w x)).out (target M d (w x)).s) := by
  obtain ⟨hb,ho,hs,hr⟩ := dimensions M d w hm hw
  refine ((((hb.add hs).add (N.const 3)).add ho).add (ho.mul hr)).congr fun x => ?_
  let t := target M d (w x)
  have h : Fintype.card t.D = t.b := by simpa using Fintype.card_congr t.idx
  have h' : rows t.D = t.height := by simpa [rows] using Fintype.card_congr (rowEquiv t.idx)
  unfold inputSize
  rw [h,h']

private theorem bitP (M : Machine s a) (d : ℕ) (w : ∀ x, Word (m x))
    (hm : N Γ m) (hw : Reads Γ w) {i : X → ℕ} (hi : N Γ i) :
    P Γ (fun x => encodedBit (target M d (w x)).idx (target M d (w x)).out
      (target M d (w x)).s (i x)) := by
  obtain ⟨hb,ho,hs,_⟩ := dimensions M d w hm hw
  have hmid := (hb.add ho).add (N.const 1)
  have hlen := ((hb.add ho).add hs).add (N.const 3)
  have hu := (hi.lt hb).or (((hb.lt hi).and (hi.lt hmid)).or
    ((hmid.lt hi).and (hi.lt (hlen.sub (N.const 1)))))
  exact hu.or ((hlen.le hi).and (tableAt M d w hm hw (hi.sub hlen)))

/-- A single fixed writer works for every source length and word. -/
theorem writerProg (M : Machine s a) (d : ℕ) :
    ∃ w : Writer, ∀ n (x : Word n),
      (w.run (input x)).1.reverse = encode (target M d x).idx (target M d x).out (target M d x).s := by
  let A := Σ n, Word n
  let words : ∀ x : A, Word x.1 := fun x => x.2
  let env (x : A) := input x.2
  have hm : N env (fun x => x.1) := inputSizeN words
  have hw : Reads env words := ⟨1,fun _ _ => rfl⟩
  obtain ⟨len,hl⟩ := sizeN M d words hm hw
  let B := A × ℕ
  let ports (y : B) := push (fun _ => y.2) (env y.1)
  have hn : N ports (fun y => y.1.1) := (hm.pull (fun y : B => y.1)).push (fun y _ => y.2)
  have hread : Reads ports (fun y => words y.1) := ⟨2,fun _ _ => rfl⟩
  have hi : N ports (fun y => y.2) := N.read 0 (N.const 0)
  obtain ⟨bit,hbit⟩ := bitP M d (fun y => words y.1) hn hread hi
  refine ⟨⟨len,bit⟩,fun n x => ?_⟩
  rw [Writer.correct,encode]
  change (List.range (len.eval (env ⟨n,x⟩))).map _ = _
  rw [hl]
  apply List.map_congr_left
  intro j _
  have h := hbit (⟨n,x⟩,j)
  change decide (bit.eval (ports (⟨n,x⟩,j)) = 1) = _
  rw [h]; simp [words]

end
end Multi.Exec

module

public import MachineLang
public import Tableau

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical
open SignedRepair (Machine Word clock)
open SignedRepair.Machine

variable {X : Type} {Γ : X → Env} {m T : X → ℕ} {s a : ℕ}

def input {n : ℕ} (w : Word n) : Env
  | 0, _ => n
  | 1, i => if h : i < n then (w ⟨i,h⟩).toNat else 0
  | _ + 2, _ => 0

theorem input_bound {m : ℕ} (w : Word m) : ∀ j i, input w j i ≤ m+1 := by
  rintro (_ | _ | j) i
  · simp [input]
  · simp only [input]; split
    · cases w _ <;> simp
    · simp
  · simp [input]

theorem inputSizeN (w : ∀ x, Word (m x)) : N (fun x => input (w x)) m :=
  N.read 0 (N.const 0)

def Reads {m : X → ℕ} (Γ : X → Env) (w : ∀ x, Word (m x)) : Prop :=
  ∃ j : ℕ, ∀ x i, Γ x j i = input (w x) 1 i

private theorem clockN (hm : N Γ m) (d : ℕ) : N Γ (fun x => clock d (m x)) :=
  (hm.add (N.const 2)).pow (d+1)

theorem needN (hm : N Γ m) (d : ℕ) : N Γ (fun x => need d (m x)) := by
  have h := (clockN hm d).add (N.const 1)
  exact h.mul h

private theorem tileSize (hT : N Γ T) (s a : ℕ) :
    N Γ (fun x => ((s+1)*((T x+1)*((a+3)*(a+3))))*(a+3)) :=
  ((N.const (s+1)).mul ((hT.add (N.const 1)).mul (N.const ((a+3)*(a+3))))).mul (N.const (a+3))

theorem orderN (hm : N Γ m) (s a d : ℕ) : N Γ (fun x => order s a d (m x)) :=
  (needN hm d).mul (tileSize (clockN hm d) s a)

private theorem finEq {b : X → ℕ} {i j : ∀ x, Fin (b x)}
    (hi : N Γ (fun x => (i x).val)) (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => i x = j x) :=
  (hi.eq hj).congr fun _ => Fin.ext_iff.symm

/-- The disjunction is unrolled at program construction time. -/
private theorem finiteOr {b : ℕ} (p : Fin b → X → Prop) (hp : ∀ k, P Γ (p k))
    (u : Finset (Fin b)) : P Γ (fun x => ∃ k ∈ u, p k x) := by
  induction u using Finset.induction_on with
  | empty => exact ((N.const 0).eq (N.const 1)).congr fun _ => by simp
  | @insert k u _ ih => exact ((hp k).or ih).congr fun _ => by simp

private theorem pick {b : ℕ} {i : X → Fin b} (hi : N Γ (fun x => (i x).val))
    (p : Fin b → X → Prop) (hp : ∀ k, P Γ (p k)) : P Γ (fun x => p (i x) x) := by
  apply (finiteOr (Γ := Γ) (fun k x => i x = k ∧ p k x)
    (fun k => (finEq (j := fun _ => k) hi (N.const k.val)).and (hp k)) Finset.univ).congr
  intro x; simp

private theorem fixedBool (b : Bool) : P Γ (fun _ => b = true) :=
  ((N.const b.toNat).eq (N.const 1)).congr fun _ => by cases b <;> simp

private theorem acceptP (M : Machine s a) {q : X → Fin (s+1)}
    (hq : N Γ (fun x => (q x).val)) : P Γ (fun x => M.accept (q x) = true) :=
  pick hq (fun k _ => M.accept k = true) fun _ => fixedBool _

private theorem ruleP (M : Machine s a) {q r : X → Fin (s+1)} {b c : X → Fin (a+3)}
    (hq : N Γ (fun x => (q x).val)) (hb : N Γ (fun x => (b x).val))
    (hr : N Γ (fun x => (r x).val)) (hc : N Γ (fun x => (c x).val)) (z : Fin 3) :
    P Γ (fun x => M.rules (q x) (b x) (r x) (c x) z = true) :=
  pick hq (fun i x => M.rules i (b x) (r x) (c x) z = true) fun i =>
  pick hb (fun j x => M.rules i j (r x) (c x) z = true) fun j =>
  pick hr (fun k x => M.rules i j k (c x) z = true) fun k =>
  pick hc (fun l _ => M.rules i j k l z = true) fun _ => fixedBool _

private abbrev Vertex (s a t : ℕ) := Place t × Tile s a t

private structure Fields (Γ : X → Env) (u : ∀ x, Vertex s a (T x)) : Prop where
  time : N Γ (fun x => (u x).1.1.val)
  pos : N Γ (fun x => (u x).1.2.val)
  state : N Γ (fun x => (u x).2.1.1.val)
  head : N Γ (fun x => (u x).2.1.2.1.val)
  read : N Γ (fun x => (u x).2.1.2.2.1.val)
  write : N Γ (fun x => (u x).2.1.2.2.2.val)
  cell : N Γ (fun x => (u x).2.2.val)

private theorem decodeFields (hT : N Γ T) (i : ∀ x, Fin (vertices s a (T x)))
    (hi : N Γ (fun x => (i x).val)) : Fields Γ (fun x => (Machine.code s a (T x)).symm (i x)) := by
  have width := hT.add (N.const 1)
  have place := hi.div (tileSize hT s a)
  have tile := hi.mod (tileSize hT s a)
  have ctrl := tile.div (N.const (a+3))
  have rest := width.mul (N.const ((a+3)*(a+3)))
  have tail := ctrl.mod rest
  have pair := tail.mod (N.const ((a+3)*(a+3)))
  exact ⟨place.div width, place.mod width, ctrl.div rest,
    tail.div (N.const ((a+3)*(a+3))), pair.div (N.const (a+3)),
    pair.mod (N.const (a+3)), tile.mod (N.const (a+3))⟩


private theorem initialN (w : ∀ x, Word (m x)) (hm : N Γ m) (hw : Reads Γ w)
    (i : ∀ x, Pos (T x)) (hi : N Γ (fun x => (i x).val)) :
    N Γ (fun x => (initial (a := a) (w x) (i x)).val) := by
  obtain ⟨j,hj⟩ := hw
  have bit := (N.read j hi).eq (N.const 1)
  apply ((hi.lt hm).ite (bit.ite (N.const 1) (N.const 2)) (N.const 0)).congr
  intro x
  rw [hj]
  simp only [input, initial]
  split
  · rename_i h
    cases w x ⟨(i x).val,h⟩ <;> simp [Nat.mod_eq_of_lt (show 2 < a+3 by omega)]
  · simp

private theorem localP {u : ∀ x, Vertex s a (T x)}
    (M : Machine s a) (w : ∀ x, Word (m x)) (hm : N Γ m)
    (hw : Reads Γ w) (hT : N Γ T) (h : Fields Γ u) :
    P Γ (fun x => M.localOK (w x) (u x).1 (u x).2 = true) := by
  have init := initialN (a := a) w hm hw (fun x => (u x).1.2) h.pos
  have start := (h.time.eq (N.const 0)).imp ((h.state.eq (N.const M.start.val)).and
    ((h.head.eq (N.const 0)).and (h.cell.eq init)))
  have stop := (h.time.eq hT).imp (acceptP M h.state)
  apply (start.and (stop.and ((h.pos.eq h.head).imp (h.read.eq h.cell)))).congr
  intro x
  simp only [localOK, decide_eq_true_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]

private theorem legalP {u v : ∀ x, Vertex s a (T x)}
    (M : Machine s a) (h : Fields Γ u) (g : Fields Γ v) :
    P Γ (fun x => M.legal (u x).2.1.1 (u x).2.1.2.1 (u x).2.1.2.2.1
      (u x).2.1.2.2.2 (v x).2.1.1 (v x).2.1.2.1 = true) := by
  have rule := ruleP M h.state h.read g.state h.write
  have stay := (acceptP M h.state).and ((g.state.eq h.state).and
    ((g.head.eq h.head).and (h.write.eq h.read)))
  have left := (rule 0).and (g.head.eq (h.head.sub (N.const 1)))
  have same := (rule 1).and (g.head.eq h.head)
  have right := (rule 2).and (g.head.eq (h.head.add (N.const 1)))
  apply (((stay.or left).or same).or right).congr
  intro x
  simp only [legal, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]

private theorem agreesP {u v : ∀ x, Vertex s a (T x)}
    (M : Machine s a) (h : Fields Γ u) (g : Fields Γ v) :
    P Γ (fun x => M.agrees (u x).1 (u x).2 (v x).1 (v x).2 = true) := by
  have ctrl := (h.state.eq g.state).and ((h.head.eq g.head).and
    ((h.read.eq g.read).and (h.write.eq g.write)))
  have update := (h.pos.eq g.pos).imp (g.cell.eq ((h.pos.eq h.head).ite h.write h.cell))
  apply (((h.time.eq g.time).imp ctrl).and
    ((g.time.eq (h.time.add (N.const 1))).imp ((legalP M h g).and update))).congr
  intro x
  by_cases hit : (u x).1.2.val = (u x).2.1.2.1.val <;>
    simp only [agrees, decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff, hit, ↓reduceIte]

private theorem matrixP (M : Machine s a) (w : ∀ x, Word (m x)) (hm : N Γ m)
    (hw : Reads Γ w) (hT : N Γ T) (i j : ∀ x, Fin (vertices s a (T x)))
    (hi : N Γ (fun x => (i x).val)) (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => M.matrix (w x) (T x) (i x) (j x) = true) := by
  have h := decodeFields hT i hi
  have g := decodeFields hT j hj
  have diff := ((h.time.eq g.time).and (h.pos.eq g.pos)).not
  apply ((diff.and (localP M w hm hw hT h)).and (agreesP M h g)).congr
  intro x
  simp only [matrix, SignedRepair.constraintGraph, Bool.and_eq_true, decide_eq_true_eq,
    ne_eq, Prod.ext_iff, Fin.ext_iff]

private theorem pairConflict {n : ℕ} (g : SignedRepair.Graph n) (i j : Fin n) :
    {i,j} ∈ conflicts g ↔ i ≠ j ∧ (¬ g i j = true ∨ ¬ g j i = true) := by
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,hl,e⟩ := Finset.mem_image.mp h
    have hkl : k ≠ l ∧ g k l = false := (Finset.mem_filter.mp hl).2
    change ({k,l} : Finset _) = {i,j} at e
    have hk : k ∈ ({i,j} : Finset _) := e ▸ (by simp : k ∈ ({k,l} : Finset _))
    have hl' : l ∈ ({i,j} : Finset _) := e ▸ (by simp : l ∈ ({k,l} : Finset _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl'
    rcases hk with rfl | rfl <;> rcases hl' with rfl | rfl <;> grind
  · rintro ⟨hne, h | h⟩
    · exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr
        ⟨by simp, hne, Bool.eq_false_iff.mpr h⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(j,i), Finset.mem_filter.mpr
        ⟨by simp, hne.symm, Bool.eq_false_iff.mpr h⟩, Finset.pair_comm _ _⟩

theorem conflictBit (M : Machine s a) (d : ℕ) (w : ∀ x, Word (m x)) (hm : N Γ m)
    (hw : Reads Γ w) (i j : ∀ x, Fin (order s a d (m x)))
    (hi : N Γ (fun x => (i x).val)) (hj : N Γ (fun x => (j x).val)) :
    P Γ (fun x => {i x,j x} ∈ graphOf M d (w x)) := by
  have fwd := matrixP M w hm hw (clockN hm d) i j hi hj
  have rev := matrixP M w hm hw (clockN hm d) j i hj hi
  exact ((finEq hi hj).not.and (fwd.not.or rev.not)).congr fun _ => (pairConflict _ _ _).symm

end
end Multi.Exec

import Circuits

namespace Half
open Finset Filter
noncomputable section
variable {X Y : Type} {E : (X → Bool) → Prop} {D : (Y → Bool) → Prop}
  {f g : X → Bool} {s t : ℕ}

theorem Net.relax {F : (X → Bool) → Prop} (c : Net E f s)
    (w : ∀ a, E a → F a) : Net F f s := by
  induction c generalizing F with
  | wire h => exact .wire (w _ h)
  | const b => exact .const b
  | neg _ ih => exact .neg (ih w)
  | agree _ _ ih ig => exact .agree (ih w) (ig w)
  | threshold l fs k b h _ ih => exact .threshold l fs k b h (fun i hi => ih i hi w)
  | share _ _ ih ig => exact .share (ih w) (ig (fun v hv => hv.imp_left (w v)))
  | weaken _ h ih => exact .weaken (ih w) h

/-- Hardwiring inputs or replacing them by projections preserves the size bound,
    including under a shared let-binding. -/
theorem Net.restrict (c : Net E f s) (p : Y → X)
    (w : ∀ a, E a → Net D (fun y => a (p y)) 1) : Net D (fun y => f (p y)) s := by
  induction c generalizing D with
  | wire h => exact w _ h
  | const b => exact .const b
  | neg _ ih => exact .neg (ih w)
  | agree _ _ ih ig => exact .agree (ih w) (ig w)
  | threshold l fs k b h _ ih =>
    exact .threshold l (fun i y => fs i (p y)) k b h (fun i hi => ih i hi w)
  | share a _ ih ig =>
    refine Net.share (ih w) (ig ?_)
    rintro v (hv | rfl)
    · exact (w v hv).relax (fun _ h => .inl h)
    · exact .wire (.inr rfl)
  | weaken _ h ih => exact .weaken (ih w) h

theorem Net.both (a : Net E f s) (b : Net E g t) :
    Net E (fun x => f x && g x) (2 * (s+t+1) + 1) := by
  let v := fun i : Bool => if i then f else g
  have bits : ∀ i ∈ [true,false], Net E (v i) (s+t) := by
    intro i _
    cases i
    · exact b.weaken (by omega)
    · exact a.weaken (by omega)
  have e : (fun x => f x && g x) = (fun x => decide (2 ≤ [true,false].countP (fun i => v i x))) := by
    funext x
    simp only [v, List.countP_cons, List.countP_nil, ite_true, Bool.false_eq_true, ite_false]
    cases f x <;> cases g x <;> decide
  rw [e]
  exact Net.threshold [true,false] v 2 (s+t) (by decide) bits

theorem Net.parity (a : Net E f s) (b : Net E g t) :
    Net E (fun x => Bool.xor (f x) (g x)) (s+t+1+1) := by
  have eq : (fun x => Bool.xor (f x) (g x)) = (fun x => !(f x == g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [eq]; exact (a.agree b).neg

def condCost (a b c : ℕ) := 2 * ((2 * (a+b+1)+1+1) + (2 * (a+1+c+1)+1+1) + 1) + 1 + 1

theorem Net.branch {k : X → Bool} {u : ℕ} (a : Net E f s) (b : Net E g t) (c : Net E k u) :
    Net E (fun x => if f x then g x else k x) (condCost s t u) := by
  have e : (fun x => if f x then g x else k x) =
      (fun x => !((!(f x && g x)) && (!((!f x) && k x)))) := by
    funext x; cases f x <;> cases g x <;> cases k x <;> rfl
  rw [e]; exact ((a.both b).neg.both (a.neg.both c).neg).neg

theorem Net.allBits {I : Type} [Fintype I] (v : I → X → Bool)
    (hv : ∀ i, Net E (v i) s) :
    Net E (fun x => decide (∀ i, v i x = true)) (Fintype.card I * (s+1) + 1) := by
  classical
  let l := (univ : Finset I).toList
  have e : (fun x => decide (∀ i, v i x = true)) =
      (fun x => decide (l.length ≤ l.countP (fun i => v i x))) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    have h : l.length ≤ l.countP (fun i => v i x) ↔
        l.countP (fun i => v i x) = l.length :=
      ⟨fun h => le_antisymm List.countP_le_length h, fun h => h.ge⟩
    rw [h, List.countP_eq_length]
    simp [l]
  rw [e, show Fintype.card I = l.length by simp [l]]
  exact .threshold l v _ _ (by omega) (fun i _ => hv i)

end
end Half

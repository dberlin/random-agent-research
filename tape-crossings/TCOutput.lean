import TCModel
import TCPromise

noncomputable section
namespace TapeCrossings
open Finset
open scoped Classical

abbrev Guess (m : ℕ) := Fin m × Bool
abbrev Word (m : ℕ) := Fin m → Bool

def word (m p : ℕ) : Word m := fun i => p.testBit i.val

/-- The coordinate convention is fixed before running. In record mode any
injective binary addressing convention is allowed, including variable lengths. -/
inductive Format (m : ℕ) where
  | ordered (order : Equiv.Perm (Fin m))
  | framed (address : Fin m ↪ List Bool)

namespace Format
variable {m : ℕ}

def last : Format m → Token → Bool
  | .ordered _, _ => true
  | .framed _, .stop => true
  | .framed _, _ => false

/-- Payload is accumulated in reverse. The only accepted frames have
start, exactly the encoded address, one bit, and stop. -/
def decode : Format m → ℕ → List Token → Token → Option (Guess m)
  | .ordered σ, j, [], .bit b => if h : j < m then some (σ ⟨j,h⟩, b) else none
  | .framed addr, _, .bit b :: xs, .stop =>
    if h : ∃ i, xs.reverse = .start :: (addr i).map Token.bit then some (h.choose,b) else none
  | _, _, _, _ => none

/-- Exact global parse. A partial final record has no accepting constructor. -/
inductive Parse (f : Format m) : ℕ → List Token → List Token → List (Guess m) → Prop where
  | nil (j) : Parse f j [] [] []
  | more {j u a es l} : f.last a = false → Parse f j (a::u) es l → Parse f j u (a::es) l
  | finish {j u a es l g} : f.last a = true → f.decode j u a = some g →
      Parse f (j+1) [] es l → Parse f j u (a::es) (g::l)

def Valid (f : Format m) (out : List Token) (l : List (Guess m)) : Prop :=
  f.Parse 0 [] out l ∧ (l.map Prod.fst).Perm (List.finRange m)

/-- A boundary invalidates just the record currently in progress. Remote
terminators are supplied by the ticks of the transcript. -/
def scan (f : Format m) : ℕ → Option (List Token) → List Seen → List (Guess m)
  | _, _, [] => []
  | j, _, .boundary :: v => scan f j none v
  | j, _, .remoteEnd :: v => scan f (j+1) (some []) v
  | j, u, .here a :: v => if f.last a then
      (u.bind (fun w => f.decode j w a)).toList ++ scan f (j+1) (some []) v
    else scan f j (u.map (a :: ·)) v

variable {Q : Type} {f : Format m} {j : ℕ} {u : List Token} {l : List (Guess m)}

private theorem split_parse (e : List (Event Q)) (dirty : Bool) (h : f.Parse j u (printed e) l) :
    ∃ lost : List (Guess m),
      l.Perm ((f.scan j (if dirty then none else some u) (view f.last true e) ++
        f.scan j (if dirty then none else some []) (view f.last false e)) ++ lost) ∧
      lost.length ≤ crosses e + dirty.toNat := by
  induction e generalizing j u l dirty with
  | nil =>
    change f.Parse j u [] l at h
    cases h
    exact ⟨[], List.Perm.refl _, Nat.zero_le _⟩
  | cons a e ih =>
    cases a with
    | cross q =>
      change f.Parse j u (printed e) l at h
      obtain ⟨lost,hl,hk⟩ := ih true h
      refine ⟨lost, ?_, ?_⟩
      · simp only [view,Bool.not_true,Bool.not_false,scan]
        exact hl.trans (List.perm_append_comm.append_right _)
      · change lost.length ≤ crosses e + 1 at hk
        simp [crosses] at hk ⊢; omega
    | emit a =>
      change f.Parse j u (a :: printed e) l at h
      have he : crosses (Event.emit a :: e) = crosses e := by simp [crosses]
      rw [he]
      cases h with
      | more ha ht =>
        obtain ⟨lost,hl,hk⟩ := ih dirty ht
        refine ⟨lost,?_,hk⟩
        cases dirty <;> simpa [view,scan,ha] using hl
      | @finish _ _ _ _ _ g ha hd ht =>
        obtain ⟨lost,hl,hk⟩ := ih false ht
        cases dirty with
        | false =>
          refine ⟨lost,?_,hk⟩
          simpa [view,scan,ha,hd] using hl.cons g
        | true =>
          refine ⟨g::lost,?_,?_⟩
          · simp only [ite_true] at *
            simpa [view,scan,ha,List.append_assoc] using
              ((hl.cons g).trans (List.perm_middle.symm))
          · simp at hk ⊢; omega

def predict (f : Format m) (v : List Seen) := f.scan 0 (some []) v

theorem capture (e : List (Event Q)) (h : f.Valid (printed e) l) (b : Bool) :
    ∃ lost : List (Guess m), l.Perm ((f.predict (view f.last b e) ++
      f.predict (view f.last (!b) e)) ++ lost) ∧ lost.length ≤ crosses e := by
  obtain ⟨lost,hp,hl⟩ := split_parse e false h.1
  refine ⟨lost,?_,hl⟩
  cases b
  · exact hp.trans (List.perm_append_comm.append_right _)
  · exact hp

theorem Parse.ticks {out : List Token} (h : f.Parse j u out l) : out.countP f.last = l.length := by
  induction h with
  | nil => rfl
  | more ha _ ih => simp [ha,ih]
  | finish ha _ _ ih => simp [ha,ih]

end Format

variable {Q : Type}

theorem script_size (last : Token → Bool) (e : List (Event Q)) :
    (script last e).length = (printed e).countP last + crosses e ∧
    (script last e).countP Option.isSome = crosses e := by
  induction e with
  | nil => simp [script,printed,crosses]
  | cons a e ih =>
    obtain ⟨hl,hc⟩ := ih
    cases a with
    | cross q => simp [script,printed,crosses] at *; omega
    | emit a => cases ha : last a <;> simp [script,printed,crosses,ha] at * <;> omega

end TapeCrossings

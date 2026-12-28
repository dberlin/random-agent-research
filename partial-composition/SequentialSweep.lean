module
public import SequentialSweepOrder
public import SequentialArithmetic

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic
variable {m w : ℕ}

/- A symbol is a bit or a word separator; the end of a tape is distinct
   from either. Heads stand between cells. A tick may cross one cell per
   tape, popping the near symbol or pushing one. In particular a change
   of direction does not bring a head back home for free. -/
abbrev Track := List (Option Bool)

def record (bs : List Bool) : Track := bs.map some ++ [none]

def row (w : ℕ) (xs : List ℕ) : Track := xs.flatMap fun x => record (mask w x)

theorem row_size (w : ℕ) (xs : List ℕ) : (row w xs).length = xs.length*(w+1) := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih =>
    change ((record (mask w x)) ++ row w xs).length = _
    simp [record,mask,ih,Nat.succ_mul]
    omega

theorem row_append (w : ℕ) (xs ys : List ℕ) : row w (xs ++ ys) = row w xs ++ row w ys :=
  List.flatMap_append

/-- Only the unchanging original and the two sides of the index tape are
    suspended during a deal. No word, width, position or clock register. -/
structure Frame where
  old : Track
  past : List Bool
  todo : List Bool

inductive State where
  | copy (idx : List Bool) (src left : Track)
  | reset (idx : List Bool) (left src dst : Track)
  | next (f : Frame) (src : Track)
  | deal (f : Frame) (right : Bool) (src a b : Track)
  | glue (f : Frame) (a b dst : Track)
  | rewind (f : Frame) (dst : Track)
  | halt (idx : List Bool) (src dst : Track)

def State.live : State → Prop
  | .halt .. => False
  | _ => True

/-- The index tape carries `i` itself: complement its low bit as we
    advance. On return, pop the second bucket first, writing the row
    backwards on the tape just emptied by `deal`, then the first bucket.
    Thus the concatenating scan also rewinds all three heads. -/
def tick : State → State
  | .copy i (x::xs) l => .copy i xs (x::l)
  | .copy i [] l => .reset i l [] []
  | .reset i (x::l) s t => .reset i l (x::s) (x::t)
  | .reset i [] s t => .next ⟨s,[],i⟩ t
  | .next ⟨s,l,d::ds⟩ xs => .deal ⟨s,d::l,ds⟩ (!d) xs [] []
  | .next f xs => .rewind f xs
  | .deal f _ [] a b => .glue f a b []
  | .deal f r (x::xs) a b =>
    let r' := if x.isNone then !r else r
    if r then .deal f r' xs a (x::b) else .deal f r' xs (x::a) b
  | .glue f a (x::b) t => .glue f a b (x::t)
  | .glue f (x::a) [] t => .glue f a [] (x::t)
  | .glue f [] [] t => .next f t
  | .rewind ⟨s,d::l,i⟩ t => .rewind ⟨s,l,d::i⟩ t
  | .rewind ⟨s,[],i⟩ t => .halt i s t
  | .halt i s t => .halt i s t

private theorem copy_run (i : List Bool) (xs l : Track) :
    Path tick State.live (.copy i xs l) (2*xs.length+1) (.reset i l xs xs) := by
  induction xs generalizing l with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = (2*xs.length+1)+1+1 by omega]
    exact .more trivial ((ih (x::l)).last trivial)

private theorem record_run (f : Frame) (d : Bool) (bs : List Bool) (xs a b : Track) :
    Path tick State.live (.deal f d (record bs ++ xs) a b) (bs.length+1)
      (.deal f (!d) xs (if d then a else (record bs).reverse ++ a)
        (if d then (record bs).reverse ++ b else b)) := by
  induction bs generalizing a b with
  | nil => cases d <;> exact .more trivial (.nil _)
  | cons x bs ih =>
    have eq : record (x::bs) = some x :: record bs := rfl
    rw [eq,List.reverse_cons,List.length_cons]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    cases d
    · exact .more trivial (ih (some x::a) b)
    · exact .more trivial (ih a (some x::b))

private theorem deal_run (f : Frame) (d : Bool) (w : ℕ) {xs ys zs : List ℕ}
    (h : Deal xs ys zs) (a b : Track) :
    Path tick State.live (.deal f d (row w xs) a b) (xs.length*(w+1))
      (.deal f d [] ((row w (if d then zs else ys)).reverse ++ a)
        ((row w (if d then ys else zs)).reverse ++ b)) := by
  induction h generalizing a b with
  | nil => cases d <;> rw [List.length_nil,Nat.zero_mul] <;> exact .nil _
  | @pair xs ys zs x y _ ih =>
    let X := record (mask w x)
    let Y := record (mask w y)
    have pass := record_run f d (mask w x) (Y ++ row w xs) a b
    have len (n : ℕ) : (mask w n).length = w := List.length_ofFn
    have cons (v : ℕ) (vs : List ℕ) : row w (v::vs) = record (mask w v) ++ row w vs := rfl
    rw [List.length_cons,List.length_cons,show (xs.length+1+1)*(w+1) =
      (w+1)+(w+1)+xs.length*(w+1) by ring]
    cases d
    · have t := (pass.trans (record_run f true (mask w y) (row w xs) (X.reverse ++ a) b)).trans
        (ih (X.reverse ++ a) (Y.reverse ++ b))
      simp only [len,Bool.false_eq_true,ite_false,cons,List.reverse_append,
        List.append_assoc,X,Y] at t ⊢
      exact t
    · have t := (pass.trans (record_run f false (mask w y) (row w xs) a (X.reverse ++ b))).trans
        (ih (Y.reverse ++ a) (X.reverse ++ b))
      simp only [len,ite_true,cons,List.reverse_append,
        List.append_assoc,X,Y] at t ⊢
      exact t

private theorem glue_run (f : Frame) (a b t : Track) :
    Path tick State.live (.glue f a b t) (a.length+b.length+1)
      (.next f (a.reverse ++ (b.reverse ++ t))) := by
  induction b generalizing t with
  | nil =>
    induction a generalizing t with
    | nil => exact .more trivial (.nil _)
    | cons x a ih =>
      simp only [List.length_cons,List.length_nil,Nat.add_zero,List.reverse_cons,
        List.reverse_nil,List.nil_append,List.append_assoc,List.cons_append] at ih ⊢
      exact .more trivial (ih (x::t))
  | cons x b ih =>
    rw [List.length_cons,Nat.add_succ a.length b.length,List.reverse_cons,List.append_assoc b.reverse]
    exact .more trivial (ih (x::t))

/-- Exact clock from one pass boundary to the next. `n` counts records,
    not bits. Both scratch tapes are empty at every such boundary. -/
def passTime (w n : ℕ) := 2*(n*(w+1))+3

theorem partition_run (s : Track) (l i : List Bool) (d : Bool) (w : ℕ)
    {xs ys zs : List ℕ} (h : Deal xs ys zs) :
    Path tick State.live (.next ⟨s,l,d::i⟩ (row w xs)) (passTime w xs.length)
      (.next ⟨s,d::l,i⟩ (row w (merge (!d) ys zs))) := by
  let f : Frame := ⟨s,d::l,i⟩
  let a := row w (if !d then zs else ys)
  let b := row w (if !d then ys else zs)
  have go := deal_run f (!d) w h [] []
  simp only [List.append_nil] at go
  have back := glue_run f a.reverse b.reverse []
  rw [List.length_reverse,List.length_reverse,List.reverse_reverse,List.reverse_reverse,
    List.append_nil] at back
  have size : a.length + b.length = xs.length*(w+1) := by
    cases d <;> simp only [a,b,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      row_size,← Nat.add_mul]
    · rw [Nat.add_comm zs.length,h.size]
    · rw [h.size]
  have dest : a ++ b = row w (merge (!d) ys zs) := by
    cases d <;> simp [a,b,merge,row_append]
  rw [size,dest] at back
  rw [passTime,show 2*(xs.length*(w+1))+3 =
    (xs.length*(w+1)+1 + (xs.length*(w+1)+1))+1 by omega]
  exact .more trivial ((go.last trivial).trans back)

private theorem rounds_run (s : Track) (l i : List Bool) (w : ℕ) {xs out : List ℕ}
    (h : Rounds (i.map (!·)) xs out) :
    Path tick State.live (.next ⟨s,l,i⟩ (row w xs)) (i.length*passTime w xs.length)
      (.next ⟨s,i.reverse ++ l,[]⟩ (row w out)) := by
  induction i generalizing xs l with
  | nil =>
    cases h
    rw [List.length_nil,Nat.zero_mul]
    exact .nil _
  | cons d i ih =>
    cases h with
    | @pass _ _ _ ys zs _ deal rest =>
      have size : (merge (!d) ys zs).length = xs.length := by
        have := deal.size
        unfold merge; split <;> rw [List.length_append] <;> omega
      have tail := ih (d::l) rest
      rw [size] at tail
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.reverse_cons,List.append_assoc]
      exact (partition_run s l i d w deal).trans tail

private theorem rewind_run (s t : Track) (l i : List Bool) :
    Path tick State.live (.rewind ⟨s,l,i⟩ t) (l.length+1) (.halt (l.reverse ++ i) s t) := by
  induction l generalizing i with
  | nil => exact .more trivial (.nil _)
  | cons d l ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .more trivial (ih (d::i))

def translateTime (m w : ℕ) := 2*(2^m*(w+1))+2 + m*passTime w (2^m) + (m+2)

theorem complement_mask (i : Fin (2^m)) :
    mask m (complement i).val = (mask m i.val).map (!·) := by
  apply List.ext_getElem
  · simp [mask]
  · intro j _ _
    simp [mask,complement,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]

/-- A complete single path. Initial tapes: low-first index and the old
    row in increasing order. Final tapes: both unchanged, plus the row
    in `join` order. No table of translated addresses is an input. -/
theorem xorRow_run (w : ℕ) (i : Fin (2^m)) (a : Fin (2^m) → ℕ) :
    let s := row w (List.ofFn a)
    Path tick State.live (.copy (mask m i.val) s []) (translateTime m w)
      (.halt (mask m i.val) s (row w (List.ofFn fun j => a (join i j)))) := by
  let idx := mask m i.val
  let s := row w (List.ofFn a)
  let t := row w (List.ofFn fun j => a (join i j))
  have order := join_order i a
  rw [complement_mask] at order
  have mid := rounds_run s [] idx w order
  rw [List.append_nil,List.length_ofFn] at mid
  have last := rewind_run s t idx.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at last
  have path := (((copy_run idx s []).last trivial).trans mid).last trivial
  have total := path.trans last
  rw [show idx.length = m from List.length_ofFn,
    show s.length = 2^m*(w+1) by simp only [s,row_size,List.length_ofFn]] at total
  rw [translateTime,show m+2 = 1+(m+1) by omega,← Nat.add_assoc]
  exact total

#check partition_run
#print axioms partition_run
#check xorRow_run
#print axioms xorRow_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep

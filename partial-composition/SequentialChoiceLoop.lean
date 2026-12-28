module
public import SequentialChoiceRound

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {m k t : ℕ}

/- The first value word has 2k+1 bits. Collecting one unary mark per
   pair computes the loop count from the input, even for k = 0. `hist`
   is the left side of the history tape: its head stays at the growing
   end until all rounds are finished. The separators keep zero-bit
   indices observable. -/
inductive Loop where
  | measure (odd : Bool) (s : Track) (left : List Bool) (fuel : List Unit)
  | reset (s : Track) (left : List Bool) (fuel : List Unit)
  | ready (fuel : List Unit) (hist s : Track)
  | work (fuel : List Unit) (hist : Track) (pc : ChoiceRound)
  | emit (fuel : List Unit) (hist : Track) (i : List Bool) (blank : List Unit) (s dst : Track)
  | release (fuel : List Unit) (hist : Track) (blank : List Unit) (s dst : Track)
  | clear (fuel : List Unit) (hist s : Track) (blank : List Unit) (dst : Track)
  | home (fuel : List Unit) (hist : Track) (blank : List Unit) (dst : Track)
  | rewind (hist out s : Track)
  | halt (s hist : Track)

def Loop.live : Loop → Prop
  | .halt .. => False
  | _ => True

/-- `blank` tracks crossed, erased cells until the head returns home.
    The role swap in `home` changes which of the two row tapes is active;
    it never moves a word. Only the final rewind exposes the history from
    its low-index end. -/
def loopStep : Loop → Loop
  | .measure b (some d::s) l f => .measure (!b) s (d::l) (if b then ()::f else f)
  | .measure _ (none::s) l f => .reset (none::s) l f
  | .reset s (d::l) f => .reset (some d::s) l f
  | .reset s [] f => .ready f [] s
  | .ready (_::f) h s => .work f h (.pick (.seed s [] []))
  | .work f h (.update (.halt i s t)) => .emit f h i [] s t
  | .work f h pc => .work f h (roundStep pc)
  | .emit f h (d::i) a s t => .emit f (some d::h) i (()::a) s t
  | .emit f h [] a s t => .release f (none::h) a s t
  | .release f h (_::a) s t => .release f h a s t
  | .release f h [] s t => .clear f h s [] t
  | .clear f h (_::s) a t => .clear f h s (()::a) t
  | .clear f h [] a t => .home f h a t
  | .home f h (_::a) t => .home f h a t
  | .home f h [] t => .ready f h t
  | .ready [] h s => .rewind h [] s
  | .rewind (d::h) out s => .rewind h (d::out) s
  | .rewind [] out s => .halt s out
  | pc => pc

def loopStart (s : Track) : Loop := .measure false s [] []

private theorem measure_run (k : ℕ) (xs : List Bool) (len : xs.length = 2*k+1)
    (s : Track) (l : List Bool) (f : List Unit) :
    Path loopStep Loop.live (.measure false (record xs ++ s) l f) (2*(2*k+1)+1)
      (.reset (record xs ++ s) l (List.replicate k () ++ f)) := by
  induction k generalizing xs l f with
  | zero =>
    match xs with
    | [] => simp at len
    | [_] => exact .more trivial (.more trivial (.more trivial (.nil _)))
    | _::_::_ => simp at len
  | succ k ih =>
    match xs with
    | [] => simp at len
    | [_] => simp at len
    | a::b::xs =>
      simp only [List.length_cons] at len
      have tail := ih xs (by omega) (b::a::l) (()::f)
      have marks : List.replicate (k+1) () ++ f = List.replicate k () ++ ()::f := by
        rw [List.replicate_add,List.append_assoc]; rfl
      rw [marks,show 2*(2*(k+1)+1)+1 = 2*(2*k+1)+1+1+1+1+1 by omega]
      exact .more trivial (.more trivial ((tail.last trivial).last trivial))

private theorem start_run (k : ℕ) (x : ℕ) (s : Track) :
    let src := record (mask (2*k+1) x) ++ s
    Path loopStep Loop.live (loopStart src) (2*(2*k+1)+2)
      (.ready (List.replicate k ()) [] src) := by
  have p := measure_run k (mask (2*k+1) x) List.length_ofFn s [] []
  rw [List.append_nil] at p
  exact p.last trivial

private theorem emit_run (f : List Unit) (h s t : Track) (i : List Bool) (a : List Unit) :
    Path loopStep Loop.live (.emit f h i a s t) (2*i.length+1)
      (.release f ((record i).reverse ++ h) a s t) := by
  induction i generalizing h a with
  | nil => exact .more trivial (.nil _)
  | cons d i ih =>
    rw [show record (d::i) = some d :: record i from rfl,List.reverse_cons,List.append_assoc,
      List.length_cons,show 2*(i.length+1)+1 = 2*i.length+1+1+1 by omega]
    exact .more trivial ((ih (some d::h) (()::a)).last trivial)

private theorem clear_run (f : List Unit) (h s t : Track) (a : List Unit) :
    Path loopStep Loop.live (.clear f h s a t) (2*s.length+1) (.home f h a t) := by
  induction s generalizing a with
  | nil => exact .more trivial (.nil _)
  | cons d s ih =>
    rw [List.length_cons,show 2*(s.length+1)+1 = 2*s.length+1+1+1 by omega]
    exact .more trivial ((ih (()::a)).last trivial)

private theorem finish_run (h out s : Track) :
    Path loopStep Loop.live (.rewind h out s) (h.length+1) (.halt s (h.reverse ++ out)) := by
  induction h generalizing out with
  | nil => exact .more trivial (.nil _)
  | cons d h ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact .more trivial (ih (d::out))

def loopRow (w : ℕ) (a : Vector ℕ (2^m)) :=
  row w (List.ofFn fun j : Fin (2^m) => a[j.val])

def loopHistory (h : Vector (Fin (2^m)) t) := row m (h.toList.map Fin.val)

private theorem history_push (h : Vector (Fin (2^m)) t) (i : Fin (2^m)) :
    loopHistory (h.push i) = loopHistory h ++ record (mask m i.val) := by
  have push : (h.push i).toList = h.toList ++ [i] := by simp [Vector.push,Vector.toList]
  rw [loopHistory,push,List.map_append,row_append]
  simp [loopHistory,row]

private def cells (m k t : ℕ) := loopRow (2*k+1) (BitTime.values (BitTime.machine m k t).1)
private def history (m k t : ℕ) := loopHistory (BitTime.machine m k t).2.1

private theorem sizes (m k t : ℕ) : (cells m k t).length = 2^m*(2*k+2) ∧
    (history m k t).length = t*(m+1) := by
  simp [cells,loopRow,history,loopHistory,row_size]

/-- Includes entry and exit from `machine_round`, sending and erasing the
    index, erasing the old bank, both return scans and the bank swap. -/
def loopRoundTime (m k : ℕ) := roundTime m (2*k+1) + 2*m + 2*(2^m*(2*k+2)) + 6

private theorem loop_round (m k t : ℕ) (f : List Unit) :
    Path loopStep Loop.live (.ready (()::f) (history m k t).reverse (cells m k t))
      (loopRoundTime m k) (.ready f (history m k (t+1)).reverse (cells m k (t+1))) := by
  let i := (BitTime.select (BitTime.machine m k t).1).1
  let h := (history m k t).reverse
  let s := cells m k t
  let dst := cells m k (t+1)
  have p : Path loopStep Loop.live _ _ _ := (machine_round m k t).lift (.work f h) (by
    intro pc live
    cases pc with
    | pick => exact ⟨trivial,rfl⟩
    | update pc => cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have q := (emit_run f h s dst (mask m i.val) []).last trivial
  rw [show (mask m i.val).length = m from List.length_ofFn] at q
  have r := (clear_run f ((record (mask m i.val)).reverse ++ h) s dst []).last trivial
  rw [show s.length = 2^m*(2*k+2) from (sizes m k t).1] at r
  have more : history m k (t+1) = history m k t ++ record (mask m i.val) := by
    unfold history
    rw [BitTime.machine]
    exact history_push _ _
  rw [more,List.reverse_append,loopRoundTime,show roundTime m (2*k+1) + 2*m +
    2*(2^m*(2*k+2)) + 6 = roundTime m (2*k+1)+1+(2*m+1+1)+(2*(2^m*(2*k+2))+1+1)+1 by omega]
  exact .more trivial (((p.last trivial).trans q).trans r)

private theorem many_run (m k t n : ℕ) :
    Path loopStep Loop.live (.ready (List.replicate n ()) (history m k t).reverse (cells m k t))
      (n*loopRoundTime m k) (.ready [] (history m k (t+n)).reverse (cells m k (t+n))) := by
  induction n generalizing t with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,Nat.succ_mul,Nat.add_comm (n*loopRoundTime m k),
      show t+(n+1) = t+1+n by omega]
    exact (loop_round m k t _).trans (ih (t+1))

/-- The initial measurement and final history rewind are both charged. -/
def loopTime (m k : ℕ) := 2*(2*k+1)+2 + k*loopRoundTime m k + (k*(m+1)+2)

private theorem start_cells (m k : ℕ) :
    Path loopStep Loop.live (loopStart (cells m k 0)) (2*(2*k+1)+2)
      (.ready (List.replicate k ()) [] (cells m k 0)) := by
  let a := BitTime.values (BitTime.machine m k 0).1
  have head (n : ℕ) (x : Fin (n+1) → ℕ) :
      Path loopStep Loop.live (loopStart (row (2*k+1) (List.ofFn x))) (2*(2*k+1)+2)
        (.ready (List.replicate k ()) [] (row (2*k+1) (List.ofFn x))) := by
    rw [List.ofFn_succ]
    exact start_run k (x 0) (row (2*k+1) (List.ofFn fun j : Fin n => x j.succ))
  have nonempty (n : ℕ) (hn : 0 < n) (x : Fin n → ℕ) :
      Path loopStep Loop.live (loopStart (row (2*k+1) (List.ofFn x))) (2*(2*k+1)+2)
        (.ready (List.replicate k ()) [] (row (2*k+1) (List.ofFn x))) := by
    cases n with
    | zero => omega
    | succ n => exact head n x
  exact nonempty _ (Nat.two_pow_pos m) (fun j => a[j.val])

/-- Starting with the supplied initial value row alone, run exactly k
    selections and updates. The terminal state contains only the final
    row and the chronological history, both at home, with all work tapes
    clear. In particular one separator survives per index when m = 0. -/
theorem loop_run (m k : ℕ) :
    Path loopStep Loop.live (loopStart (loopRow (2*k+1) (run m 0).1)) (loopTime m k)
      (.halt (loopRow (2*k+1) (run m k).1) (loopHistory (run m k).2)) := by
  have p := start_cells m k
  have q := many_run m k 0 k
  rw [Nat.zero_add,show history m k 0 = [] from rfl,List.reverse_nil] at q
  have r := finish_run (history m k k).reverse [] (cells m k k)
  rw [List.length_reverse,(sizes m k k).2,List.reverse_reverse,List.append_nil] at r
  have done := ((p.trans q).last trivial).trans r
  have first : BitTime.values (BitTime.machine m k 0).1 = (run m 0).1 :=
    congrArg Prod.fst (BitTime.machine_spec m (Nat.zero_le k))
  have last := BitTime.machine_spec m (le_refl k)
  have final : BitTime.values (BitTime.machine m k k).1 = (run m k).1 := congrArg Prod.fst last
  have hist : (BitTime.machine m k k).2.1 = (run m k).2 := congrArg (fun d => d.2.1) last
  unfold cells history at done
  rw [first,final,hist] at done
  rw [loopTime,show 2*(2*k+1)+2 + k*loopRoundTime m k + (k*(m+1)+2) =
    2*(2*k+1)+2 + k*loopRoundTime m k + 1 + (k*(m+1)+1) by omega]
  exact done

private theorem loop_bound (m k : ℕ) (pos : 1 ≤ k) : loopTime m k ≤ 2*(k*roundTime m (2*k+1)) := by
  have unit : 2*(2*k+1)+4 + (2*m + 2*(2^m*(2*k+2)) + 6) + (m+1) ≤ roundTime m (2*k+1) := by
    have pick := choiceTime_eq m (2*k+1)
    have a := Nat.le_mul_of_pos_left (3*(2*k+1)+2*m+4) (Nat.two_pow_pos m)
    have b := Nat.mul_le_mul_right (2^m*(2*k+2)) (show 4 ≤ 2*m+4 by omega)
    rw [roundTime,updateTime_eq,show 2*k+1+1 = 2*k+2 by omega]
    omega
  have extra := Nat.mul_le_mul_left k unit
  have init := Nat.le_mul_of_pos_left (2*(2*k+1)+4) pos
  simp only [loopTime,loopRoundTime,Nat.mul_add] at extra init ⊢
  omega

theorem loop_budget {N : ℕ} (large : 16 ≤ depth N) :
    loopTime (labels N) (groups N) ≤ 2^31 * N^8 * (Nat.log 2 N+1)^3 := by
  have pos : 1 ≤ groups N := Nat.two_pow_pos _
  refine (loop_bound (labels N) (groups N) pos).trans
    ((Nat.mul_le_mul_left 2 (rounds_budget large)).trans ?_)
  exact le_of_eq (by ring)

#check loop_run
#print axioms loop_run
#check loop_budget
#print axioms loop_budget
end PartialComposition.Secret.Linear.Sweep.SequentialSweep

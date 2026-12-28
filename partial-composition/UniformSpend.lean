module
public import SequentialChoiceRouteBinary

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)

/- A natural-number field in these controllers is a unary stack (one mark
   per successor), not a word. A transition tests emptiness or a fixed
   number of top symbols and makes bounded pushes/pops. In particular no
   register is copied in a transition. Clocks are observations only. -/

def Within {α : Type} (f : α → α) (live : α → Prop) (s : α) (b : ℕ) (t : α) : Prop :=
  ∃ n ≤ b, Path f live s n t

namespace Within
variable {α β : Type} {f : α → α} {live : α → Prop} {s t u : α} {a b : ℕ}

theorem mono (p : Within f live s a t) (h : a ≤ b) : Within f live s b t := by
  obtain ⟨n,l,r⟩ := p
  exact ⟨n,l.trans h,r⟩

theorem trans (p : Within f live s a t) (q : Within f live t b u) :
    Within f live s (a+b) u := by
  obtain ⟨n,l,r⟩ := p
  obtain ⟨m,k,v⟩ := q
  exact ⟨n+m,Nat.add_le_add l k,r.trans v⟩

theorem lift {g : β → β} {active : β → Prop} (p : Within f live s a t)
    (k : α → β) (compat : ∀ x, live x → active (k x) ∧ g (k x) = k (f x)) :
    Within g active (k s) a (k t) := by
  obtain ⟨n,l,r⟩ := p
  exact ⟨n,l,r.lift k compat⟩

end Within

/-- Stage stack, first stage at the top. Push a delimiter, then one mark
    per unit. No stage is an atomic symbol. -/
def pack : List ℕ → List Bool → List Bool
  | [], acc => acc
  | t::l, acc => pack l (List.replicate t true ++ false::acc)

/-- Keep the surplus over the all-fours tail. After forming u by a
    tripling pass and a halving pass, emit min(u,4+surplus) by simultaneous
    pops. When the surplus runs out, the remaining stages all emit four. -/
inductive Spend where
  | draw (n t x : ℕ) (out : List Bool)
  | triple (n t x b : ℕ) (out : List Bool)
  | half (n x b u : ℕ) (out : List Bool)
  | push (n x u v : ℕ) (out : List Bool)
  | clear (n u v : ℕ) (out : List Bool)
  | fours (n : ℕ) (out : List Bool)
  | done (out : List Bool)

def Spend.live : Spend → Prop
  | .done _ => False
  | _ => True

def spendStep : Spend → Spend
  | .draw 0 0 0 o => .done o
  | .draw 0 t x o => .draw 0 (t-1) (x-1) o
  | .draw (n+1) t x o => .triple n t (x+4) 0 (false::o)
  | .triple n 0 x b o => .half n x (b-1) 0 o
  | .triple n (t+1) x b o => .triple n t x (b+3) o
  | .half n x (b+2) u o => .half n x b (u+1) o
  | .half n x _ u o => .push n x u 0 o
  | .push n 0 u v o => .clear n u v o
  | .push n (x+1) 0 v o => .draw n v (x+1) o
  | .push n (x+1) (u+1) v o => .push n x u (v+1) (true::o)
  | .clear n (u+1) v o => .clear n u v o
  | .clear n 0 (v+1) o => .clear n 0 v o
  | .clear n 0 0 o => .fours n o
  | .fours 0 o => .done o
  | .fours (n+1) o => .fours n (true::true::true::true::false::o)
  | .done o => .done o

private theorem triple_run (n t x b : ℕ) (o : List Bool) :
    Path spendStep Spend.live (.triple n t x b o) (t+1) (.half n x (b+3*t-1) 0 o) := by
  induction t generalizing b with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .more trivial (.nil _)
  | succ t ih => rw [show b+3*(t+1) = b+3+3*t by omega]; exact .more trivial (ih (b+3))

private theorem half_run (n x b u : ℕ) (o : List Bool) :
    Path spendStep Spend.live (.half n x b u o) (b/2+1) (.push n x (u+b/2) 0 o) := by
  induction b using Nat.strong_induction_on generalizing u with
  | ind b ih =>
    match b with
    | 0 | 1 => exact .more trivial (.nil _)
    | b+2 =>
      rw [show (b+2)/2+1 = b/2+1+1 by omega,show u+(b+2)/2 = u+1+b/2 by omega]
      exact .more trivial (ih b (by omega) (u+1))

private theorem push_run (n x u v : ℕ) (o : List Bool) :
    let j := min x u
    Path spendStep Spend.live (.push n x u v o) j
      (.push n (x-j) (u-j) (v+j) (List.replicate j true ++ o)) := by
  induction x generalizing u v o with
  | zero => simp only [Nat.zero_min,Nat.sub_zero,Nat.add_zero,List.replicate_zero,List.nil_append]; exact .nil _
  | succ x ih =>
    cases u with
    | zero => simp only [Nat.min_zero,Nat.sub_zero,Nat.add_zero,List.replicate_zero,List.nil_append]; exact .nil _
    | succ u =>
      dsimp only
      rw [show min (x+1) (u+1) = min x u+1 by omega,Nat.succ_sub_succ_eq_sub,
        Nat.succ_sub_succ_eq_sub,show v+(min x u+1) = v+1+min x u by omega,
        List.replicate_add,List.append_assoc]
      exact .more trivial (ih u (v+1) (true::o))

private theorem clear_run (n u v : ℕ) (o : List Bool) :
    Path spendStep Spend.live (.clear n u v o) (v+u+1) (.fours n o) := by
  induction u with
  | zero =>
    induction v with
    | zero => exact .more trivial (.nil _)
    | succ v ih => exact .more trivial ih
  | succ u ih => exact .more trivial ih

private theorem fours_run (n : ℕ) (o : List Bool) :
    Path spendStep Spend.live (.fours n o) (n+1) (.done (pack (List.replicate n 4) o)) := by
  induction n generalizing o with
  | zero => exact .more trivial (.nil _)
  | succ n ih => rw [List.replicate_succ,pack]; exact .more trivial (ih _)

private theorem finish_run (t x : ℕ) (o : List Bool) :
    Within spendStep Spend.live (.draw 0 t x o) (t+x+1) (.done o) := by
  induction t generalizing x with
  | zero =>
    induction x with
    | zero => exact ⟨1,le_rfl,.more trivial (.nil _)⟩
    | succ x ih => obtain ⟨m,l,p⟩ := ih; exact ⟨m+1,by omega,.more trivial p⟩
  | succ t ih =>
    obtain ⟨m,l,p⟩ := ih (x-1)
    exact ⟨m+1,by omega,.more trivial p⟩

/-- The physical tape is the reverse of the numerical schedule, encoded
    in unary. The bound counts every transfer, even for an all-fours tail. -/
theorem spend_run (B n t x : ℕ) (o : List Bool) (lo : 4 ≤ t) (ht : t ≤ B) (hx : x+4 ≤ B) :
    Within spendStep Spend.live (.draw n t x o) ((n+1)*(8*B+12))
      (.done (pack (plan.fillTail n t (x+n*4)) o)) := by
  induction n generalizing t x o with
  | zero => rw [plan.fillTail,pack,Nat.one_mul]; exact (finish_run t x o).mono (by omega)
  | succ n ih =>
    let u := (3*t-1)/2
    let a := false::o
    have p := triple_run n t (x+4) 0 a
    have q := half_run n (x+4) (3*t-1) 0 a
    rw [Nat.zero_add] at p q
    have start : Path spendStep Spend.live (.draw (n+1) t x o) (t+1+(u+1)+1)
        (.push n (x+4) u 0 a) := .more trivial (p.trans q)
    have r := push_run n (x+4) u 0 a
    dsimp only at r
    rw [Nat.zero_add] at r
    have hu : u ≤ 2*B := by unfold u; omega
    rw [plan.fillTail,Nat.succ_mul (n+1)]
    split
    next h =>
      have le : x+4 ≤ u := by unfold u; omega
      rw [min_eq_left le,Nat.sub_self] at r
      rw [show x+(n+1)*4-n*4 = x+4 by omega,pack]
      have s := clear_run n (u-(x+4)) (x+4) (List.replicate (x+4) true ++ a)
      have z := fours_run n (List.replicate (x+4) true ++ a)
      have lower := Nat.le_mul_of_pos_right (n+1) (show 0 < 8*B+12 by omega)
      refine ⟨_,?_,(((start.trans r).last trivial).trans s).trans z⟩
      omega
    next h =>
      have lt : u < x+4 := by unfold u; omega
      rw [min_eq_right lt.le,Nat.sub_self] at r
      have pos : 4 ≤ u := by unfold u; omega
      obtain ⟨m,l,z⟩ := ih u (x+4-u) (List.replicate u true ++ a) pos (by omega) (by omega)
      rw [show x+(n+1)*4-(3*t-1)/2 = x+4-u+n*4 by unfold u; omega,pack]
      have e := (start.trans r).last trivial
      have branch : spendStep (.push n (x+4-u) 0 u (List.replicate u true ++ a)) =
          .draw n u (x+4-u) (List.replicate u true ++ a) := by
        cases h' : x+4-u with
        | zero => omega
        | succ => rfl
      rw [branch] at e
      refine ⟨_,?_,e.trans z⟩
      omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform

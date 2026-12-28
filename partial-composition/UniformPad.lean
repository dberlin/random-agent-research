module
public import UniformDecoder

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- Optional ordinary-integer interface. Boot the synthesizer with an
    empty index. Its first request for a bit stops with the whole wiring
    still on the two framing stacks. Supply the unpadded low-first index
    there, extending it at the high end with zeroes. -/
inductive IntegerPC where
  | prepare (xs : List Bool) (pc : Machine)
  | pad (src : List Bool) (w rev : List Wire) (xs out : List Bool)
  | back (src : List Bool) (rev w : List Wire) (out : List Bool)
  | run (pc : Routing.PC)
  | overflow (src : List Bool) (rev : List Wire) (xs out : List Bool)

def IntegerPC.live : IntegerPC → Prop
  | .run pc => pc.live
  | .overflow .. => False
  | _ => True

def integerStep : IntegerPC → IntegerPC
  | .prepare xs (.run (.frame src (.reject w rev [] []))) => .pad src w rev xs []
  | .prepare xs pc => .prepare xs (tick pc)
  | .pad src (.bit a::w) rev xs out => .pad src w (.bit a::rev) xs.tail (xs.headD false::out)
  | .pad src (.mark a::w) rev xs out => .pad src w (.mark a::rev) xs out
  | .pad src (.turn::w) rev xs out => .pad src w (.turn::rev) xs out
  | .pad src [] rev [] out => .back src rev [] (false::out)
  | .pad src [] rev [x] out => .back src rev [] (x::out)
  | .pad src [] rev xs out => .overflow src rev xs out
  | .back src (a::rev) w out => .back src rev (a::w) out
  | .back src [] w out => .run (.frame src (.go w [] out []))
  | .run pc => .run (Routing.step pc)
  | pc => pc

def integerBoot (src xs : List Bool) := IntegerPC.prepare xs (boot src [])

private theorem prepare_lift (xs : List Bool) (pc : Machine) (h : pc.live) :
    IntegerPC.live (.prepare xs pc) ∧ integerStep (.prepare xs pc) = .prepare xs (tick pc) := by
  cases pc with
  | run pc =>
    cases pc with
    | frame src f =>
      cases f with
      | reject => exact h.elim
      | _ => exact ⟨trivial,rfl⟩
    | _ => exact ⟨trivial,rfl⟩
  | _ => exact ⟨trivial,rfl⟩

private theorem rewind_run (src out : List Bool) (rev w : List Wire) :
    Path integerStep IntegerPC.live (.back src rev w out) (rev.length+1)
      (.run (.frame src (.go (rev.reverse ++ w) [] out []))) := by
  induction rev generalizing w with
  | nil => exact .more trivial (.nil _)
  | cons a rev ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact .more trivial (ih (a::w))

def paddedIndex (L : ℕ) (xs : List Bool) := List.replicate (L-xs.length) false ++ xs.reverse

private theorem pad_run (src : List Bool) (w rev : List Wire) (xs out : List Bool)
    (fit : xs.length ≤ need w+1) :
    Path integerStep IntegerPC.live (.pad src w rev xs out) (w.length+1)
      (.back src (w.reverse ++ rev) [] (paddedIndex (need w+1) xs ++ out)) := by
  induction w generalizing rev xs out with
  | nil =>
    cases xs with
    | nil => exact .more trivial (.nil _)
    | cons x xs =>
      have e : xs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons,need] at fit; omega)
      subst xs; exact .more trivial (.nil _)
  | cons a w ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    cases a with
    | mark a => exact .more trivial (ih (.mark a::rev) xs out fit)
    | turn => exact .more trivial (ih (.turn::rev) xs out fit)
    | bit a =>
      rw [need] at fit ⊢
      cases xs with
      | nil =>
        have e : paddedIndex (need w+1+1) [] ++ out = paddedIndex (need w+1) [] ++ false::out := by
          simp [paddedIndex,List.replicate_add,List.append_assoc]
        rw [e]
        exact .more trivial (ih (.bit a::rev) [] (false::out) (Nat.zero_le _))
      | cons x xs =>
        have e : paddedIndex (need w+1+1) (x::xs) ++ out = paddedIndex (need w+1) xs ++ x::out := by
          simp [paddedIndex,List.append_assoc]
        rw [e]
        exact .more trivial (ih (.bit a::rev) xs (x::out) (Nat.le_of_succ_le_succ fit))

private theorem wait_for_bit (src xs : List Bool) (w rev : List Wire) :
    ∃ v r,
      Within integerStep IntegerPC.live (.prepare xs (.run (.frame src (.go w rev [] []))))
        (w.length+2) (.pad src v r xs []) ∧
      need v = need w ∧ v.reverse ++ r = w.reverse ++ rev := by
  induction w generalizing rev with
  | nil => exact ⟨[],rev,⟨2,le_rfl,.more trivial (.more trivial (.nil _))⟩,rfl,rfl⟩
  | cons a w ih =>
    obtain ⟨v,r,⟨n,l,p⟩,same,eq⟩ := ih (a::rev)
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    cases a with
    | bit a => exact ⟨.bit a::w,rev,⟨2,by omega,.more trivial (.more trivial (.nil _))⟩,
        rfl,by rw [List.reverse_cons,List.append_assoc]⟩
    | mark a => exact ⟨v,r,⟨n+1,by omega,.more trivial p⟩,same,eq⟩
    | turn => exact ⟨v,r,⟨n+1,by omega,.more trivial p⟩,same,eq⟩

/-- The input need not contain leading zeroes or specify their count.
    The same generated instructions are reused for the actual decode. -/
theorem pad_start (large : 16 ≤ depth N) (xs : List Bool) (fit : xs.length ≤ indexBits N (plan N)) :
    Within integerStep IntegerPC.live (integerBoot (binary N) xs) (8192*N^2)
      (.run (Routing.start N (paddedIndex (indexBits N (plan N)) xs))) := by
  let src := binary N
  let w := wires N (plan N)
  have pre := (synthesis_run large []).lift (IntegerPC.prepare xs) (prepare_lift xs)
  obtain ⟨v,r,p,same,eq⟩ := wait_for_bit src xs w []
  rw [List.append_nil] at eq
  have len : v.length+r.length = w.length := by
    simpa only [List.length_append,List.length_reverse] using congrArg List.length eq
  have width : need v+1 = indexBits N (plan N) := by rw [same]; exact (wiring_spec N _).1
  have q := pad_run src v r xs [] (fit.trans_eq width.symm)
  rw [List.append_nil,eq,width] at q
  have z := rewind_run src (paddedIndex (indexBits N (plan N)) xs) w.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at z
  refine (((pre.trans p).trans ⟨_,le_rfl,q⟩).trans ⟨_,le_rfl,z⟩).mono ?_
  have cost : 2*w.length+1 ≤ 176*N := (wiring_spec N _).2.le.trans (route_budget large)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have := base_size large
  omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform

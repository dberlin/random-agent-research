module
public import SequentialChoiceReadLayer

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime
variable {N : ℕ} {l : List ℕ}

/-- Layer boundaries are detected by exhaustion of the current word
    stream, and the last layer by exhaustion of the rank stream. Every
    rank, including a zero-width one, ends with a separator. -/
inductive StackPC where
  | seed (color : Bool) (dir m i : List Bool) (f : Fields)
  | start (color : Bool) (dir m i : List Bool) (f : Fields) (xs : Track)
  | layer (color : Bool) (pc : BatchPC)
  | halt (color : Bool) (dir m i : List Bool) (f : Fields) (xs : Track)

def StackPC.live : StackPC → Prop
  | .halt .. => False
  | _ => True

def stackStep : StackPC → StackPC
  | .seed c d m i f => .start c d m i f [some c,none]
  | .start c d m i ⟨[],s,l⟩ xs => .halt c d m i ⟨[],s,l⟩ xs
  | .start c d m i f xs => .layer c (.ready d m i xs f [])
  | .layer c (.halt d m i f xs) => .start c d m i f xs
  | .layer c pc => .layer c (batchStep pc)
  | .halt c d m i f xs => .halt c d m i f xs

def seedDigit (b : ℕ → Bool) : {l : List ℕ} → Addresses.Bank N l → Bool
  | [], .seed a => b a
  | _::_, .layer _ _ _ prev => seedDigit b prev

def stageFields (b : ℕ → Bool) : {l : List ℕ} → Addresses.Bank N l → Fields → Fields
  | [], .seed _, f => f
  | _::l, .layer u w rs prev, f => stageFields b prev
      (replies b u w (fun i : Fin (groups N^l.length) => rs[i.val]) f)

def stageWidth : {l : List ℕ} → Addresses.Bank N l → ℕ
  | [], .seed _ => 1
  | _::_, .layer u w _ _ => u+1+bits N+w

def stageTime : {l : List ℕ} → Addresses.Bank N l → ℕ
  | [], .seed _ => 1
  | _::l, .layer u w _ prev => stageTime prev + 1 +
      layerTime N (groups N^l.length) (stageWidth prev) u w + 1

theorem stage_fit (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Addresses.Bank N l)
    (i : Fin (groups N^l.length)) : (Addresses.evaluate T b a).2[i.val] < 2^stageWidth a := by
  cases l with
  | nil =>
    cases a with
    | seed p => simp only [Addresses.evaluate,Vector.getElem_ofFn,stageWidth]; cases b p <;> decide
  | cons t l =>
    cases a with
    | layer u w rs prev =>
      simp only [Addresses.evaluate,Vector.getElem_ofFn,stageWidth,Addresses.fetch,Addresses.pack]
      exact Fin.isLt _

private theorem rank_nonempty (b : ℕ → Bool) (u w : ℕ) (n : ℕ) (p : 0 < n)
    (rs : Fin n → Addresses.Parent N) (f : Fields) : (replies b u w rs f).ranks ≠ [] := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [replies,List.ofFn_succ,List.foldr_cons]
    simp [Fields.add,parentFields,record]

def stackStart (N : ℕ) (c : Bool) (f : Fields) : StackPC :=
  .seed c (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) f

private theorem stack_walk (large : 16 ≤ depth N) (b : ℕ → Bool) (a : Addresses.Bank N l) (f : Fields) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let z := Addresses.evaluate T b a
    Path stackStep StackPC.live (stackStart N (seedDigit b a) (stageFields b a f)) (stageTime a)
      (.start z.1 (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) f
        (row (stageWidth a) z.2.toList)) := by
  induction l generalizing f with
  | nil =>
    cases a with
    | seed p =>
      dsimp only [Addresses.evaluate,stageTime,seedDigit,stageFields,stageWidth]
      have eq : (Vector.ofFn fun _ : Fin (groups N ^ ([] : List ℕ).length) => (b p).toNat).toList = [(b p).toNat] := by
        apply List.ext_getElem
        · simp
        · intro i h _; simp at h; have : i = 0 := by omega
          subst i; simp
      rw [eq]
      cases b p <;> exact .more trivial (.nil _)
  | cons t l ih =>
    cases a with
    | layer u w rs prev =>
      let d := directoryBits N
      let m := List.replicate (labels N) false
      let i := mask (bits N) 0
      let r := fun j : Fin (groups N^l.length) => rs[j.val]
      let tail := replies b u w r f
      let T := Systematic.full (Systematic.directory N) (valid large).le
      let z := Addresses.evaluate T b prev
      let src := row (stageWidth prev) z.2.toList
      have p := ih prev tail
      have ne : tail.ranks ≠ [] := rank_nonempty b u w _ (Nat.pow_pos (Nat.two_pow_pos _)) r f
      have go (g : Fields) (h : g.ranks ≠ []) : stackStep (.start z.1 d m i g src) =
          .layer z.1 (ready N src g []) := by
        obtain ⟨r,s,l⟩ := g
        cases r with
        | nil => exact (h rfl).elim
        | cons => rfl
      have q : Path stackStep StackPC.live _ _ _ :=
        (layer_run (l:=l) large b t (stageWidth prev) u w rs z.2 (stage_fit T b prev) f).lift
          (.layer z.1) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
      have next := p.last trivial
      rw [go tail ne] at next
      exact (next.trans q).last trivial

/-- No stage list, indexed old row or staged cache is required by the
    controller. `stageFields` describes its framed input, not an oracle
    called during the path. -/
theorem stack_run (large : 16 ≤ depth N) (b : ℕ → Bool) (a : Addresses.Bank N l) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let z := Addresses.evaluate T b a
    Path stackStep StackPC.live (stackStart N (seedDigit b a) (stageFields b a .nil)) (stageTime a+1)
      (.halt z.1 (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) .nil
        (row (stageWidth a) z.2.toList)) := (stack_walk large b a .nil).last trivial

#check stage_fit
#print axioms stage_fit
#check stack_run
#print axioms stack_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep

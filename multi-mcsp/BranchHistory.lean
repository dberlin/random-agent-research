module

public import BranchMenu

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan Classical

structure Entry where
  level : ℕ
  gate : Option (ℕ × ℕ × Bool)
  deriving DecidableEq

def uses : Option (ℕ × ℕ × Bool) → ℕ → Prop
  | none, _ => False
  | some (p,q,_), j => p = j ∨ q = j

def initial (n : ℕ) := List.replicate n (Entry.mk 0 none)

def append (L : List Entry) (t p q : ℕ) (b : Bool) := L ++ [⟨t,some (p,q,b)⟩]

/-- Encode *only* the named choices of the path to date. Gate polarity
    is retained in the history but never enters the eligibility decision. -/
def layout (n d t m : ℕ) (get : ℕ → Entry) : MatrixInput :=
  ⟨m,d,m,n,t,fun i j => uses (get i.val).gate j.val,
    fun i j => j.val < (get i.val).level,fun _ _ => False,fun _ _ => False⟩

def word (n d t : ℕ) (L : List Entry) :=
  (layout n d t L.length fun i => L[i]?.getD ⟨0,none⟩).tape

def Choose (w : Writer) (n d t : ℕ) (L : List Entry) (p q : ℕ) :=
  p < L.length ∧ q < L.length ∧ bitAt (TM.emitted w (word n d t L)) (q + L.length*p) = 1

/-- No assumption of an oracle which has already verified the prefix. -/
inductive Accepted (w : Writer) (n d : ℕ) : List Entry → Prop
  | root : Accepted w n d (initial n)
  | take {L : List Entry} {t p q : ℕ} (b : Bool) : Accepted w n d L → 1 ≤ t →
      (∀ e ∈ L, e.level ≤ t) → Choose w n d t L p q → Accepted w n d (append L t p q b)

def Correct (w : Writer) := ∀ z : Prefix, TM.emitted w z.tape = z.menu

lemma word_length (n d t : ℕ) (L : List Entry) :
    (word n d t L).length = L.length+d+L.length+n+t+5 + L.length*L.length +
      L.length*t + d*t + n*t := MatrixInput.tape_length _

lemma word_bound {n d t s : ℕ} {L : List Entry} (hn : n ≤ s) (hd : d ≤ s) (ht : t ≤ s)
    (hl : L.length ≤ s) : (word n d t L).length ≤ 4*(s*s)+5*s+5 := by
  rw [word_length]
  have := Nat.mul_le_mul hl hl
  have := Nat.mul_le_mul hl ht
  have := Nat.mul_le_mul hd ht
  have := Nat.mul_le_mul hn ht
  omega

end Multi.UnorderedGap.Branch

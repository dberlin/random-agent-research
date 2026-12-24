module

public import OriginPatterns

@[expose] public section

namespace GeodesicConsensus.Origins.Check
open Lanes

/-- Encode the lower n bits without assuming anything about the other bits. -/
def encode (v : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if v n then 2^n + encode v n else encode v n

lemma small (v : ℕ → Bool) (n : ℕ) : encode v n < 2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih => rw [encode,pow_succ]; split <;> omega

lemma read_encode (v : ℕ → Bool) (n i : ℕ) (lt : i < n) : (encode v n).testBit i = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [encode]
    by_cases eq : i = n
    · subst i; cases h : v n <;> simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (small v n)]
    have hi : i < n := by omega
    split
    · rw [Nat.testBit_two_pow_add_gt hi, ih hi]
    · exact ih hi

lemma read_variable (v : ℕ → Bool) (n i : ℕ) (lt : i < n) :
    (variableMask n i).testBit (encode v n) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lo := small v n
    have hi : 2^n ≤ 2^n + encode v n := by omega
    rw [variableMask,encode]
    by_cases eq : i = n
    · subst i
      cases h : v n <;> simp [Nat.testBit_shiftLeft,not_le.mpr lo,hi,full_bit lo]
    have prev := ih (show i < n by omega)
    have out := Lanes.outside n i _ hi
    cases bit : v n <;> simp [eq,duplicate,Nat.testBit_shiftLeft,not_le.mpr lo,hi,out,prev]

/-- A candidate pair of intermediate vertices connects the two red poles. -/
def connects (i j : ℕ) := legal 0 (i+2) (j+11) 1

def blocked (f : ℕ → Bool) :=
  ∀ i < 9, ∀ j < 9, connects i j → f (i+2) = true → f (j+11) = false

/-- Collect the one-bit positions of a finite list of masks. -/
def merge {A : Type} (l : List A) (f : A → ℕ) := l.foldr (fun x old => f x ||| old) 0

lemma mem_merge {A : Type} (l : List A) (f : A → ℕ) (k : ℕ) :
    (merge l f).testBit k = true ↔ ∃ x ∈ l, (f x).testBit k = true := by
  induction l with
  | nil => simp [merge]
  | cons a l ih =>
    change (f a ||| merge l f).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp

def conflicts := merge (List.range 9) fun i => merge (List.range 9) fun j =>
  if connects i j then variableMask 18 i &&& variableMask 18 (j+9) else 0

def interior (f : ℕ → Bool) := encode (fun i => f (i+2)) 18

lemma survives {f : ℕ → Bool} (h : blocked f) : conflicts.testBit (interior f) = false := by
  cases hit : conflicts.testBit (interior f)
  · rfl
  exfalso
  unfold conflicts at hit
  rw [mem_merge] at hit
  obtain ⟨i,hi,hit⟩ := hit
  rw [mem_merge] at hit
  obtain ⟨j,hj,edge⟩ := hit
  have a := List.mem_range.mp hi
  have b := List.mem_range.mp hj
  by_cases e : connects i j = true
  · simp only [e,↓reduceIte,Nat.testBit_and,Bool.and_eq_true,interior,
      read_variable _ 18 i (by omega),read_variable _ 18 (j+9) (by omega)] at edge
    exact Bool.false_ne_true ((h i a j b e edge.1).symm.trans edge.2)
  · simp [e] at edge

end GeodesicConsensus.Origins.Check

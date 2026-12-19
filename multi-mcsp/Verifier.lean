module

public import Model

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

variable {D : Type}

private theorem cons_iff {f : Table D} {l : List (Table D)} :
    Program (f :: l) ↔ Step l.toFinset f ∧ Program l := by
  constructor
  · intro h; cases h with | cons p q => exact ⟨q,p⟩
  · exact fun h => .cons h.2 h.1

/-- Use the same equality instance as `Program` even on finite coordinate types. -/
local instance (priority := high) : DecidableEq (Table D) :=
  inferInstanceAs (DecidableEq (Bool → Finset D → Prop))

variable [Fintype D]

abbrev Bits (D : Type) := Bool × Finset D → Bool

def printBits (f : Table D) : Bits D := fun p => decide (f p.1 p.2)
def readBits (u : Bits D) : Table D := fun b r => u (b,r) = true

omit [Fintype D] in
@[simp] theorem read_print (f : Table D) : readBits (printBits f) = f := by
  funext b r; simp [readBits,printBits]

/-- Compare on all rows, not by a test of formula equivalence. -/
def matchesBits (u : Bits D) (f : Table D) : Bool :=
  (univ : Finset (Bool × Finset D)).toList.all fun p => u p == printBits f p

theorem matches_iff (u : Bits D) (f : Table D) : matchesBits u f = true ↔ readBits u = f := by
  simp only [matchesBits, List.all_eq_true, mem_toList, mem_univ, forall_true_left, beq_iff_eq]
  constructor
  · intro h; rw [funext h, read_print]
  · rintro rfl p; simp [printBits,readBits]

def sources (l : List (Bits D)) : List (Table D) :=
  guard D ::
    ((univ : Finset D).toList.map (fun i => mono {i}) ++ l.map readBits)

theorem mem_sources (l : List (Bits D)) (f : Table D) :
    f ∈ sources l ↔ Has (l.map readBits).toFinset f := by
  simp only [sources, List.mem_cons, List.mem_append, List.mem_map, mem_toList, mem_univ,
    true_and, Has, Free, List.mem_toFinset]
  simp_rw [@eq_comm _ f]
  tauto

/-- Guess the value column of each gate. A gate is valid if some earlier
    source or pair of sources realizes the whole column by the same operation. -/
def checkGate (u : Bits D) (l : List (Bits D)) : Bool :=
  let W := sources l
  W.any fun f => matchesBits u (neg f) || W.any fun g =>
    matchesBits u (both f g) || matchesBits u (either f g)

theorem gate_iff (u : Bits D) (l : List (Bits D)) :
    checkGate u l = true ↔ Step (l.map readBits).toFinset (readBits u) := by
  simp only [checkGate, List.any_eq_true, mem_sources, Bool.or_eq_true, matches_iff]
  constructor
  · rintro ⟨f,hf,h | ⟨g,hg,h | h⟩⟩
    · rw [h]; exact .inv hf
    · rw [h]; exact .conj hf hg
    · rw [h]; exact .disj hf hg
  · generalize readBits u = t
    intro h
    cases h with
    | inv hf => exact ⟨_, hf, .inl rfl⟩
    | conj hf hg => exact ⟨_, hf, .inr ⟨_, hg, .inl rfl⟩⟩
    | disj hf hg => exact ⟨_, hf, .inr ⟨_, hg, .inr rfl⟩⟩

def checkProgram : List (Bits D) → Bool
  | [] => true
  | u :: l => checkGate u l && checkProgram l

theorem program_iff (l : List (Bits D)) :
    checkProgram l = true ↔ Program (l.map readBits) := by
  induction l with
  | nil => exact iff_of_true rfl .nil
  | cons u l ih =>
    rw [checkProgram, Bool.and_eq_true, gate_iff, ih, List.map_cons, cons_iff]

def verify (out : List (Bits D)) (s : ℕ) (l : List (Bits D)) : Bool :=
  decide (l.length ≤ s) && checkProgram l &&
    out.all fun u => (sources l).any fun f => matchesBits u f

def realizes (out : List (Bits D)) (s : ℕ) : Prop := Fits (out.map readBits).toFinset s

private theorem output_iff (u : Bits D) (l : List (Bits D)) :
    ((sources l).any fun f => matchesBits u f) = true ↔ Has (l.map readBits).toFinset (readBits u) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f,hf,eq⟩
    rw [(matches_iff _ _).mp eq]
    exact (mem_sources _ _).mp hf
  · exact fun h => ⟨_, (mem_sources _ _).mpr h, (matches_iff _ _).mpr rfl⟩

omit [Fintype D] in
private theorem roundtrip (p : List (Table D)) : (p.map printBits).map readBits = p := by
  induction p <;> simp_all

theorem verify_iff (out : List (Bits D)) (s : ℕ) :
    realizes out s ↔ ∃ l : List (Bits D), l.length ≤ s ∧ verify out s l = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, program_iff, List.all_eq_true, output_iff]
  constructor
  · rintro ⟨p,hp,len,h⟩
    refine ⟨p.map printBits, by simpa using len, ⟨by simpa using len, ?_⟩, ?_⟩
    · rw [roundtrip]; exact hp
    · rw [roundtrip]
      exact fun u hu => h (readBits u) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩))
  · rintro ⟨l,len,⟨_,hp⟩,h⟩
    refine ⟨l.map readBits, hp, by simpa using len, ?_⟩
    intro f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact h u hu

def rows (D : Type) [Fintype D] := Fintype.card (Bool × Finset D)

/-- The data width, gate budget `s` and output count are unary. Include three
    separators and every bit of every output table, including both guard values. -/
def inputSize (out : List (Bits D)) (s : ℕ) :=
  Fintype.card D + s + 3 + out.length + out.length * rows D

end
end Multi

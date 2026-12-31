module

public import PermuteSelector
public import LookupAtLength
public import Selector

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Lookup Clone

variable {D : Type} {m n : ℕ}

abbrev WordBit (n : ℕ) := Option (Addr n ⊕ Addr n)
abbrev Descriptor (m n : ℕ) := Fin m → Option (Fin n × Fin n)
abbrev Input (D : Type) (m : ℕ) := D ⊕ Addr m

theorem card_bits (n : ℕ) : Fintype.card (WordBit n) = 2*Nat.clog 2 n + 1 := by
  simp [WordBit,Addr,two_mul]

/-- The presence bit is zero for auxiliaries. A missing address returns
    zero on every output by the binary-table semantics. -/
def word (desc : Descriptor m n) (i : Fin m) (j : WordBit n) : Bool :=
  match desc i with
  | none => false
  | some (x,y) => match j with
    | none => true
    | some (.inl k) => decide (k ∈ binaryTag n x)
    | some (.inr k) => decide (k ∈ binaryTag n y)

def hit (i : Fin m) : Table (Input D m) := matchBits Sum.inr (binaryTag m i)

def pins (desc : Descriptor m n) (j : WordBit n) : Table (Input D m) :=
  binaryTable Sum.inr (word desc) j

theorem pin_at (desc : Descriptor m n) (j : WordBit n) {b : Bool} {R : Finset (Input D m)}
    {i : Fin m} (hi : hit i b R) : pins desc j b R ↔ word desc i j = true :=
  binaryTable_at Sum.inr (word desc) j (Nat.le_pow_clog (by decide) m) i hi

def reads (desc : Descriptor m n) (x y : Fin n) : Table (Input D m) :=
  fun b R => pins desc none b R ∧
    (∀ k, pins desc (some (.inl k)) b R ↔ k ∈ binaryTag n x) ∧
    (∀ k, pins desc (some (.inr k)) b R ↔ k ∈ binaryTag n y)

/-- Joint recognition of both endpoint fields: a live flag produces an
    actual address. Injectivity is required only for the endpoint codes. -/
theorem reads_iff (desc : Descriptor m n) (x y : Fin n) (b : Bool) (R : Finset (Input D m)) :
    reads desc x y b R ↔ ∃ i, hit i b R ∧ desc i = some (x,y) := by
  constructor
  · rintro ⟨⟨i,flag,h⟩,left,right⟩
    have hi : hit i b R := h
    refine ⟨i,hi,?_⟩
    cases e : desc i with
    | none => simp [word,e] at flag
    | some z =>
      obtain ⟨a,c⟩ := z
      have ax : a = x := (binaryTag n).injective (by
        ext k
        rw [← left,pin_at desc _ hi]
        simp [word,e])
      have cy : c = y := (binaryTag n).injective (by
        ext k
        rw [← right,pin_at desc _ hi]
        simp [word,e])
      rw [ax,cy]
  · rintro ⟨i,h,eq⟩
    simp [reads,pin_at desc _ h,word,eq]

def single : Edges Bool Unit where
  left := fun _ => false
  right := fun _ => true
  diff := fun _ => by decide
  unique := fun _ _ _ => Subsingleton.elim _ _

abbrev Socket (D : Type) (n : ℕ) := Pins D Unit (Addr n)

def wire (desc : Descriptor m n) (i : Socket D n) : Table (Input D m) :=
  match i with
  | .inl t => mono {Sum.inl t}
  | .inr (.inl _) => pins desc none
  | .inr (.inr j) => pins desc (some j)

variable [Fintype D]

def route (desc : Descriptor m n) (b : Bool) (R : Finset (Input D m)) : Finset (Socket D n) :=
  univ.filter fun i => wire desc i b R

theorem mem_route (desc : Descriptor m n) (b : Bool) (R : Finset (Input D m)) (i : Socket D n) :
    i ∈ route desc b R ↔ wire desc i b R :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

def dataRow (R : Finset (Input D m)) := univ.filter fun t : D => Sum.inl t ∈ R

def edgePart (S : Fin n → Finset D) (desc : Descriptor m n) : Table (Input D m) :=
  fun b R => ∃ x y, reads desc x y b R ∧ edge S {x,y} b (dataRow R)

def decoder (S : Fin n → Finset D) : Table (Socket D n) :=
  selected single (fun i => S i.2) ∅ (fun _ => univ) (fun _ => ∅) (binaryTag n)

theorem decode (S : Fin n → Finset D) (desc : Descriptor m n) :
    edgePart S desc = fun b R => decoder S b (route desc b R) := by
  funext b R
  have data : (univ.filter fun i : D => Sum.inl i ∈ route desc b R) = dataRow R := by
    ext i
    rw [mem_filter,dataRow,mem_filter,mem_route]
    simp [wire,mono]
  have head : matchBits header (univ : Finset Unit) b (route desc b R) ↔ pins desc none b R := by
    simp [matchBits,mem_route,header,wire]
  have left (x : Fin n) : matchBits first (binaryTag n x) b (route desc b R) ↔
      ∀ k, pins desc (some (.inl k)) b R ↔ k ∈ binaryTag n x := by
    simp [matchBits,mem_route,first,wire]
  have right (y : Fin n) : matchBits second (binaryTag n y) b (route desc b R) ↔
      ∀ k, pins desc (some (.inr k)) b R ↔ k ∈ binaryTag n y := by
    simp [matchBits,mem_route,second,wire]
  apply propext
  have read := Clone.lookup single (fun i : Bool × Fin n => S i.2) ∅
    (fun _ => (univ : Finset Unit)) (fun _ => ∅) (binaryTag n) b (route desc b R)
  dsimp only at read
  rw [decoder,read,head]
  simp [edgePart,reads,left,right,edge,Clone.pair,and_assoc]
  rw [← data]
  intro _
  congr!

end Multi.OrderedFamily.Saturation

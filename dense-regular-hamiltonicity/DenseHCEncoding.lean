module

public import DenseHCFactor

@[expose] public section

namespace DenseHC.Factor

/-- `false` selects G; `true` selects the directed factor R. -/
abbrev PairBit (n : ℕ) := Bool × Fin n × Fin n

abbrev MatrixBit (n : ℕ) := Fin n × Fin n

abbrev Position (n : ℕ) (u : Bool) :=
  {p : MatrixBit n // if u then p.1 < p.2 else p.1 ≠ p.2}

variable {n s : ℕ} {α : ℝ} {u : Bool}

def sheet (x : PairBit n → Bool) (b : Bool) := graphOf fun p => x (b,p)

def TwoMatrix (α : ℝ) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : PairBit n → Bool => Supplied α false (sheet x false) (sheet x true))
    (fun x => Hamiltonian (sheet x false)) s

def OneMatrix (α : ℝ) (u : Bool) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : MatrixBit n → Bool => Legal u (graphOf x) ∧ Dense α (graphOf x))
    (fun x => Hamiltonian (graphOf x)) s

/-- Tying the inputs needs no gates, including for the output wire. -/
theorem TwoMatrix.regular (h : TwoMatrix α n s) (u : Bool) : OneMatrix α u n s := by
  obtain ⟨m, hm, f, d, hf⟩ := h
  let p := fun (x : MatrixBit n → Bool) (e : PairBit n) => x e.2
  have rename : ∀ {S : Signal (PairBit n → Bool) → Prop}
      {T : Signal (MatrixBit n → Bool) → Prop} {k : ℕ} {g}, Steps S k g →
      (∀ a, S a → T (a ∘ p)) → Steps T k (g ∘ p) := by
    intro S T k g hd
    induction hd generalizing T with
    | output hg => exact fun hi => Steps.output (hi _ hg)
    | @gate S a b out k op ha hb _ ih =>
      intro hi
      apply Steps.gate op (hi _ ha) (hi _ hb)
      apply ih
      rintro z (hz|rfl)
      · exact Or.inl (hi _ hz)
      · exact Or.inr rfl
  refine ⟨m, hm, f ∘ p, rename d ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    exact ⟨e.2, rfl⟩
  · rintro x ⟨hl, hd⟩
    exact hf (p x) ⟨⟨hl.1, by simp⟩, fun _ _ h' => h', hd⟩

/-- The packed representation uses one bit per ordered nonloop or unordered pair. -/
def address (u : Bool) (i j : Fin n) : Option (Position n u) :=
  match u with
  | false => if h : i ≠ j then some ⟨(i,j), h⟩ else none
  | true => if h : i < j then some ⟨(i,j), h⟩ else
      if g : j < i then some ⟨(j,i), g⟩ else none

def expand (x : Position n u → Bool) (p : MatrixBit n) : Bool :=
  ((address u p.1 p.2).map x).getD false

theorem expand_legal (x : Position n u → Bool) : Legal u (graphOf (expand x)) := by
  constructor
  · intro i
    cases u <;> simp [graphOf, expand, address]
  · intro hu i j
    subst u
    rcases lt_trichotomy i j with h|h|h
    · simp [graphOf, expand, address, h, not_lt.mpr h.le]
    · subst j; exact id
    · simp [graphOf, expand, address, h, not_lt.mpr h.le]

theorem expand_signed (u : Bool) (hn : 2 ≤ n) :
    Signed (expand (n := n) (u := u)) := by
  intro p
  cases e : address u p.1 p.2 with
  | some a => exact ⟨a, id, fun x => by simp [expand, e]⟩
  | none =>
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have lt : i < j := Nat.zero_lt_one
    have valid : if u then i < j else i ≠ j := by cases u <;> first | exact lt | exact lt.ne
    exact ⟨⟨(i,j), valid⟩, fun _ => false, fun x => by simp [expand, e]⟩

def OnePacked (α : ℝ) (u : Bool) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : Position n u → Bool => Dense α (graphOf (expand x)))
    (fun x => Hamiltonian (graphOf (expand x))) s

/-- R remains directed even if G uses one input per unordered edge. -/
abbrev PackedPair (n : ℕ) (u : Bool) := Position n u ⊕ Position n false

def unpack (x : PackedPair n u → Bool) (e : PairBit n) : Bool :=
  if e.1 then expand (x ∘ Sum.inr) e.2 else expand (x ∘ Sum.inl) e.2

def TwoPacked (α : ℝ) (u : Bool) (n s : ℕ) : Prop :=
  PromiseCircuit (fun x : PackedPair n u → Bool =>
    Supplied α u (sheet (unpack x) false) (sheet (unpack x) true))
    (fun x => Hamiltonian (sheet (unpack x) false)) s

theorem OneMatrix.packed (h : OneMatrix α u n s) (hn : 2 ≤ n) :
    OnePacked α u n (s + 1) := by
  obtain ⟨m, hm, f, d, hf⟩ := h
  refine ⟨m + 1, Nat.succ_le_succ hm, _, d.substitute expand id ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    obtain ⟨a, v, hv⟩ := expand_signed u hn e
    exact ⟨_, ⟨a, rfl⟩, v, hv⟩
  · intro x hx
    exact hf _ ⟨expand_legal x, hx⟩

theorem TwoMatrix.packed (h : TwoMatrix α n s) (u : Bool) (hn : 2 ≤ n) :
    TwoPacked α u n (s + 1) := by
  obtain ⟨m, hm, f, d, hf⟩ := h
  refine ⟨m + 1, Nat.succ_le_succ hm, _, d.substitute unpack id ?_, ?_⟩
  · rintro _ ⟨⟨b, e⟩, rfl⟩
    cases b with
    | false =>
      obtain ⟨a, v, hv⟩ := expand_signed u hn e
      exact ⟨_, ⟨Sum.inl a, rfl⟩, v, fun x => hv (x ∘ Sum.inl)⟩
    | true =>
      obtain ⟨a, v, hv⟩ := expand_signed false hn e
      exact ⟨_, ⟨Sum.inr a, rfl⟩, v, fun x => hv (x ∘ Sum.inr)⟩
  · intro x hx
    exact hf _ ⟨⟨hx.1.1, by simp⟩, hx.2⟩

end DenseHC.Factor

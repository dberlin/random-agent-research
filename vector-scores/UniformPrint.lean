module

public import UniformCounter

@[expose] public section

namespace VectorScores.Printer

set_option synthInstance.maxSize 4096

section Port

variable {k m L b w : ℕ} [NeZero b] [NeZero w]

abbrev Wire (k m L b w : ℕ) := (Var k m L ⊕ Gate k m b 8 w) × Bool

/-- Output at one port; `none` is a silent transition. The only scan of a
variable-length tuple is `scan`, with a single partial sum and a position. -/
def send (threshold : ℕ) : (g : Gate k m b 8 w) → (ports g).1 → Option (Wire k m L b w)
  | .inl s => fun (a : Bool) => some (.inl (if a then .mask s else .val s), true)
  | .inr (.inl g) => fun j => some (.inr (gSite (g, j)), true)
  | .inr (.inr (.inl a)) => Sum.elim (fun _ => some (.inr (gGroup a.2.2), true))
      (fun j => some (.inl (.addr a.1 a.2.1 j), a.2.2.val.testBit j))
  | .inr (.inr (.inr (.inl a))) => fun g => some (.inr (gSelAnd (a.1, a.2, g)), true)
  | .inr (.inr (.inr (.inr (.inl a)))) => fun j => some (.inr (gSel (j, a.1)), a.2 j)
  | .inr (.inr (.inr (.inr (.inr (.inl p))))) => fun c =>
      if ((c 0 ^^ c 1) ^^ c 2) then some (.inr (gXorAnd (p, c)), true) else none
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (tag, j, i, t))))))) =>
      Fin.cases (motive := fun _ => Unit ⊕ (Fin b → Fin (2 ^ w)) → Option (Wire k m L b w))
        (Sum.elim (fun _ => if t.val = 0 then
          match tag with
          | false => if h : i.val < m then some (.inr (gXor ⟨i.val, h⟩), true) else none
          | true => if h : i.val < L then some (.inl (.aux ⟨i.val, h⟩), true) else none
          else none) (fun _ => none))
        (fun j' => Sum.elim (fun _ => none) (fun c => if (scan c b).testBit t then
          some (.inr (gMin (tag, j', i, c)), true) else none)) j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))) => fun rt =>
      some (.inr (gBit (a.1, a.2.1.castSucc, chi b a.2.2.1 rt.1, rt.2)),
        (a.2.2.2 rt.1).val.testBit rt.2)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))) =>
      Sum.elim (fun _ => some (.inr (gBit (true, Fin.last 8, 0, 0)), a.1))
        (fun t => some (.inr (gBit (false, Fin.last 8, 0, t)), a.2.val.testBit t))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))))) => fun ac =>
      if ac.1 ^^ decide (ac.2.val ≤ threshold) then some (.inr (gFin ac), true) else none

/-- The port decoder prints exactly the signed fan-in of each gate. -/
theorem send_iff (t : ℕ) (g : Gate k m b 8 w) (x : Wire k m L b w) :
    (∃ p, send t g p = some x) ↔ x ∈ insF k m L t b 8 w g := by
  rcases g with s | g | a | a | a | p | ⟨tag, j, i, z⟩ | a | a | u
  · simp [ports, send, insF, Bool.exists_bool, eq_comm (a := x)]
  · simp [ports, send, insF]
  · simp [ports, send, insF, Sum.exists, eq_comm (a := x)]
  · simp [ports, send, insF]
  · simp [ports, send, insF]
  · simp [ports, send, insF]
  · induction j using Fin.cases with
    | zero =>
      cases tag <;> by_cases hz : z.val = 0 <;>
        simp [ports, send, insF, Sum.exists, leafIns, hz]
      all_goals split <;> simp_all [eq_comm (a := x)]
    | succ j => simp [ports, send, insF, Sum.exists, scan_done]
  · simp [ports, send, insF]
  · simp [ports, send, insF, Sum.exists, eq_comm (a := x)]
  · simp [ports, send, insF]

end Port

/-- A record is either an AND/OR declaration (with the output flag) or a signed
wire. Tags distinguish gate numbers from input numbers. -/
inductive Record where
  | gate (id : ℕ) (isOr output : Bool)
  | wire (id : ℕ) (fromGate : Bool) (source : ℕ) (sign : Bool)
  deriving DecidableEq

/-- A bounded nested counter loop, with write-only output. The list is the external
trace, not a register. Each step reads the current counter only. -/
def loop {A : Type} (c : Counter A) (body : A → List Record) : List Record :=
  (List.finRange c.limit).flatMap fun i => body (c.atIndex i)

private theorem mem_loop {A : Type} (c : Counter A) (body : A → List Record) (r : Record) :
    r ∈ loop c body ↔ ∃ a, r ∈ body a := by
  simp only [loop, List.mem_flatMap, List.mem_finRange, true_and]
  exact (c.covers.exists (p := fun a => r ∈ body a)).symm

section Trace

variable {N : ℕ} {G : Type}

def line (id : G → ℕ) (g : G) (p : (Fin N ⊕ G) × Bool) : Record :=
  match p.1 with
  | .inl i => .wire (id g) false i p.2
  | .inr h => .wire (id g) true (id h) p.2

/-- Extensional decoding convention: exactly the declarations and signed wires,
with a unique numbering of the gates. Levels are topological certificates, not
extra operations. -/
def Describes (tape : List Record) (c : ACircuit (Fin N) G) (out : G) : Prop :=
  ∃ id : G → ℕ, Function.Injective id ∧ ∀ r, r ∈ tape ↔ ∃ g,
    r = .gate (id g) (c.isOr g) (decide (id g = id out)) ∨
      ∃ p ∈ c.ins g, r = line id g p

variable {k m L b w : ℕ} [NeZero b] [NeZero w]

/-- The index of a tuple is its mixed-radix counter value. -/
def index (g : Gate k m b 8 w) : ℕ := ((gates k m b w).rank g).val

/-- Emit one record for each occupied port, using the prescribed consecutive
value/mask/address/auxiliary input order. -/
def trace (t : ℕ) (h : varCount k m L ≤ N) : List Record :=
  loop (gates k m b w) fun g =>
    .gate (index g) (orF k m b 8 w g)
      (decide (index g = index (gOut : Gate k m b 8 w))) ::
    loop (ports g).2 fun p =>
      (send (L := L) t g p).toList.map fun x => line index g
        (Prod.map (Sum.map (fun v => Fin.castLE h (varEquiv _ _ _ v)) id) id x)

theorem describes_trace (t : ℕ) (h : varCount k m L ≤ N) :
    Describes (trace (b := b) (w := w) t h)
      ((circ k m L t b 8 w).map (fun v => Fin.castLE h (varEquiv _ _ _ v))) gOut := by
  refine ⟨index, fun _ _ e => (gates k m b w).rank.injective (Fin.ext e), fun r => ?_⟩
  unfold trace
  rw [mem_loop]
  apply exists_congr
  intro g
  rw [List.mem_cons, mem_loop]
  apply or_congr Iff.rfl
  simp only [List.mem_map, Option.mem_toList, ACircuit.map, Finset.exists_mem_image, circ_ins]
  constructor
  · rintro ⟨p, x, hx, rfl⟩
    exact ⟨x, (send_iff t g x).mp ⟨p, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := (send_iff t g x).mpr hx
    exact ⟨p, x, hp, rfl⟩

end Trace

end VectorScores.Printer

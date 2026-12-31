module

public import CertifiedRecords

@[expose] public section
namespace ThresholdCounting.Certified.Records
open ProductPanel Counted

variable {T V : Type}

/-- Scan parallel lists for one cell. End of either list before a hit
is reported as absence, not silently mapped to a symbol. -/
def locate [DecidableEq T] (i : T) : List T → List V → Counted (Option V)
  | j :: js, v :: vs => do
    tick 3
    if i = j then pure (some v) else locate i js vs
  | _, _ => do tick 1; pure none

lemma locate_hit [DecidableEq T] (i : T) (l : List T) (f : T → V) (hi : i ∈ l) :
    (locate i l (l.map f)).val = some (f i) ∧ (locate i l (l.map f)).cost ≤ 3*l.length := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [List.map_cons,locate,List.length_cons]
    by_cases e : i = j
    · subst i
      simp only [bind_val,bind_cost,tick_cost,ite_true,pure_cost,pure_val]
      exact ⟨True.intro,by omega⟩
    have h := ih (by simpa [e] using hi)
    simp only [bind_val,bind_cost,tick_cost,ite_eq_right e,h.1]
    exact ⟨True.intro,by omega⟩

/-- A set bit identifies the corresponding symbol in the supplied
alphabet order. Only bits and list cells are inspected. -/
def unhot : List T → List Bool → Counted (Option T)
  | x :: xs, b :: bs => do
    tick 3
    if b then pure (some x) else unhot xs bs
  | _, _ => do tick 1; pure none

lemma unhot_hit [DecidableEq T] (x : T) (l : List T) (hx : x ∈ l) :
    let tape := l.map fun y => decide (x = y)
    (unhot l tape).val = some x ∧ (unhot l tape).cost ≤ 3*l.length := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    dsimp only
    rw [List.map_cons,unhot,List.length_cons]
    by_cases e : x = y
    · subst y
      simp only [bind_val,bind_cost,tick_cost,decide_true,ite_true,pure_cost,pure_val]
      exact ⟨True.intro,by omega⟩
    have h := ih (by simpa [e] using hx)
    simp only [bind_val,bind_cost,tick_cost,decide_eq_true_eq,ite_eq_right e,h.1]
    exact ⟨True.intro,by omega⟩

variable {I K : Type} {A : I → Type} [DecidableEq I] [DecidableEq K]
    (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)

def readSymbol (p : Packet) (i : I) : Counted (Option (A i)) := do
  let cell ← locate i io.items p
  match cell with
  | none => pure none
  | some tape => unhot (letters i).items tape

def readAnswer (r : Row) (k : K) := locate k ko.items r.2

variable [∀ i, DecidableEq (A i)]

lemma read_word (x : Word A) (i : I) :
    let c := readSymbol letters io (word letters io x) i
    c.val = some (x i) ∧ c.cost ≤ 3*io.items.length + 3*(letters i).items.length := by
  have hit := locate_hit i io.items (fun j => (Literal.oneHot letters).code j (x j)) (io.all i)
  have h := unhot_hit (x i) (letters i).items ((letters i).all (x i))
  simp only [readSymbol,word,bind_val,bind_cost,hit.1]
  exact ⟨h.1,Nat.add_le_add hit.2 h.2⟩

omit [DecidableEq I] in
lemma read_answer (x : Word A) (a : K → Bool) (k : K) :
    let c := readAnswer ko (row letters io ko (x,a)) k
    c.val = some (a k) ∧ c.cost ≤ 3*ko.items.length :=
  locate_hit k ko.items a (ko.all k)

/-- Recover all symbols as a dependent function by querying the record.
No Cartesian product or inverse supplied by choice is used. -/
def unpack (r : Row) :=
  (fun i => (readSymbol letters io r.1 i).val, fun k => (readAnswer ko r k).val)

lemma unpack_row (z : Word A × (K → Bool)) : unpack letters io ko (row letters io ko z) =
    (fun i => some (z.1 i),fun k => some (z.2 k)) :=
  Prod.ext (funext fun i => (read_word letters io z.1 i).1)
    (funext fun k => (read_answer letters io ko z.1 z.2 k).1)

def decodingCost (r : Row) := (io.items.map fun i => (readSymbol letters io r.1 i).cost).sum +
  (ko.items.map fun k => (readAnswer ko r k).cost).sum

lemma decoding_bound {L : ℕ} (hv : io.items.length ≤ L) (ha : ∀ i, (letters i).items.length ≤ L)
    (hk : ko.items.length ≤ L) (z : Word A × (K → Bool)) :
    decodingCost letters io ko (row letters io ko z) ≤ 9*L^2 := by
  have x := List.sum_map_le_mul io.items
    (fun i => (readSymbol letters io (word letters io z.1) i).cost)
    (fun i _ => ((read_word letters io z.1 i).2).trans (show 3*io.items.length +
      3*(letters i).items.length ≤ 6*L by have := ha i; omega))
  have y := List.sum_map_le_mul ko.items
    (fun k => (readAnswer ko (row letters io ko z) k).cost)
    (fun k _ => (read_answer letters io ko z.1 z.2 k).2)
  refine (Nat.add_le_add x y).trans ?_
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ hv)
    (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ hk))).trans_eq (by ring)

end ThresholdCounting.Certified.Records

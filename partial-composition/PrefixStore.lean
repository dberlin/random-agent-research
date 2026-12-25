module
public import PrefixRank
public import LinearPreprocess

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank
variable {M n j : ℕ} (z : Fin M) (step : ℕ → Fin M → Fin M)

/-- Each new vector reads the preceding vector twice per label. Earlier
    rows are retained for rank selection, not regenerated on demand. -/
def rows : (n : ℕ) → Vector (Vector ℕ M) (n+1)
  | 0 => #v[Vector.ofFn fun s => if z = s then 1 else 0]
  | j+1 =>
    let prev := rows j
    let last := prev[j]
    prev.push (Vector.ofFn fun s => last[s.val] + last[(step j s).val])

def entry (j : ℕ) (s : Fin M) : ℕ := (rows z step j)[j][s.val]

theorem entry_counts : Counts z step (entry z step) := by
  constructor
  · intro s
    change (Vector.ofFn fun t : Fin M => if z = t then 1 else 0)[s.val] = _
    rw [Vector.getElem_ofFn]
  · intro i s; simp only [entry, rows, Vector.getElem_push_eq, Vector.getElem_ofFn, Fin.eta]

theorem entry_bound (j : ℕ) (s : Fin M) : entry z step j s ≤ 2^j := by
  induction j generalizing s with
  | zero => rw [(entry_counts z step).1]; split <;> simp
  | succ j ih =>
    rw [(entry_counts z step).2, pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

def fetch (v : Vector (Vector ℕ M) (n+1)) (j : ℕ) (s : Fin M) : ℕ :=
  if h : j < n+1 then v[j][s.val] else 0

theorem fetch_eq (h : j ≤ n) (s : Fin M) :
    fetch (rows z step n) j s = entry z step j s := by
  rw [fetch, dite_eq_left (Nat.lt_succ_of_le h)]
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => rw [rows, Vector.getElem_push_lt (by omega : j < n+1)]; exact ih

/-- A rank query uses only the table supplied to it. -/
theorem select_fetch (h : j ≤ n) (s : Fin M) (r : ℕ) :
    select step (fetch (rows z step n)) j s r = select step (entry z step) j s r := by
  induction j generalizing s r with
  | zero => rfl
  | succ j ih =>
    have hj := Nat.le_of_succ_le h
    rw [select, select, fetch_eq z step hj]
    split
    · exact ih hj _ _
    · exact congrArg (2^j + ·) (ih hj _ _)

/-- All stored counts, including the terminal row, fit in `n+1` bits. -/
theorem rows_bound (i : Fin (n+1)) (s : Fin M) :
    (rows z step n)[i.val][s.val] < 2^(n+1) := by
  have e := fetch_eq z step (Nat.le_of_lt_succ i.isLt) s
  rw [fetch, dite_eq_left i.isLt] at e
  exact e.trans_lt ((entry_bound _ _ _ _).trans_lt (Nat.pow_lt_pow_right (by decide) i.isLt))

theorem row_budget {N : ℕ} (large : 16 ≤ depth N) :
    (groups N+1) * 2^labels N ≤ 2*N^10 ∧ (groups N)^2 ≤ N^2 := by
  have g : groups N ≤ N :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have big := base_size large
  refine ⟨(Nat.mul_le_mul (by omega : groups N+1 ≤ 2*N) (candidate_bound large)).trans_eq ?_,
    Nat.pow_le_pow_left g 2⟩
  ring

#check entry_counts
#print axioms entry_counts
#check fetch_eq
#print axioms fetch_eq
#check select_fetch
#print axioms select_fetch
#check rows_bound
#print axioms rows_bound
#check row_budget
#print axioms row_budget
end PartialComposition.Secret.Linear.PrefixRank

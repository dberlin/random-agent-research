module

public import BinaryProduct
public import RowComparisons

@[expose] public section
namespace LeakyCovers.BinaryRow
open FieldMenu RawHistories BinaryRemainder

/-! The counter counts XORs and tests of data bits, not list operations, radix
arithmetic, indexing or control flow on the results of tests. The executable
loops take only words and indices. The field and its encoding enter the proofs. -/

variable {q h L d n : ℕ}

def horner (bs x : List Bool) : (k : ℕ) → Coeff (List Bool) k → List Bool × ℕ
  | 0, c => (c 0, 0)
  | k+1, c =>
    let r := horner bs x k (fun i => c i.succ)
    let p := BinaryProduct.mul bs r.1 x
    let a := BinaryProduct.add (c 0) p.1
    (a.1, r.2 + p.2 + a.2)

/-- One XOR and one test per visited pair of bits, stopping at the first mismatch. -/
def same : List Bool → List Bool → Bool × ℕ
  | [], [] => (true, 0)
  | [], _ :: _ | _ :: _, [] => (false, 0)
  | x :: xs, y :: ys =>
    if x ^^ y then (false, 2) else let t := same xs ys; (t.1, t.2 + 2)

def fresh (x : List Bool) : List (List Bool) → Bool × ℕ
  | [] => (true, 0)
  | y :: ys =>
    let p := same x y
    if p.1 then (false, p.2) else let t := fresh x ys; (t.1, t.2 + p.2)

section Execution
variable (bs : List Bool) (nodes : Fin q → List Bool)

def scan (c : Coeff (List Bool) h) : List (Fin q) → List (List Bool) → Bool × ℕ
  | [], _ => (true, 0)
  | i :: is, seen =>
    let v := horner bs (nodes i) h c
    let p := fresh v.1 seen
    let t := if p.1 then scan c is (v.1 :: seen) else (false, 0)
    (t.1, t.2 + v.2 + p.2)

def checkRow (c : Coeff (List Bool) h) : Bool × ℕ :=
  if q ≤ 1 then (true, 0) else scan bs nodes c (List.finRange q) []

/-- The failed row, if any, is included in the running cost. -/
def history (w : Raw (List Bool) h L) : List (Fin L) → ℕ → Bool × ℕ
  | [], b => (true, b)
  | i :: is, b =>
    let r := checkRow bs nodes (w i)
    if r.1 then history w is (b + r.2) else (false, b + r.2)

def collect : List (Raw (List Bool) h L) → List (Raw (List Bool) h L) → ℕ →
    List (Raw (List Bool) h L) × ℕ
  | [], acc, b => (acc.reverse, b)
  | w :: ws, acc, b =>
    let t := history bs nodes w (List.finRange L) b
    collect ws (if t.1 then w :: acc else acc) t.2

/-- The two radix counters of `HistoryFilter.decode`, with a word table in
place of the field unranking map. -/
def candidates (table : Fin n → List Bool) (h L : ℕ) : List (Raw (List Bool) h L) :=
  List.ofFn fun k : Fin ((n^(h+1))^L) => fun i j =>
    table (finFunctionFinEquiv.symm (finFunctionFinEquiv.symm k i) j)

def generate (table : Fin n → List Bool) (h L : ℕ) :=
  collect bs nodes (candidates table h L) [] 0

end Execution

abbrev Bits (d : ℕ) := {xs : List Bool // xs.length = d}

/-- Reverse the digit indices for most-significant-bit-first inputs. -/
def alphabet (d : ℕ) : Fin (2^d) ≃ Bits d :=
  finFunctionFinEquiv.symm.trans <| (Equiv.arrowCongr Fin.revPerm finTwoEquiv).trans
    (Equiv.vectorEquivFin Bool d).symm

/-- Search once, dropping the monic lead, then visit every coefficient array. -/
def run (d : ℕ) (nodes : Fin q → List Bool) (h L : ℕ) :
    Option (List (Raw (List Bool) h L)) × ℕ :=
  let s := findBits d
  match s.1 with
  | some (_ :: bs) =>
    let t := generate bs nodes (fun i => (alphabet d i).val) h L
    (some t.1, s.2 + t.2)
  | _ => (none, s.2)

example : checkRow [true, true] (fun i : Fin 3 => [decide (i.val = 2), decide (i.val = 1)])
    (h := 0) (fun _ => [false,true]) = (false, 4) := by decide
example : checkRow [false] (fun i : Fin 2 => [decide (i.val = 1)])
    (h := 1) (fun i => [decide (i.val = 1)]) = (true, 9) := by decide
example : checkRow [false] (fun _ : Fin 1 => [true]) (h := 2)
    (fun _ => [true]) = (true, 0) := by decide
example : same [false,true,true] [false,false,true] = (false, 4) := by decide

/-- Charge each operation actually reached, not the unvisited suffix. -/
def fee (d adds muls comparisons : ℕ) :=
  adds * d + muls * (2 * (d * (d+1))) + comparisons * (d*2)

def rowBound (d q h : ℕ) := if q ≤ 1 then 0 else fee d (q*h) (q*h) (q.choose 2)

theorem same_spec (xs ys : List Bool) :
    ((same xs ys).1 = true ↔ xs = ys) ∧ (same xs ys).2 ≤ xs.length * 2 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [same]
  | cons x xs ih =>
    cases ys with
    | nil => simp [same]
    | cons y ys =>
      cases x <;> cases y <;> simp [same, (ih ys).1, (ih ys).2, Nat.succ_mul]

variable {J : Type*} [Field J]

/-- A single representation for all nodes, rows and histories at this width. -/
structure Codec (J : Type*) [Field J] (d : ℕ) where
  bs : List Bool
  enc : J ≃ Bits d
  found : (findBits d).1 = some (true :: bs)
  add : ∀ a b, BinaryProduct.add (enc a).val (enc b).val = ((enc (a+b)).val, d)
  mul : ∀ a b, let t := BinaryProduct.mul bs (enc a).val (enc b).val
               t.1 = (enc (a*b)).val ∧ t.2 ≤ 2 * (d * (d+1))

theorem codec_nonempty [Algebra (ZMod 2) J] [Fintype J] (hd : 0 < d)
    (size : Fintype.card J = 2^d) : Nonempty (Codec J d) := by
  obtain ⟨f, found, _, _, _, enc, _, _, arith⟩ := BinaryProduct.field_spec hd J size
  exact ⟨⟨tailBits f, enc, found, fun a b => (arith a b).1,
    fun a b => ⟨(arith a b).2.1, (arith a b).2.2.1⟩⟩⟩

variable (m : Codec J d)

def Codec.word (m : Codec J d) (x : J) := (m.enc x).val

def Codec.encode (m : Codec J d) (w : Raw J h L) : Raw (List Bool) h L :=
  fun i => m.word ∘ w i

theorem horner_spec (x : J) (c : Coeff J h) :
    let t := horner m.bs (m.word x) h (m.word ∘ c)
    let a := RowComparisons.horner x h c
    t.1 = m.word a.1 ∧ t.2 ≤ fee d a.2 a.2 0 := by
  induction h with
  | zero => simp [horner, RowComparisons.horner, fee]
  | succ k ih =>
    let u := RowComparisons.horner x k (fun i => c i.succ)
    obtain ⟨he, hc⟩ := ih (fun i => c i.succ)
    obtain ⟨hp, ht⟩ := m.mul u.1 x
    have ha := m.add (c 0) (u.1*x)
    simp only [horner, RowComparisons.horner, Function.comp_def, Codec.word, fee,
      Nat.succ_mul, u] at he hc hp ht ha ⊢
    rw [he, hp, ha]
    exact ⟨rfl, by omega⟩

variable [DecidableEq J]

theorem fresh_spec (x : J) (ys : List J) :
    let t := fresh (m.word x) (ys.map m.word)
    let a := RowComparisons.fresh x ys
    t.1 = a.1 ∧ t.2 ≤ a.2 * (d*2) := by
  induction ys with
  | nil => simp [fresh, RowComparisons.fresh]
  | cons y ys ih =>
    obtain ⟨he, hc⟩ := same_spec (m.word x) (m.word y)
    rw [show (m.word x).length = d from (m.enc x).property] at hc
    have eq : (same (m.word x) (m.word y)).1 = true ↔ x = y :=
      he.trans ⟨fun h => m.enc.injective (Subtype.ext h), congrArg m.word⟩
    simp only [List.map_cons, fresh, RowComparisons.fresh, eq]
    split
    · exact ⟨rfl, by simpa only [one_mul] using hc⟩
    · rw [Nat.succ_mul]; exact ⟨ih.1, Nat.add_le_add ih.2 hc⟩

variable (nodes : Fin q ↪ J) (c : Coeff J h)

theorem scan_spec (is : List (Fin q)) (seen : List J) :
    let t := scan m.bs (m.word ∘ nodes) (m.word ∘ c) is (seen.map m.word)
    let a := RowComparisons.scan nodes c is seen
    t.1 = a.ok ∧ t.2 ≤ fee d a.adds a.muls a.comparisons := by
  induction is generalizing seen with
  | nil => simp [scan, RowComparisons.scan, fee]
  | cons i is ih =>
    let v := RowComparisons.horner (nodes i) h c
    obtain ⟨he, hc⟩ := horner_spec m (nodes i) c
    obtain ⟨hp, ht⟩ := fresh_spec m v.1 seen
    have rest := ih (v.1 :: seen)
    simp only [v, List.map_cons, fee] at hp ht hc rest
    simp only [scan, RowComparisons.scan, Function.comp_apply, he, hp, fee, Nat.add_mul]
    split
    · exact ⟨rest.1, by have := rest.2; omega⟩
    · exact ⟨rfl, by simp only [zero_mul]; omega⟩

theorem checkRow_spec :
    let t := checkRow m.bs (m.word ∘ nodes) (m.word ∘ c)
    let a := RowComparisons.checkRow nodes c
    t.1 = a.ok ∧ t.2 ≤ fee d a.adds a.muls a.comparisons := by
  simp only [checkRow, RowComparisons.checkRow]
  split
  · exact ⟨rfl, Nat.zero_le _⟩
  · exact scan_spec m nodes c (List.finRange q) []

private theorem bound (a b k r : ℕ) (ha : a ≤ r * q * h) (hb : b ≤ r * q * h)
    (hk : k ≤ r * q.choose 2) (hz : q ≤ 1 → a = 0 ∧ b = 0) :
    fee d a b k ≤ r * rowBound d q h := by
  unfold rowBound
  split
  next hq =>
    rw [Nat.choose_eq_zero_of_lt (by omega : q < 2), Nat.mul_zero] at hk
    simp [fee, (hz hq).1, (hz hq).2, Nat.eq_zero_of_le_zero hk]
  next =>
    unfold fee
    simp only [Nat.mul_add r, ← Nat.mul_assoc r]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
      (Nat.mul_le_mul_right _ hb)) (Nat.mul_le_mul_right _ hk)

theorem row_spec :
    let t := checkRow m.bs (m.word ∘ nodes) (m.word ∘ c)
    t.1 = HistoryFilter.row nodes c ∧ t.2 ≤ rowBound d q h := by
  obtain ⟨ok, cost⟩ := checkRow_spec m nodes c
  obtain ⟨pass, he, ha, hb, hk, hz⟩ := RowComparisons.checkRow_spec nodes c
  refine ⟨ok.trans pass, cost.trans ?_⟩
  rw [ha, hb]
  have le := Nat.mul_le_mul_right h he
  simpa only [one_mul] using bound (d := d) (q := q) (h := h) _ _ _ 1
    (by simpa only [one_mul] using le) (by simpa only [one_mul] using le)
    (by simpa only [one_mul] using hk) (fun e => by simp [hz e])

/-- The abstract counter is a budget for the binary counter at every point
in the history, including immediately after a rejected row. -/
def budget (d : ℕ) (s : RowComparisons.Work) := fee d s.adds s.muls s.comparisons

theorem history_spec (w : Raw J h L) (is : List (Fin L)) (s : RowComparisons.Work)
    (b : ℕ) (hb : b ≤ budget d s) :
    let t := history m.bs (m.word ∘ nodes) (m.encode w) is b
    let a := RowComparisons.history nodes w is s
    t.1 = a.1 ∧ t.2 ≤ budget d a.2 := by
  induction is generalizing s b with
  | nil => exact ⟨rfl, hb⟩
  | cons i is ih =>
    obtain ⟨ok, cost⟩ := checkRow_spec m nodes (w i)
    have charged : b + (checkRow m.bs (m.word ∘ nodes) (m.word ∘ w i)).2 ≤
        budget d (s.charge (RowComparisons.checkRow nodes (w i))) := by
      simp only [budget, RowComparisons.Work.charge, fee, Nat.add_mul] at hb cost ⊢
      omega
    simp only [history, RowComparisons.history, Codec.encode, ok]
    split
    · exact ih _ _ charged
    · exact ⟨rfl, charged⟩

theorem collect_spec (ws acc : List (Raw J h L)) (s : RowComparisons.Work)
    (b : ℕ) (hb : b ≤ budget d s) :
    let t := collect m.bs (m.word ∘ nodes) (ws.map m.encode) (acc.map m.encode) b
    let a := RowComparisons.collect nodes ws acc s
    t.1 = a.1.map m.encode ∧ t.2 ≤ budget d a.2 := by
  induction ws generalizing acc s b with
  | nil => exact ⟨List.map_reverse.symm, hb⟩
  | cons w ws ih =>
    obtain ⟨ok, cost⟩ := history_spec m nodes w (List.finRange L) s b hb
    simp only [List.map_cons, collect, RowComparisons.collect, ok]
    split
    · exact ih (w :: acc) _ _ cost
    · exact ih acc _ _ cost

variable [Fintype J]

omit [DecidableEq J] in
/-- Any prescribed ranking is supported by supplying the words in rank order. -/
theorem candidates_spec (rank : J ≃ Fin (Fintype.card J)) (h L : ℕ) :
    candidates (m.word ∘ rank.symm) h L =
      (HistoryFilter.candidates rank h L).map m.encode := by
  rw [candidates, HistoryFilter.candidates, List.map_ofFn]
  rfl

theorem budget_le (s : RowComparisons.Work) (hs : s.Valid q h) :
    budget d s ≤ s.rows * rowBound d q h := by
  obtain ⟨he, ha, hb, hc, hz⟩ := hs
  unfold budget
  rw [ha, hb]
  have le := Nat.mul_le_mul_right h he
  exact bound _ _ _ _ le le hc (fun e => by simp [hz e])

/-- Exact ordered output, with a first bound in terms of only the operations
reached before short-circuiting and a second in terms of visited rows. -/
theorem generate_spec (rank : J ≃ Fin (Fintype.card J)) (h L : ℕ) :
    let t := generate m.bs (m.word ∘ nodes) (m.word ∘ rank.symm) h L
    let a := RowComparisons.generate nodes rank h L
    t.1 = a.1.map m.encode ∧ t.2 ≤ budget d a.2 ∧
      budget d a.2 ≤ a.2.rows * rowBound d q h ∧
      a.2.rows ≤ Fintype.card J ^ ((h+1)*L) * L := by
  obtain ⟨_, _, rows, valid⟩ := RowComparisons.generate_spec nodes rank h L
  obtain ⟨ok, cost⟩ := collect_spec m nodes (HistoryFilter.candidates rank h L) []
    ⟨0, 0, 0, 0, 0⟩ 0 (Nat.zero_le _)
  simp only [generate, candidates_spec]
  exact ⟨ok, cost, budget_le _ valid, rows⟩

/-- Order the field by the binary alphabet. The cast only transports the
cardinality proof, and is absent from the binary enumeration itself. -/
def Codec.rank (m : Codec J d) (size : Fintype.card J = 2^d) : J ≃ Fin (Fintype.card J) :=
  m.enc.trans ((alphabet d).symm.trans (finCongr size.symm))

omit [DecidableEq J] in
private theorem reindex (table : Fin n ≃ Bits d) (size : Fintype.card J = n) (h L : ℕ) :
    let rank := m.enc.trans (table.symm.trans (finCongr size.symm))
    candidates (fun i => (table i).val) h L = candidates (m.word ∘ rank.symm) h L := by
  subst n
  have eq : (fun i => (table i).val) =
      m.word ∘ (m.enc.trans (table.symm.trans (finCongr rfl))).symm := by
    funext i
    change (table i).val = (m.enc (m.enc.symm (table i))).val
    rw [Equiv.apply_symm_apply]
  rw [eq]

/-- End-to-end chronological filtering, including one modulus search. The same
encoding and rank work for all row lengths, degree bounds and history lengths. -/
theorem run_spec [Algebra (ZMod 2) J] (hd : 0 < d) (size : Fintype.card J = 2^d) :
    ∃ m : Codec J d, ∀ {q : ℕ} (nodes : Fin q ↪ J) (h L : ℕ),
      let t := run d (m.word ∘ nodes) h L
      let a := HistoryFilter.generate nodes (m.rank size) h L
      t.1 = some (a.kept.map m.encode) ∧
      t.2 ≤ 2 ^ d * (2 ^ (d/2+1) - 2) * ((d+1) + (d+1)*(d/2)) +
        a.rows * rowBound d q h ∧
      a.rows ≤ (2^d) ^ ((h+1)*L) * L := by
  obtain ⟨m⟩ := codec_nonempty hd size
  refine ⟨m, ?_⟩
  intro q nodes h L
  have order : candidates (fun i => (alphabet d i).val) h L =
      candidates (m.word ∘ (m.rank size).symm) h L := reindex m (alphabet d) size h L
  obtain ⟨ok, cost, bill, rows⟩ := generate_spec m nodes (m.rank size) h L
  obtain ⟨kept, count, _, _⟩ := RowComparisons.generate_spec nodes (m.rank size) h L
  rw [kept] at ok
  rw [count] at bill rows
  simp only [run, m.found, generate, order]
  exact ⟨congrArg some ok, Nat.add_le_add (find_spec hd).2 (cost.trans bill),
    by simpa only [size] using rows⟩

/-- Use the first `q` binary words as evaluation nodes. No field-valued
input or encoding table is supplied to the executable filter. -/
def canonical (hq : q ≤ 2^d) (h L : ℕ) :=
  run d (fun i : Fin q => (alphabet d (Fin.castLE hq i)).val) h L

/-- A single codec, node injection and ordering work at all degree and
history lengths. Only the correctness statement mentions the abstract field. -/
theorem canonical_spec [Algebra (ZMod 2) J] (hd : 0 < d) (size : Fintype.card J = 2^d)
    (hq : q ≤ 2^d) :
    ∃ (m : Codec J d) (nodes : Fin q ↪ J), ∀ h L : ℕ,
      let a := HistoryFilter.generate nodes (m.rank size) h L
      let t := canonical hq h L
      t.1 = some (a.kept.map m.encode) ∧
      t.2 ≤ 2 ^ d * (2 ^ (d/2+1) - 2) * ((d+1) + (d+1)*(d/2)) +
        a.rows * rowBound d q h ∧
      a.rows ≤ (2^d) ^ ((h+1)*L) * L := by
  obtain ⟨m, spec⟩ := run_spec hd size
  let nodes : Fin q ↪ J :=
    ⟨fun i => m.enc.symm (alphabet d (Fin.castLE hq i)), by
      intro i j eq
      have he := (alphabet d).injective (m.enc.symm.injective eq)
      have hv := congrArg Fin.val he
      exact Fin.ext hv⟩
  have he : m.word ∘ nodes = fun i : Fin q => (alphabet d (Fin.castLE hq i)).val := by
    funext i
    change (m.enc (m.enc.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  refine ⟨m, nodes, ?_⟩
  intro h L
  have ht := spec nodes h L
  rw [he] at ht
  exact ht

end LeakyCovers.BinaryRow

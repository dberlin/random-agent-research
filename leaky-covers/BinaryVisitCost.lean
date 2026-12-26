module

public import BinaryRadix

@[expose] public section
namespace LeakyCovers.BinaryVisitCost
open FieldMenu RawHistories BinaryRow BinaryRadix
open RowComparisons (Result Work)

/-! Proof-only accounting for the binary filter. `Run` follows the two recursive
calls of `walk`, and its leaves follow `history`, `scan`, `horner` and `fresh`.
A coefficient is read afresh on each demand, including the constant case of
Horner. No charge here is for materializing the surviving views, or for using
those views after the filter returns. -/

variable {d h L q : ℕ}

structure Reads where
  requests : ℕ
  cells : ℕ
  copies : ℕ

def Reads.zero : Reads := ⟨0, 0, 0⟩

def Reads.add (u v : Reads) : Reads :=
  ⟨u.requests + v.requests, u.cells + v.cells, u.copies + v.copies⟩

def Reads.Fits (u : Reads) (d w n : ℕ) : Prop :=
  u.requests = n ∧ u.cells ≤ n*w ∧ u.copies = n*d

private theorem noReads (d w : ℕ) : Reads.zero.Fits d w 0 := by
  simp [Reads.Fits, Reads.zero]

private theorem combine {u v : Reads} {w a b : ℕ}
    (hu : u.Fits d w a) (hv : v.Fits d w b) : (u.add v).Fits d w (a+b) := by
  simp only [Reads.Fits, Reads.add, Nat.add_mul]
  exact ⟨congrArg₂ (· + ·) hu.1 hv.1, Nat.add_le_add hu.2.1 hv.2.1,
    congrArg₂ (· + ·) hu.2.2 hv.2.2⟩

/-- The `Read` derivation charges the skipped prefix as well as the copied word. -/
def Fetch (d : ℕ) (xs : List Bool) (i : Fin L) (j : Fin (h+1))
    (word : List Bool) (b : Reads) : Prop :=
  b.requests = 1 ∧ Read xs (offset d i j) d [] word b.cells b.copies

/-- The column map tracks the successive tails of the coefficient function.
The two final indices count multiply/add pairs and list access, separately. -/
inductive Eval (d : ℕ) (xs bs x : List Bool) (i : Fin L) :
    (k : ℕ) → (Fin (k+1) → Fin (h+1)) → List Bool × ℕ → ℕ → Reads → Prop where
  | constant {js word b} : Fetch d xs i (js 0) word b →
      Eval d xs bs x i 0 js (word, 0) 0 b
  | step {k js t a b word u} :
      Eval d xs bs x i k (fun r => js r.succ) t a b → Fetch d xs i (js 0) word u →
      Eval d xs bs x i (k+1) js
        (let p := BinaryProduct.mul bs t.1 x
         let z := BinaryProduct.add word p.1
         (z.1, t.2 + p.2 + z.2)) (a+1) (b.add u)

/-- One comparison for each `same` call, including a terminating match. -/
inductive Probe (x : List Bool) : List (List Bool) → Bool → ℕ → Prop where
  | nil : Probe x [] true 0
  | hit {y ys} : (same x y).1 = true → Probe x (y :: ys) false 1
  | miss {y ys ok n} : (same x y).1 ≠ true → Probe x ys ok n →
      Probe x (y :: ys) ok (n+1)

section Trace
variable (d h : ℕ) (bs : List Bool) (sites : Fin q → List Bool) (xs : List Bool)

inductive Scan (i : Fin L) : List (Fin q) → List (List Bool) → Result → Reads → Prop where
  | nil (seen) : Scan i [] seen ⟨true, 0, 0, 0, 0⟩ Reads.zero
  | stop {j js seen v a u n} : Eval (h := h) d xs bs (sites j) i h id v a u →
      Probe v.1 seen false n → Scan i (j :: js) seen ⟨false, 1, a, a, n⟩ u
  | next {j js seen v a u n t b} : Eval (h := h) d xs bs (sites j) i h id v a u →
      Probe v.1 seen true n → Scan i js (v.1 :: seen) t b →
      Scan i (j :: js) seen
        ⟨t.ok, t.evaluations + 1, t.adds + a, t.muls + a, t.comparisons + n⟩ (b.add u)

def Check (i : Fin L) (t : Result) (b : Reads) : Prop :=
  if q ≤ 1 then t = ⟨true, 0, 0, 0, 0⟩ ∧ b = Reads.zero
  else Scan d h bs sites xs i (List.finRange q) [] t b

/-- Both branches charge the current row. Only a passing row has a continuation. -/
inductive History : List (Fin L) → Work → Work → Reads → Prop where
  | nil (s) : History [] s s Reads.zero
  | reject {i is s t b} : Check d h bs sites xs i t b →
      (checkRow bs sites (decode d h L xs i)).1 ≠ true →
      History (i :: is) s (s.charge t) b
  | pass {i is s t b z u} : Check d h bs sites xs i t b →
      (checkRow bs sites (decode d h L xs i)).1 = true →
      History is (s.charge t) z u → History (i :: is) s z (b.add u)

/-- The real binary accumulator is threaded in parallel with the proof counters.
The second child inherits all charges, whether or not the first kept anything. -/
inductive Run : ℕ → List Bool → State h L → Work → State h L → Work → Reads → Prop where
  | leaf {ys s a z b} : History d h bs sites ys (List.finRange L) a z b →
      Run 0 ys s a (visit bs sites s (decode d h L ys)) z b
  | branch {k ys s a t c v z b u} : Run k (false :: ys) s a t c b →
      Run k (true :: ys) t c v z u → Run (k+1) ys s a v z (b.add u)
end Trace

/- Erasing the charges gives the branch decisions of the binary program,
independently of any field interpretation. -/
private theorem read_value {xs acc word : List Bool} {k r c : ℕ}
    (t : Read xs k d acc word r c) : readWord xs k d acc = word := by
  induction t with
  | done xs acc => cases xs <;> rfl
  | skip _ _ ih | copy _ _ ih => exact ih

theorem Eval.value_eq {xs bs x : List Bool} {i : Fin L} {k a : ℕ}
    {js : Fin (k+1) → Fin (h+1)} {v b} (e : Eval d xs bs x i k js v a b) :
    horner bs x k (decode d h L xs i ∘ js) = v := by
  induction e with
  | constant read =>
    rw [horner, Function.comp_apply, decode, read_value read.2]
  | step _ read ih =>
    simp only [horner, Function.comp_def] at ih ⊢
    rw [ih, decode, read_value read.2]

theorem Probe.ok_eq {x ys ok n} (p : Probe x ys ok n) : (fresh x ys).1 = ok := by
  induction p with
  | nil => rfl
  | hit e => simp only [fresh, e, ite_true]
  | miss e _ ih => simp only [fresh, ite_eq_right e, ih]

theorem Scan.ok_eq {bs : List Bool} {sites : Fin q → List Bool} {xs : List Bool}
    {i : Fin L} {js seen t b} (s : Scan d h bs sites xs i js seen t b) :
    (scan bs sites (decode d h L xs i) js seen).1 = t.ok := by
  induction s with
  | nil => rfl
  | stop eval p =>
    have eq := eval.value_eq
    rw [Function.comp_id] at eq
    simp only [scan, eq, p.ok_eq, Bool.false_eq_true, ↓reduceIte]
  | next eval p _ ih =>
    have eq := eval.value_eq
    rw [Function.comp_id] at eq
    simp only [scan, eq, p.ok_eq, ite_true, ih]

theorem Check.ok_eq {bs : List Bool} {sites : Fin q → List Bool} {xs : List Bool}
    {i : Fin L} {t b} (c : Check d h bs sites xs i t b) :
    (checkRow bs sites (decode d h L xs i)).1 = t.ok := by
  unfold Check at c
  unfold checkRow
  split
  next e => rw [ite_eq_left e] at c; rw [c.1]
  next e => rw [ite_eq_right e] at c; exact c.ok_eq

private theorem fetch_spec (xs : List Bool) (len : xs.length = width d h L)
    (i : Fin L) (j : Fin (h+1)) :
    ∃ b, Fetch d xs i j (decode d h L xs i j) b ∧ b.Fits d (width d h L) 1 := by
  obtain ⟨read, bound⟩ := decode_cost xs len i j
  refine ⟨⟨1, offset d i j + d, d⟩, ⟨rfl, read⟩, rfl, ?_, ?_⟩
  · simpa only [one_mul] using bound
  · exact (one_mul _).symm

theorem eval_spec (xs : List Bool) (len : xs.length = width d h L) (bs x : List Bool)
    (i : Fin L) (k : ℕ) (js : Fin (k+1) → Fin (h+1)) :
    ∃ b, Eval d xs bs x i k js (horner bs x k (decode d h L xs i ∘ js)) k b ∧
      b.Fits d (width d h L) (k+1) := by
  induction k with
  | zero =>
    obtain ⟨b, read, bound⟩ := fetch_spec xs len i (js 0)
    exact ⟨b, .constant read, bound⟩
  | succ k ih =>
    obtain ⟨b, t, bound⟩ := ih (fun j => js j.succ)
    obtain ⟨u, read, last⟩ := fetch_spec xs len i (js 0)
    exact ⟨_, .step t read, combine bound last⟩

variable {J : Type*} [Field J] [DecidableEq J] (m : Codec J d) (nodes : Fin q ↪ J)

private theorem probe_spec (x : J) (ys : List J) :
    let a := RowComparisons.fresh x ys
    Probe (m.word x) (ys.map m.word) a.1 a.2 := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    have eq : (same (m.word x) (m.word y)).1 = true ↔ x = y :=
      (same_spec _ _).1.trans ⟨fun e => m.enc.injective (Subtype.ext e), congrArg m.word⟩
    simp only [RowComparisons.fresh, List.map_cons]
    split
    next e => exact .hit (eq.mpr e)
    next e => exact .miss (mt eq.mp e) ih

variable (xs : List Bool) (len : xs.length = width d h L) (w : Raw J h L)
    (enc : m.encode w = decode d h L xs)

include len enc in
private theorem scan_spec (i : Fin L) (js : List (Fin q)) (seen : List J) :
    let t := RowComparisons.scan nodes (w i) js seen
    ∃ b, Scan d h m.bs (m.word ∘ nodes) xs i js (seen.map m.word) t b ∧
      b.Fits d (width d h L) (t.evaluations * (h+1)) := by
  induction js generalizing seen with
  | nil =>
    simp only [RowComparisons.scan, zero_mul]
    exact ⟨_, .nil _, noReads _ _⟩
  | cons j js ih =>
    obtain ⟨u, eval, fit⟩ := eval_spec xs len m.bs (m.word (nodes j)) i h id
    rw [← enc, Codec.encode, Function.comp_id] at eval
    have val := (BinaryRow.horner_spec m (nodes j) (w i)).1
    rw [RowComparisons.horner_spec] at val
    have p := probe_spec m (value (w i) (nodes j)) seen
    dsimp only at p
    simp only [RowComparisons.scan, RowComparisons.horner_spec]
    split
    next pass =>
      obtain ⟨b, rest, hb⟩ := ih (value (w i) (nodes j) :: seen)
      rw [List.map_cons, ← val] at rest
      rw [pass, ← val] at p
      rw [Nat.succ_mul]
      exact ⟨_, .next eval p rest, combine hb fit⟩
    next fail =>
      rw [Bool.eq_false_iff.mpr fail, ← val] at p
      simp only [zero_add, one_mul]
      exact ⟨_, .stop eval p, fit⟩

include len enc in
private theorem check_spec (i : Fin L) :
    let t := RowComparisons.checkRow nodes (w i)
    ∃ b, Check d h m.bs (m.word ∘ nodes) xs i t b ∧
      b.Fits d (width d h L) (t.evaluations * (h+1)) := by
  simp only [Check, RowComparisons.checkRow]
  split
  · simp only [zero_mul]
    exact ⟨_, ⟨trivial, rfl⟩, noReads _ _⟩
  · exact scan_spec m nodes xs len w enc i (List.finRange q) []

include len enc in
private theorem history_spec (is : List (Fin L)) (s : Work) :
    let z := (RowComparisons.history nodes w is s).2
    ∃ b e, History d h m.bs (m.word ∘ nodes) xs is s z b ∧
      z.evaluations = s.evaluations + e ∧ b.Fits d (width d h L) (e * (h+1)) := by
  induction is generalizing s with
  | nil => exact ⟨_, 0, .nil _, rfl, by rw [zero_mul]; exact noReads _ _⟩
  | cons i is ih =>
    obtain ⟨b, row, fit⟩ := check_spec m nodes xs len w enc i
    simp only [RowComparisons.history]
    split
    next pass =>
      obtain ⟨u, e, rest, count, hu⟩ := ih (s.charge (RowComparisons.checkRow nodes (w i)))
      refine ⟨_, (RowComparisons.checkRow nodes (w i)).evaluations + e,
        .pass row (row.ok_eq.trans pass) rest, count.trans (Nat.add_assoc ..), ?_⟩
      rw [Nat.add_mul]
      exact combine fit hu
    next reject => exact ⟨_, _, .reject row (row.ok_eq ▸ reject), rfl, fit⟩

/- The following list is used only to split the *proof* at an internal node.
`fold_spec` identifies its root with the ordered field candidates. -/
private def leaves (d h L : ℕ) : ℕ → List Bool → List (Raw (List Bool) h L)
  | 0, ys => [decode d h L ys]
  | k+1, ys => leaves d h L k (false :: ys) ++ leaves d h L k (true :: ys)

private theorem leaves_fold (d h L k : ℕ) (ys : List Bool)
    (s : List (Raw (List Bool) h L)) :
    walk (fun t zs => decode d h L zs :: t) k ys s =
      (leaves d h L k ys).reverse ++ s := by
  induction k generalizing ys s with
  | zero => rfl
  | succ k ih =>
    rw [walk, leaves, ih, ih, List.reverse_append, List.append_assoc]

private theorem root (d h L : ℕ) :
    leaves d h L (width d h L) [] = candidates (fun i => (alphabet d i).val) h L := by
  have rev (ws s : List (Raw (List Bool) h L)) :
      ws.foldl (fun t w => w :: t) s = ws.reverse ++ s := by
    induction ws generalizing s with
    | nil => rfl
    | cons w ws ih =>
      rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  have eq := (fold_spec d h L (fun t w => w :: t) []).1
  rw [fold, leaves_fold, rev, List.append_nil, List.append_nil] at eq
  exact List.reverse_injective eq

private def charge (s : Work) (u : Raw J h L) :=
  (RowComparisons.history nodes u (List.finRange L) s).2

private theorem fold_charge (ws acc : List (Raw J h L)) (s : Work) :
    ws.foldl (charge nodes) s = (RowComparisons.collect nodes ws acc s).2 := by
  induction ws generalizing acc s with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons, RowComparisons.collect]
    exact ih _ _

private theorem run_spec (d' : ℕ) (ys : List Bool) (len' : ys.length + d' = width d h L)
    (ws : List (Raw J h L)) (order : ws.map m.encode = leaves d h L d' ys)
    (s : State h L) (a : Work) :
    let z := ws.foldl (charge nodes) a
    let t := walk (fun v zs => visit m.bs (m.word ∘ nodes) v (decode d h L zs)) d' ys s
    ∃ b e, Run d h m.bs (m.word ∘ nodes) d' ys s a t z b ∧
      z.evaluations = a.evaluations + e ∧ b.Fits d (width d h L) (e * (h+1)) := by
  induction d' generalizing ys ws s a with
  | zero =>
    rw [leaves] at order
    obtain ⟨u, rfl, hu⟩ := List.map_eq_singleton_iff.mp order
    obtain ⟨b, e, trace, count, fit⟩ :=
      history_spec m nodes ys len' u hu (List.finRange L) a
    exact ⟨b, e, .leaf trace, count, fit⟩
  | succ k ih =>
    rw [leaves] at order
    obtain ⟨us, vs, rfl, left, right⟩ := List.map_eq_append_iff.mp order
    have lenChild (bit : Bool) : (bit :: ys).length + k = width d h L := by
      rw [List.length_cons]; omega
    obtain ⟨b, e, first, he, hb⟩ := ih _ (lenChild false) us left s a
    obtain ⟨u, f, second, hf, hu⟩ := ih _ (lenChild true) vs right
      (walk (fun v zs => visit m.bs (m.word ∘ nodes) v (decode d h L zs)) k (false :: ys) s)
      (us.foldl (charge nodes) a)
    rw [List.foldl_append, walk]
    refine ⟨_, e+f, .branch first second, ?_, ?_⟩
    · rw [hf, he, Nat.add_assoc]
    · rw [Nat.add_mul]
      exact combine hb hu

variable [Fintype J]

omit [DecidableEq J] in
private theorem order_spec (size : Fintype.card J = 2^d) (h L : ℕ) :
    (HistoryFilter.candidates (m.rank size) h L).map m.encode =
      candidates (fun i => (alphabet d i).val) h L := by
  have changeCard (n : ℕ) (table : Fin n ≃ Bits d) (eq : Fintype.card J = n) :
      candidates (m.word ∘ (m.enc.trans (table.symm.trans (finCongr eq.symm))).symm) h L =
        candidates (fun i => (table i).val) h L := by
    subst n
    congr 1
    funext i
    change (m.enc (m.enc.symm (table i))).val = (table i).val
    rw [Equiv.apply_symm_apply]
  rw [← BinaryRow.candidates_spec]
  exact changeCard _ (alphabet d) size

/-- Exact operation counts on the DFS, including the entire cost of each
rejection. `Reads` counts only coefficient requests during row filtering. -/
theorem generate_spec (size : Fintype.card J = 2^d) (h L : ℕ) :
    let w := width d h L
    let r := (RowComparisons.generate nodes (m.rank size) h L).2
    let s := fold d h L (visit m.bs (m.word ∘ nodes)) ([], 0)
    ∃ b, Run d h m.bs (m.word ∘ nodes) w [] ([], 0) ⟨0,0,0,0,0⟩ s r b ∧
      b.Fits d w (r.evaluations * (h+1)) ∧ s.2 ≤ budget d r ∧
      s.1.reverse = (HistoryFilter.generate nodes (m.rank size) h L).kept.map m.encode := by
  have eq := order_spec m size h L
  have ord := eq.trans (root d h L).symm
  obtain ⟨b, e, trace, count, fit⟩ := run_spec m nodes _ [] (by simp) _ ord
    ([], 0) ⟨0,0,0,0,0⟩
  rw [fold_charge nodes _ []] at trace count
  simp only [zero_add] at count
  rw [← count] at fit
  obtain ⟨out, bill, _, _⟩ := BinaryRow.generate_spec m nodes (m.rank size) h L
  rw [(RowComparisons.generate_spec nodes (m.rank size) h L).1] at out
  rw [← BinaryRow.candidates_spec] at eq
  unfold BinaryRow.generate at out bill
  rw [eq] at out bill
  have link := BinaryRadix.generate_spec m.bs (m.word ∘ nodes) d h L
  unfold BinaryRow.generate at link
  rw [← link] at out bill
  exact ⟨b, trace, fit, bill, out⟩

/-- Index cells traversed plus word cells copied per visited row. -/
def lookupBound (d q h w : ℕ) :=
  if q ≤ 1 then 0 else q * (h+1) * (w+d)

private theorem lookup_le {r : Work} {b : Reads} {v : ℕ}
    (valid : r.Valid q h) (fit : b.Fits d v (r.evaluations * (h+1))) :
    b.cells + b.copies ≤ r.rows * lookupBound d q h v := by
  refine (Nat.add_le_add fit.2.1 fit.2.2.le).trans ?_
  rw [← Nat.mul_add, lookupBound]
  split
  next e => simp only [valid.2.2.2.2 e, zero_mul, mul_zero, le_refl]
  next =>
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ valid.1)

/-- One search and the actual DFS, in order. The abstract `r` is witnessed by
a binary operation derivation on that very traversal, not an input budget.
Bit operations and coefficient-list accesses are itemized separately before
the combined bound. The index pushes are counted by `Traversal`. -/
theorem canonical_spec [Algebra (ZMod 2) J] (hd : 0 < d) (size : Fintype.card J = 2^d)
    (hq : q ≤ 2^d) :
    ∃ (m : Codec J d) (nodes : Fin q ↪ J), ∀ h L : ℕ,
      let w := width d h L
      let sites := fun i : Fin q => (alphabet d (Fin.castLE hq i)).val
      let t := BinaryRadix.canonical hq h L
      let a := HistoryFilter.generate nodes (m.rank size) h L
      let r := (RowComparisons.generate nodes (m.rank size) h L).2
      let setup := 2 ^ d * (2 ^ (d/2+1) - 2) * ((d+1) + (d+1)*(d/2))
      t.1 = some (a.kept.map m.encode) ∧
      r.rows = a.rows ∧ a.rows ≤ 2^w * L ∧
      r.evaluations ≤ a.rows * q ∧ r.adds = r.evaluations * h ∧
      r.muls = r.evaluations * h ∧ r.comparisons ≤ a.rows * q.choose 2 ∧
      (q ≤ 1 → r.evaluations = 0) ∧
      ∃ (s : State h L) (b : Reads),
        Traversal (fun z ys => visit m.bs sites z (decode d h L ys)) w [] ([], 0) s
          (2^w) (2*(2^w-1)) w w ∧
        Run d h m.bs sites w [] ([], 0) ⟨0,0,0,0,0⟩ s r b ∧
        t = (some s.1.reverse, (BinaryRemainder.findBits d).2 + s.2) ∧
        b.requests = r.evaluations * (h+1) ∧ b.cells ≤ b.requests * w ∧
        b.copies = b.requests * d ∧ b.requests ≤ a.rows * q * (h+1) ∧
        b.cells + b.copies ≤ a.rows * lookupBound d q h w ∧
        s.2 ≤ budget d r ∧ budget d r ≤ a.rows * rowBound d q h ∧
        t.2 ≤ setup + a.rows * rowBound d q h ∧
        t.2 + (b.cells + b.copies) ≤
          setup + a.rows * (rowBound d q h + lookupBound d q h w) := by
  obtain ⟨m⟩ := codec_nonempty hd size
  let nodes : Fin q ↪ J :=
    ⟨fun i => m.enc.symm (alphabet d (Fin.castLE hq i)), by
      intro i j eq
      have hv := congrArg Fin.val ((alphabet d).injective (m.enc.symm.injective eq))
      exact Fin.ext hv⟩
  have sites : (fun i : Fin q => (alphabet d (Fin.castLE hq i)).val) = m.word ∘ nodes := by
    funext i
    change _ = (m.enc (m.enc.symm _)).val
    rw [Equiv.apply_symm_apply]
  refine ⟨m, nodes, ?_⟩
  intro h L
  obtain ⟨_, count, rows, valid⟩ := RowComparisons.generate_spec nodes (m.rank size) h L
  obtain ⟨b, trace, fit, bill, out⟩ := generate_spec m nodes size h L
  have readBound := lookup_le valid fit
  have bitBound := budget_le (d := d) _ valid
  have total := Nat.add_le_add (BinaryRemainder.find_spec hd).2 (bill.trans bitBound)
  have ev := valid.1
  have cmp := valid.2.2.2.1
  rw [count] at rows readBound bitBound total ev cmp
  rw [size, ← pow_mul, ← Nat.mul_assoc] at rows
  simp only [BinaryRadix.canonical, m.found, sites, BinaryRadix.generate, finish]
  refine ⟨congrArg some out, count, rows, ev, valid.2.1, valid.2.2.1, cmp, valid.2.2.2.2,
    _, b, (fold_spec d h L (visit m.bs _) ([], 0)).2, trace, rfl, fit.1, ?_, ?_, ?_,
    readBound, bill, bitBound, total, ?_⟩
  · rw [fit.1]; exact fit.2.1
  · rw [fit.1]; exact fit.2.2
  · rw [fit.1]; exact Nat.mul_le_mul_right _ ev
  · rw [Nat.mul_add _ (rowBound ..), ← Nat.add_assoc _ (_ * rowBound d q h)]
    exact Nat.add_le_add total readBound

end LeakyCovers.BinaryVisitCost

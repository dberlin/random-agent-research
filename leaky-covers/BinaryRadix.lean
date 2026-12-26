module

public import BinaryRow

@[expose] public section
namespace LeakyCovers.BinaryRadix
open RawHistories BinaryRow

/-! A depth-first binary counter. Choose the high bits first, consing each new
low bit onto a shared tail. A leaf is a little-endian index, not a table lookup.
The cost relations below are proof-only; the executable fold keeps no trace.
They count list cells, not Lean heap bytes, control arithmetic or the consumer's
state (including indices retained as output). -/

variable {α : Type*} {d h L q : ℕ}

def walk (step : α → List Bool → α) : ℕ → List Bool → α → α
  | 0, xs, s => step s xs
  | n+1, xs, s =>
    let t := walk step n (false :: xs) s
    walk step n (true :: xs) t

/-- Big-step accounting for `walk`: leaves, bit pushes, peak live index cells,
and peak pending branches. The two branches run sequentially. All ancestor
lists are tails of the active index, and the first child returns before the
second is constructed. -/
inductive Traversal (step : α → List Bool → α) :
    ℕ → List Bool → α → α → ℕ → ℕ → ℕ → ℕ → Prop where
  | leaf (xs s) : Traversal step 0 xs s (step s xs) 1 0 xs.length 0
  | branch {n xs s t u a b c e p r f g} :
      Traversal step n (false :: xs) s t a b p f →
      Traversal step n (true :: xs) t u c e r g →
      Traversal step (n+1) xs s u (a+c) (b+e+2) (max p r) (max (f+1) g)

theorem walk_cost (step : α → List Bool → α) (n : ℕ) (xs : List Bool) (s : α) :
    Traversal step n xs s (walk step n xs s) (2^n) (2*(2^n-1)) (xs.length+n) n := by
  induction n generalizing xs s with
  | zero => exact .leaf xs s
  | succ n ih =>
    have t := Traversal.branch (ih (false :: xs) s)
      (ih (true :: xs) (walk step n (false :: xs) s))
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    simp only [List.length_cons, max_self, max_eq_left (Nat.le_succ n)] at t
    rw [walk, pow_succ, Nat.mul_two, show xs.length + (n+1) = xs.length + 1 + n by omega,
      show 2 * (2^n + 2^n - 1) = 2 * (2^n - 1) + 2 * (2^n - 1) + 2 by omega]
    exact t

/-- Skip to the selected coefficient and copy its bits in big-endian order,
without building an intermediate slice. -/
def readWord : List Bool → ℕ → ℕ → List Bool → List Bool
  | [], _, _, acc => acc
  | _ :: xs, k+1, d, acc => readWord xs k d acc
  | _ :: _, 0, 0, acc => acc
  | b :: xs, 0, d+1, acc => readWord xs 0 d (b :: acc)

/-- Input cells traversed and new cells written by `readWord` on a valid slice. -/
inductive Read : List Bool → ℕ → ℕ → List Bool → List Bool → ℕ → ℕ → Prop where
  | done (xs acc) : Read xs 0 0 acc acc 0 0
  | skip {xs k d acc w r c} (b) : Read xs k d acc w r c →
      Read (b :: xs) (k+1) d acc w (r+1) c
  | copy {xs d acc w r c} (b) : Read xs 0 d (b :: acc) w r c →
      Read (b :: xs) 0 (d+1) acc w (r+1) (c+1)

theorem readWord_spec (xs : List Bool) (k d : ℕ) (acc : List Bool) (ok : k+d ≤ xs.length) :
    readWord xs k d acc = ((xs.drop k).take d).reverse ++ acc ∧
    Read xs k d acc (readWord xs k d acc) (k+d) d := by
  induction xs generalizing k d acc with
  | nil =>
    simp only [List.length_nil] at ok
    obtain rfl : k = 0 := by omega
    obtain rfl : d = 0 := by omega
    exact ⟨rfl, .done _ _⟩
  | cons b xs ih =>
    simp only [List.length_cons] at ok
    cases k with
    | succ k =>
      obtain ⟨eq, cost⟩ := ih k d acc (by omega)
      rw [readWord, List.drop_succ_cons, Nat.succ_add]
      exact ⟨eq, .skip b cost⟩
    | zero =>
      cases d with
      | zero => exact ⟨rfl, .done _ _⟩
      | succ d =>
        obtain ⟨eq, cost⟩ := ih 0 d (b :: acc) (by omega)
        rw [readWord, Nat.zero_add]
        refine ⟨?_, .copy b (by simpa only [Nat.zero_add] using cost)⟩
        simp only [eq, List.drop_zero, List.take_succ_cons, List.reverse_cons,
          List.append_assoc, List.singleton_append]

def width (d h L : ℕ) := d * (h+1) * L

def offset (d : ℕ) (i : Fin L) (j : Fin (h+1)) := d * (h+1) * i.val + d * j.val

def decode (d h L : ℕ) (xs : List Bool) : Raw (List Bool) h L :=
  fun i j => readWord xs (offset d i j) d []

/-- The lazy coefficient view uses at most one index traversal and exactly
`d` new cells per request, including the last word of the last row. -/
theorem decode_cost (xs : List Bool) (len : xs.length = width d h L)
    (i : Fin L) (j : Fin (h+1)) :
    Read xs (offset d i j) d [] (decode d h L xs i j) (offset d i j + d) d ∧
    offset d i j + d ≤ width d h L := by
  have hi := Nat.mul_le_mul_left (d * (h+1)) i.isLt
  have hj := Nat.mul_le_mul_left d j.isLt
  rw [Nat.mul_succ] at hi hj
  have bound : offset d i j + d ≤ width d h L := by unfold offset width; omega
  exact ⟨(readWord_spec xs _ d [] (len.symm ▸ bound : offset d i j + d ≤ xs.length)).2, bound⟩

def fold (d h L : ℕ) (step : α → Raw (List Bool) h L → α) (s : α) : α :=
  walk (fun t xs => step t (decode d h L xs)) (width d h L) [] s

example : fold 1 0 2 (fun s w => s ++ [(w 0 0, w 1 0)]) [] =
    [([false],[false]), ([true],[false]), ([false],[true]), ([true],[true])] := by decide
example : fold 1 2 0 (fun (s : ℕ) _ => s+1) 0 = 1 := by decide

/-! Numeric indices and division are used only to identify the traversal order. -/

private def bit (k i : ℕ) : Bool := k / 2^i % 2 == 1
private def bits (n k : ℕ) := List.ofFn fun i : Fin n => bit k i.val

private theorem digit_mod (k n i : ℕ) (hi : i < n) :
    k % 2^n / 2^i % 2 = k / 2^i % 2 := by
  have dvd := Nat.pow_dvd_pow 2 hi
  rw [pow_succ] at dvd
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self]

private theorem bits_succ (n k : ℕ) (hk : k < 2^n) (b : ℕ) :
    bits (n+1) (k + 2^n*b) = bits n k ++ [b % 2 == 1] := by
  unfold bits
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · apply congrArg List.ofFn
    funext i
    change bit (k + 2^n*b) i.val = bit k i.val
    unfold bit
    rw [← digit_mod _ n _ i.isLt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · simp only [bit, Fin.val_last, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hk, Nat.zero_add]

private def block (n : ℕ) (xs : List Bool) :=
  List.ofFn fun i : Fin (2^n) => bits n i.val ++ xs

private theorem block_succ (n : ℕ) (xs : List Bool) :
    block (n+1) xs = block n (false :: xs) ++ block n (true :: xs) := by
  unfold block
  rw [List.ofFn_congr (show 2^(n+1) = 2^n + 2^n by rw [pow_succ, Nat.mul_two]),
    List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    have eq := bits_succ n i.val i.isLt 0
    simp only [Nat.mul_zero, Nat.add_zero] at eq
    change bits (n+1) i.val ++ xs = _
    rw [eq, List.append_assoc]
    rfl
  · apply congrArg List.ofFn
    funext i
    have eq := bits_succ n i.val i.isLt 1
    rw [Nat.mul_one, Nat.add_comm i.val] at eq
    change bits (n+1) (2^n + i.val) ++ xs = _
    rw [eq, List.append_assoc]
    rfl

private theorem walk_eq (step : α → List Bool → α) (n : ℕ) (xs : List Bool) (s : α) :
    walk step n xs s = (block n xs).foldl step s := by
  induction n generalizing xs s with
  | zero => simp [walk, block, bits, List.ofFn_succ]
  | succ n ih => rw [walk, block_succ, List.foldl_append, ih, ih]

private theorem bit_field (k i j d : ℕ) (hj : j < d) :
    bit (k / 2^i % 2^d) j = bit k (i+j) := by
  unfold bit
  rw [digit_mod _ _ _ hj, Nat.div_div_eq_div_mul, pow_add]

private theorem alphabet_eq (k : Fin (2^d)) :
    (alphabet d k).val = List.ofFn (fun i : Fin d => bit k.val i.rev.val) := by
  exact List.Vector.toList_ofFn (fun i : Fin d => finTwoEquiv (finFunctionFinEquiv.symm k i.rev))

private theorem decode_bits (k : Fin (((2^d)^(h+1))^L)) (i : Fin L) (j : Fin (h+1)) :
    decode d h L (bits (width d h L) k.val) i j =
      (alphabet d (finFunctionFinEquiv.symm (finFunctionFinEquiv.symm k i) j)).val := by
  have len : (bits (width d h L) k.val).length = width d h L := List.length_ofFn
  have bound := (decode_cost _ len i j).2
  have enough : d ≤ (bits (width d h L) k.val).length - offset d i j := by omega
  rw [decode, (readWord_spec _ _ _ _ (by rw [len]; exact bound)).1,
    List.append_nil, alphabet_eq]
  apply List.ext_getElem
  · rw [List.length_reverse, List.length_take, List.length_drop, min_eq_left enough,
      List.length_ofFn]
  unfold bits at enough ⊢
  intro r _ hr
  rw [List.length_ofFn] at hr
  rw [List.getElem_reverse, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    List.getElem_ofFn]
  simp only [List.length_take, List.length_drop, min_eq_left enough]
  change bit k.val (offset d i j + (d - 1 - r)) =
    bit (k.val / ((2^d)^(h+1))^i.val % ((2^d)^(h+1)) / (2^d)^j.val % 2^d) (d - (r+1))
  have hj := Nat.mul_le_mul_left d j.isLt
  rw [Nat.mul_succ] at hj
  generalize k.val = x
  rw [← pow_mul 2 d (h+1), ← pow_mul 2 (d*(h+1)) i.val, ← pow_mul 2 d j.val,
    bit_field _ _ (d-(r+1)) d (by omega),
    bit_field _ _ (d*j.val + (d-(r+1))) (d*(h+1)) (by omega)]
  unfold offset
  congr 1
  omega

private theorem block_decode (d h L : ℕ) :
    (block (width d h L) []).map (decode d h L) =
      candidates (fun i => (alphabet d i).val) h L := by
  have size : 2 ^ width d h L = ((2^d)^(h+1))^L := by rw [width, pow_mul, pow_mul]
  rw [block, List.map_ofFn, List.ofFn_congr size, candidates]
  apply congrArg List.ofFn
  funext k i j
  simp only [Function.comp_apply, List.append_nil, Fin.val_cast]
  exact decode_bits k i j

/-- Equality for every left-fold consumer, not just equality as multisets.
Width zero invokes the consumer once on the empty index. -/
theorem fold_spec (d h L : ℕ) (step : α → Raw (List Bool) h L → α) (s : α) :
    fold d h L step s = (candidates (fun i => (alphabet d i).val) h L).foldl step s ∧
    Traversal (fun t xs => step t (decode d h L xs)) (width d h L) [] s
      (fold d h L step s) (2^width d h L) (2*(2^width d h L-1)) (width d h L) (width d h L) := by
  constructor
  · rw [fold, walk_eq, ← block_decode, List.foldl_map]
  · simpa only [fold, List.length_nil, Nat.zero_add] using
      walk_cost (fun t xs => step t (decode d h L xs)) (width d h L) [] s

section Filter
variable (bs : List Bool) (nodes : Fin q → List Bool)

abbrev State (h L : ℕ) := List (Raw (List Bool) h L) × ℕ

def visit (s : State h L) (w : Raw (List Bool) h L) : State h L :=
  let t := history bs nodes w (List.finRange L) s.2
  (if t.1 then w :: s.1 else s.1, t.2)

def finish (s : State h L) : State h L := (s.1.reverse, s.2)

private theorem finish_fold (ws : List (Raw (List Bool) h L)) (s : State h L) :
    finish (ws.foldl (visit bs nodes) s) = collect bs nodes ws s.1 s.2 := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, collect]; rfl

/-- Only survivors are accumulated; there is no candidate-list input. -/
def generate (d h L : ℕ) : State h L :=
  finish (fold d h L (visit bs nodes) ([], 0))

theorem generate_spec (d h L : ℕ) :
    generate bs nodes d h L =
      BinaryRow.generate bs nodes (fun i => (alphabet d i).val) h L := by
  rw [generate, (fold_spec ..).1, finish_fold]
  rfl
end Filter

def canonical (hq : q ≤ 2^d) (h L : ℕ) :=
  let s := BinaryRemainder.findBits d
  match s.1 with
  | some (_ :: bs) =>
    let t := generate bs (fun i : Fin q => (alphabet d (Fin.castLE hq i)).val) d h L
    (some t.1, s.2 + t.2)
  | _ => (none, s.2)

theorem canonical_eq (hq : q ≤ 2^d) (h L : ℕ) :
    canonical hq h L = BinaryRow.canonical hq h L := by
  simp only [canonical, generate_spec, BinaryRow.canonical, BinaryRow.run]
  rfl

/-- The same modulus search and data-bit budget as `BinaryRow.canonical_spec`,
now with an explicit traversal producing the accumulator. Index generation
charges are separate from data-bit tests and from requests to the word view. -/
theorem canonical_spec {J : Type*} [Field J] [DecidableEq J] [Fintype J] [Algebra (ZMod 2) J]
    (hd : 0 < d) (size : Fintype.card J = 2^d) (hq : q ≤ 2^d) :
    ∃ (m : Codec J d) (nodes : Fin q ↪ J), ∀ h L : ℕ,
      let a := HistoryFilter.generate nodes (m.rank size) h L
      let t := canonical hq h L
      let w := width d h L
      let sites := fun i : Fin q => (alphabet d (Fin.castLE hq i)).val
      t.1 = some (a.kept.map m.encode) ∧
      t.2 ≤ 2 ^ d * (2 ^ (d/2+1) - 2) * ((d+1) + (d+1)*(d/2)) +
        a.rows * rowBound d q h ∧
      a.rows ≤ 2^w * L ∧
      ∃ s : State h L,
        Traversal (fun z xs => visit m.bs sites z (decode d h L xs)) w [] ([], 0) s
          (2^w) (2*(2^w-1)) w w ∧
        t = (some s.1.reverse, (BinaryRemainder.findBits d).2 + s.2) := by
  obtain ⟨m, nodes, spec⟩ := BinaryRow.canonical_spec hd size hq
  refine ⟨m, nodes, ?_⟩
  intro h L
  obtain ⟨ok, bill, rows⟩ := spec h L
  rw [← canonical_eq] at ok bill
  rw [← pow_mul, ← Nat.mul_assoc] at rows
  refine ⟨ok, bill, rows, _, (fold_spec d h L (visit m.bs _) ([], 0)).2, ?_⟩
  simp only [canonical, m.found, generate, finish]

end LeakyCovers.BinaryRadix

module
public import SweepEmit

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime
open Finset Systematic LocalRead
variable {m w k N : ℕ}

/- The schedule is unrolled for fixed N. A bank access transfers the address
   and the cell, one unit per bit. Packing, shifting, projection and fan-out
   are wires; each Boolean gate costs one. The counters are observations,
   not data registers. In particular the comparison is not a word oracle. -/

/-- Low bit first. `flip` complements the first operand for comparison.
    Six gates: conditional complement, propagate, sum, two ANDs and OR. -/
def ripple (flip : Bool) : ℕ → ℕ → ℕ → Bool → ℕ × Bool × ℕ
  | 0, _, _, c => (0, c, 0)
  | n+1, x, y, c =>
    let a := x.testBit 0 ^^ flip
    let b := y.testBit 0
    let p := a ^^ b
    let rest := ripple flip n (x/2) (y/2) ((a && b) || (p && c))
    ((p ^^ c).toNat + 2*rest.1, rest.2.1, rest.2.2 + 6)

private theorem digit (x : ℕ) : (x.testBit 0).toNat + 2*(x/2) = x := by
  rw [Nat.testBit_zero]
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

private theorem fullAdder (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2*((a && b) || ((a ^^ b) && c)).toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Both the low word and the carry are certified, including overflow. -/
theorem ripple_spec (flip : Bool) (n x y : ℕ) (c : Bool) (hx : x < 2^n) (hy : y < 2^n) :
    let r := ripple flip n x y c
    r.1 < 2^n ∧ r.2.2 = 6*n ∧
      r.1 + 2^n * r.2.1.toNat = (if flip then 2^n-1-x else x) + y + c.toNat := by
  induction n generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [show x = 0 by omega, show y = 0 by omega, ripple]
  | succ n ih =>
    rw [pow_succ] at hx hy
    let a := x.testBit 0 ^^ flip
    let b := y.testBit 0
    let d := (a && b) || ((a ^^ b) && c)
    obtain ⟨lo,cost,eq⟩ := ih (x/2) (y/2) d ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy)
    have add := fullAdder a b c
    have bit : (a ^^ b ^^ c).toNat ≤ 1 := by cases (a ^^ b ^^ c) <;> decide
    have inv : a.toNat = if flip then 1 - (x.testBit 0).toNat else (x.testBit 0).toNat := by
      unfold a; cases flip <;> cases x.testBit 0 <;> rfl
    have bx : (x.testBit 0).toNat ≤ 1 := by cases x.testBit 0 <;> decide
    have dx := digit x
    have dy : b.toNat + 2*(y/2) = y := digit y
    simp only [ripple, pow_succ, Nat.mul_right_comm (2^n) 2, a, b, d] at *
    refine ⟨by omega, by omega, ?_⟩
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

abbrev Reg (w : ℕ) := Fin (2^w)
abbrev Row (m w : ℕ) := Vector (Reg w) (2^m)

def less (x y : Reg w) : Bool × ℕ := (ripple true w x.val y.val false).2

theorem less_spec (x y : Reg w) : less x y = (decide (x.val < y.val), 6*w) := by
  obtain ⟨lo,cost,eq⟩ := ripple_spec true w x.val y.val false x.isLt y.isLt
  refine Prod.ext ?_ cost
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold less
  cases h : (ripple true w x.val y.val false).2.1 <;> simp [h] at eq ⊢ <;> omega

/-- Three gates per selected bit, no branch on the score. -/
def mux (b : Bool) (x y : Reg w) : Reg w × ℕ :=
  ((word w).symm fun i => word w y i ^^ (b && (word w x i ^^ word w y i)), 3*w)

theorem mux_spec (b : Bool) (x y : Reg w) : mux b x y = (if b then x else y, 3*w) := by
  refine Prod.ext ((word w).injective ?_) rfl
  simp only [mux, Equiv.apply_symm_apply]
  funext i
  cases b <;> simp
  cases word w x i <;> cases word w y i <;> rfl

/-- Each address bit uses XOR and NOT. -/
def address (x y : Reg m) : Reg m × ℕ :=
  ((word m).symm fun i => !(word m x i ^^ word m y i), 2*m)

theorem address_spec (x y : Reg m) : address x y = (join x y, 2*m) := by
  refine Prod.ext ((word m).injective ?_) rfl
  simp only [address, Equiv.apply_symm_apply, word_join]
  funext i
  cases word m x i <;> cases word m y i <;> rfl

def values (a : Row m w) := a.map Fin.val

/-- Charge one read, the carry comparison and both selections at each step. -/
def search (a : Row m w) : (left reads : ℕ) → reads + left = 2^m →
    Reg m → Reg w → Reg m × ℕ
  | 0, _, _, best, _ => (best, 0)
  | left+1, reads, h, best, v =>
    let j : Reg m := ⟨reads, by omega⟩
    let x := a[j.val]
    let cmp := less x v
    let i := mux cmp.1 j best
    let y := mux cmp.1 x v
    let rest := search a left (reads+1) (by omega) i.1 y.1
    (rest.1, rest.2 + (m+w + cmp.2 + i.2 + y.2))

private theorem search_spec (a : Row m w) (left reads : ℕ) (h : reads + left = 2^m)
    (best : Reg m) (v : Reg w) :
    search a left reads h best v =
      ((scanFrom (values a) left reads h best v.val).1, left*(m+w+6*w+3*m+3*w)) := by
  induction left generalizing reads best v with
  | zero => simp [search, scanFrom]
  | succ left ih =>
    rw [search, scanFrom, Nat.succ_mul]
    simp only [less_spec, mux_spec, decide_eq_true_eq, values, Vector.getElem_map]
    split <;> simp only [*, values]

def select (a : Row m w) : Reg m × ℕ :=
  let first : Reg m := 0
  let s := search a (2^m-1) 1 (by have := Nat.two_pow_pos m; omega) first a[first.val]
  (s.1, m+w+s.2)

def scanCost (m w : ℕ) := m+w + (2^m-1)*(m+w+6*w+3*m+3*w)

theorem select_spec (a : Row m w) : select a = (choose (values a), scanCost m w) := by
  have hs := scan_spec (values a)
  simp only [scan, values, Vector.getElem_map] at hs
  simp only [select, search_spec, scanCost, values, Fin.val_zero]
  have first := congrArg Prod.fst hs
  exact Prod.ext first rfl

/-- Read both sources and write one destination. The shift drops the top
    bit and inserts zero; the only data-dependent address is `addr.1`. -/
def step (a : Row m w) (i j : Reg m) : Reg w × ℕ :=
  let addr := address i j
  let x := Fin.ofNat (2^w) (2*a[j.val].val)
  let r := ripple false w x.val a[addr.1.val].val false
  (Fin.ofNat _ r.1, 3*(m+w) + addr.2 + r.2.2)

theorem step_spec (a : Row m w) (i j : Reg m) :
    (step a i j).1.val = (updateBank w (values a) i)[j.val] ∧
    (step a i j).2 = 3*(m+w)+2*m+6*w := by
  let x := Fin.ofNat (2^w) (2*a[j.val].val)
  let y := a[(join i j).val]
  obtain ⟨lo,cost,eq⟩ := ripple_spec false w x.val y.val false x.isLt y.isLt
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero] at eq
  have mod := congrArg (· % 2^w) eq
  rw [Nat.add_mul_mod_self_left] at mod
  simp only [step, address_spec, updateBank, values, Vector.getElem_ofFn, Vector.getElem_map]
  exact ⟨mod, congrArg (3*(m+w)+2*m+·) cost⟩

def roundCost (m w : ℕ) := scanCost m w + 2^m*(3*(m+w)+2*m+6*w) + (w+m)

/-- Initial cells are fixed constants. History is written in chronological
    order with a `w`-bit round address. The two cell banks alternate. -/
def machine (m k : ℕ) : (t : ℕ) → Row m (2*k+1) × Vector (Reg m) t × ℕ
  | 0 => (Vector.ofFn fun j => if j.val = 2^m-1 then 1 else 0, #v[], 2^m*(m+(2*k+1)))
  | t+1 =>
    let prev := machine m k t
    let s := select prev.1
    let cells := Vector.ofFn (step prev.1 s.1)
    (cells.map Prod.fst, prev.2.1.push s.1,
      prev.2.2 + (s.2 + (∑ j : Reg m, cells[j.val].2) + ((2*k+1)+m)))

def work (m k t : ℕ) := 2^m*(m+(2*k+1)) + t*roundCost m (2*k+1)

/-- The bit implementation refines the bounded passes, including on ties.
    The theorem also identifies the history with the exact sweep used by
    the compact inverse, not just with some sequence of minimizing labels. -/
theorem machine_spec (m : ℕ) {k t : ℕ} (ht : t ≤ k) :
    let data := machine m k t
    (values data.1, data.2.1, data.2.2) = ((run m t).1, (run m t).2, work m k t) := by
  induction t with
  | zero =>
    simp only [machine, values, run, work, zero_mul, add_zero]
    refine Prod.ext ?_ rfl
    apply Vector.ext
    intro j hj
    have lt : 1 < 2^(2*k+1) := Nat.one_lt_two_pow (by omega)
    simp only [Vector.getElem_map, Vector.getElem_ofFn]
    split <;> simp [Nat.mod_eq_of_lt lt]
  | succ t ih =>
    let a := (machine m k t).1
    have prev := ih (by omega)
    have cells : values a = (run m t).1 := congrArg Prod.fst prev
    have hist := congrArg (fun p => p.2.1) prev
    have cost := congrArg (fun p => p.2.2) prev
    dsimp only at hist cost
    have next := congrArg Prod.fst (passes_spec m ht)
    rw [passes, passes_spec m (by omega : t ≤ k)] at next
    simp only [scan_spec] at next
    rw [machine]
    simp only [select_spec, hist, cost, show values (machine m k t).1 = _ from cells]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · rw [← next]
      apply Vector.ext
      intro j hj
      simp only [values, Vector.getElem_map, Vector.getElem_ofFn]
      exact (step_spec a (choose (run m t).1) ⟨j,hj⟩).1.trans (by rw [cells])
    · simp only [Vector.getElem_ofFn, (step_spec _ _ _).2, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, work, roundCost, Nat.succ_mul, Nat.add_assoc]

/-- History read and compact directory write both use the padded column
    address. The first m columns select unit constants by fixed wiring. -/
def build (N : ℕ) : Bank N × ℕ :=
  let m := labels N
  let k := groups N
  let data := machine m k k
  let cols := Vector.ofFn fun j : Group N =>
    let x := address 0 data.2.1[j.val]
    let inv := toggle (m-1) (if j.val < m then 2^j.val else x.1.val)
    (Fin.ofNat (2^m) inv.1, 2*((2*k+1)+m) + x.2 + inv.2)
  (cols.map Prod.fst, data.2.2 + ∑ j : Group N, cols[j.val].2)

def setup (m k : ℕ) := work m k k + k*(2*((2*k+1)+m) + 2*m + 2*(m-1))

theorem build_spec (N : ℕ) :
    build N = (Systematic.directory N, setup (labels N) (groups N)) := by
  have data := machine_spec (labels N) (le_refl (groups N))
  have hist := congrArg (fun p => p.2.1) data
  have cost := congrArg (fun p => p.2.2) data
  dsimp only at hist cost
  simp only [build, hist, cost, Systematic.directory, bank, columns, Vector.getElem_ofFn]
  refine Prod.ext ?_ ?_
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_map, Vector.getElem_ofFn, address_spec, toggle_spec]
  · simp only [address_spec, toggle_spec, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, setup]

private theorem round_bound (m w : ℕ) : roundCost m w ≤ 2^m*(10*m+20*w) := by
  have pos : 1 ≤ 2^m := Nat.two_pow_pos m
  have sc : scanCost m w ≤ 2^m*(m+w+6*w+3*m+3*w) := by
    unfold scanCost
    conv => rhs; lhs; rw [← Nat.sub_add_cancel pos]
    rw [Nat.succ_mul (2^m-1)]
    omega
  have tail := Nat.le_mul_of_pos_left (w+m) pos
  refine (Nat.add_le_add (Nat.add_le_add sc (le_refl (2^m*(3*(m+w)+2*m+6*w)))) tail).trans ?_
  rw [← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem setup_bound (mk : m ≤ k) (hk : 1 ≤ k) :
    setup m k ≤ 128*k^2*2^m := by
  have pos : 1 ≤ 2^m := Nat.two_pow_pos m
  have r : roundCost m (2*k+1) ≤ 2^m*(70*k) :=
    (round_bound _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have col : 2*((2*k+1)+m) + 2*m + 2*(m-1) ≤ 2^m*(12*k) :=
    le_trans (by omega : _ ≤ 12*k) (Nat.le_mul_of_pos_left _ pos)
  have init : m+(2*k+1) ≤ k*(4*k) :=
    le_trans (by omega : _ ≤ 4*k) (Nat.le_mul_of_pos_left _ hk)
  calc
    _ ≤ 2^m*(k*(4*k)) + k*(2^m*(70*k)) + k*(2^m*(12*k)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ init) (Nat.mul_le_mul_left _ r))
        (Nat.mul_le_mul_left _ col)
    _ = 86*k^2*2^m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- One input transfer per tape bit. Return the color followed by one
    little-endian block per literal, including leading zeroes and repeated
    occurrences. Each output bit costs one transfer. -/
def decode (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :=
  let init := build N
  let out := expandBits (full init.1 (valid large).le) (plan N) (extend b)
  let d := Nat.log 2 N+1
  let blocks := out.2.1.map fun x => Vector.ofFn fun j : Fin d => x.testBit j.val
  (out.1, blocks, init.2 + 2*out.2.2 + indexBits N (plan N) + 1 + blocks.size*d)

/-- Recover the exact numeric address, not just an address predicate. -/
def readBack {d : ℕ} (v : Vector Bool d) : ℕ :=
  ((word d).symm fun j => v[j.val]).val

private theorem readBack_bits {d x : ℕ} (hx : x < 2^d) :
    readBack (Vector.ofFn fun j : Fin d => x.testBit j.val) = x := by
  let i : Reg d := ⟨x,hx⟩
  have e : (fun j : Fin d => (Vector.ofFn fun t : Fin d => x.testBit t.val)[j.val]) =
      word d i := by
    funext j
    rw [Vector.getElem_ofFn, word_bit]
  unfold readBack
  rw [e, Equiv.symm_apply_apply]

private theorem limits (large : 16 ≤ depth N) :
    indexBits N (plan N) ≤ 80 * groups N ^ (plan N).length ∧
    ∀ (i : Fin (termCount N (plan N))) (j : Fin (groups N ^ (plan N).length)),
      (emitTerm N large i).2.1[j.val] < N := by
  obtain ⟨P,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  obtain ⟨terms,places,h⟩ := a.indexed (valid large)
  refine ⟨(a.indexBits_bounds large size).2, fun i j => ?_⟩
  have eq := ((materialize_spec (valid large) (plan N) (unpack N (plan N) i)).2 j).trans
      ((h i).2 j)
  exact eq.trans_lt (P.family.key (terms i).val (places j)).isLt

private theorem io_bound (large : 16 ≤ depth N) :
    let W := groups N ^ (plan N).length
    80*W + 1 + W*(Nat.log 2 N+1) ≤ W*groups N := by
  obtain ⟨mk,big,_⟩ := group_bound large
  have n : N ≠ 0 := by have := base_size large; omega
  have nd : Nat.log 2 N ≤ labels N := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_log_le_self 2 n).trans ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans
      (Nat.le_pow_clog (by decide) _))
  let W := groups N ^ (plan N).length
  have one : 1 ≤ W := Nat.pow_pos (by omega)
  have cap : 81+(Nat.log 2 N+1) ≤ groups N := by omega
  have h := Nat.mul_le_mul_left W cap
  rw [Nat.mul_add, Nat.mul_comm W 81] at h
  change 80*W + 1 + W*(Nat.log 2 N+1) ≤ W*groups N
  omega

private theorem total_bound (large : 16 ≤ depth N) :
    let k := groups N
    let m := labels N
    let W := k ^ (plan N).length
    let d := Nat.log 2 N + 1
    128*k^2*2^m + 2*(2*W*k) + 80*W + 1 + W*d ≤ 2^31*N^8*d^2 := by
  obtain ⟨hs,hk,hw⟩ := bit_scale large
  let W := groups N ^ (plan N).length
  have io : 80*W + 1 + W*(Nat.log 2 N+1) ≤ W*groups N := io_bound large
  have paths := hw.trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)
  have width := hk.trans (Nat.mul_le_mul_left 2048
    (Nat.le_self_pow (by decide : 2 ≠ 0) (Nat.log 2 N+1)))
  dsimp only
  calc
    _ ≤ 128*groups N^2*2^labels N + 5*(W*groups N) := by
      rw [Nat.mul_assoc 2 W]
      change _ + 2*(2*(W*groups N)) + 80*W + 1 + W*(Nat.log 2 N+1) ≤ _
      omega
    _ ≤ 128*(2048*(Nat.log 2 N+1))^2*(2*N^8) + 5*(N^8*(2048*(Nat.log 2 N+1)^2)) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)) hs)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul paths width))
    _ = (128*2048^2*2 + 5*2048)*N^8*(Nat.log 2 N+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Fresh bit sweep, compact inverse, shared expansion, input and output.
    Fixed wiring is not a uniform compiler or a cost bound for Lean's VM. -/
theorem decode_spec (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    let out := decode large b
    let term := emitTerm N large (bitIndex N (plan N) b)
    out.1 = term.1 ∧ out.2.1.map readBack = term.2.1 ∧
    out.2.2 ≤ 2^31*N^8*(Nat.log 2 N+1)^2 := by
  obtain ⟨color,keys,_,bound⟩ := emit_spec large b
  obtain ⟨input,small⟩ := limits large
  have prep := setup_bound (valid large).le
    ((show 1 ≤ 128 by decide).trans (group_bound large).2.1)
  simp only [decode, build_spec, Vector.size]
  refine ⟨color, ?_, le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add prep (Nat.mul_le_mul_left 2 bound))
      input) le_rfl) le_rfl) (total_bound large)⟩
  unfold emit at keys
  rw [keys]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_map, Vector.getElem_map]
  exact readBack_bits ((small _ ⟨j,hj⟩).trans (Nat.lt_pow_succ_log_self (by decide) N))

private theorem expansion_cost (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    (expandBits (full (Systematic.directory N) (valid large).le) (plan N) (extend b)).2.2 =
      lookups N (plan N) * groups N := by
  have count := (emit_spec large b).2.2.1
  unfold emit emitTerm at count
  simpa only [(materialize_spec (valid large) (plan N) (unpack N (plan N)
    (bitIndex N (plan N) b))).1] using count

/-- The implementation's counter is independent of the input. The shared
    expansion still uses exactly one AND--XOR pair per row coordinate. -/
theorem decode_cost (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    (decode large b).2.2 =
      setup (labels N) (groups N) + 2*(lookups N (plan N) * groups N) +
      indexBits N (plan N) + 1 + groups N ^ (plan N).length * (Nat.log 2 N+1) := by
  simp only [decode, build_spec, Vector.size, expansion_cost large b]

private theorem prep_compare (mk : m ≤ k) :
    setup m k ≤ 2*((4*2^m + k*(14*2^m+8) + 8*k)*(2*k+1) + k*(2*(m-1))) := by
  let w := 2*k+1
  have init : m+w ≤ 8*w := by unfold w; omega
  have round : roundCost m w ≤ 2^m*(28*w) :=
    (round_bound _ _).trans (Nat.mul_le_mul_left _ (by unfold w; omega))
  have col : 2*(w+m)+2*m+2*(m-1) ≤ 32*w := by unfold w; omega
  calc
    _ ≤ 2^m*(8*w) + k*(2^m*(28*w)) + k*(32*w) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ init) (Nat.mul_le_mul_left _ round))
        (Nat.mul_le_mul_left _ col)
    _ = 2*((4*2^m + k*(14*2^m+8) + 8*k)*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Direct simulation bound against the paper's word counter. Even including
    the input and serialized output the bit implementation costs at most twice
    the old charge, not a logarithmic factor per word operation. -/
theorem charge_le_indexed (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    (decode large b).2.2 ≤ 2 * (indexed large b).2.2 := by
  have io := io_bound large
  dsimp only at io
  have input := (limits large).1
  have writes : groups N ^ (plan N).length ≤ lookups N (plan N) := by
    cases e : plan N with
    | nil => have h := (plan_spec large).1; simp [e] at h
    | cons t l => rw [lookups, List.length_cons]; exact Nat.le_add_left _ _
  have cover := Nat.mul_le_mul_right (groups N) writes
  have prep := prep_compare (valid large).le
  simp only [decode_cost, indexed, prepare_spec, expansion_cost large b]
  omega

/-- Supplying an ordinary numerical index only needs its low input bits.
    In particular there is no mixed-radix division in the data path. -/
def tape (N : ℕ) (i : Fin (termCount N (plan N))) (j : Fin (indexBits N (plan N))) :=
  i.val.testBit j.val

theorem tape_spec (N : ℕ) (i : Fin (termCount N (plan N))) :
    bitIndex N (plan N) (tape N i) = i := by
  apply (bitIndex N (plan N)).eq_symm_apply.mp
  funext j
  have digit := window_bit ((bitIndex N (plan N)).symm i) j
  rw [Equiv.apply_symm_apply] at digit
  rw [tape, Nat.testBit_eq_decide_div_mod_eq, digit]
  cases (bitIndex N (plan N)).symm i j <;> rfl

/-- Every retained occurrence, in the same order as the degree construction.
    There is no hypothesis supplying an efficient table or an access map. -/
theorem decode_list (large : 16 ≤ depth N) :
    ∃ P : Printed N,
      P.width ≤ 2^((depth N + 11)*(1 + 4*(depth N+1))) ∧
      P.size ≤ 2^(80*P.width) ∧ N < 2^68 * bdeg P.family.promise ∧
      ∃ (terms : Fin (termCount N (plan N)) ≃ Kept P.family)
        (places : Fin (groups N ^ (plan N).length) ≃ P.L),
        ∀ i, let out := decode large (tape N i)
             out.1 = P.family.color (terms i).val ∧
             out.2.2 ≤ 2^31*N^8*(Nat.log 2 N+1)^2 ∧
             ∀ j : Fin (groups N ^ (plan N).length),
               readBack out.2.1[j.val] = (P.family.key (terms i).val (places j)).val := by
  obtain ⟨P,width,size,hard,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  obtain ⟨terms,places,idx⟩ := a.indexed (valid large)
  refine ⟨P,width,size,hard,terms,places,fun i => ?_⟩
  obtain ⟨color,keys,cost⟩ := decode_spec large (tape N i)
  rw [tape_spec] at color keys
  refine ⟨color.trans (idx i).1, cost, fun j => ?_⟩
  rw [← Vector.getElem_map readBack (xs := (decode large (tape N i)).2.1) j.isLt, keys]
  exact ((materialize_spec (valid large) (plan N) (unpack N (plan N) i)).2 j).trans
    ((idx i).2 j)

#check ripple_spec
#print axioms ripple_spec
#check machine_spec
#print axioms machine_spec
#check build_spec
#print axioms build_spec
#check decode_spec
#print axioms decode_spec
#check decode_cost
#print axioms decode_cost
#check charge_le_indexed
#print axioms charge_le_indexed
#check tape_spec
#print axioms tape_spec
#check decode_list
#print axioms decode_list
end PartialComposition.Secret.Linear.Sweep.BitTime

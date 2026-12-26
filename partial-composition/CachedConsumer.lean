module
public import CachedAddresses

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.Consumer
open LocalRead Finset

variable {N k m u w n : ℕ} {l : List ℕ}

/- Word model as in `Addresses.compile`, with shifts, bit tests and XOR.
   A tape cell is one bit. A directory cell is one word. Counters observe
   the loops, not registers or extra passes over the data. -/

/-- Read a field from high to low, shifting the accumulator one bit each
    time. The empty field performs no access, even at the end of the tape. -/
def load (b : ℕ → Bool) (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n+1 =>
    let r := load b (a+1) n
    (2*r.1 + (b a).toNat, r.2+1)

private theorem load_bits (b : ℕ → Bool) (a n : ℕ) :
    (load b a n).1 < 2^n ∧ (load b a n).2 = n ∧
      ∀ i < n, (load b a n).1.testBit i = b (a+i) := by
  induction n generalizing a with
  | zero => simp [load]
  | succ n ih =>
    obtain ⟨small, cost, digit⟩ := ih (a+1)
    have h : (b a).toNat < 2^1 := by cases b a <;> decide
    rw [load, pow_succ]
    dsimp only
    refine ⟨by omega, congrArg Nat.succ cost, fun i hi => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ h]
    cases i with
    | zero => cases b a <;> simp
    | succ i =>
      rw [ite_eq_right (by omega), Nat.succ_sub_one, digit i (by omega)]
      congr 1
      omega

theorem load_spec (b : ℕ → Bool) (a n : ℕ) : load b a n = (readField b a n, n) := by
  obtain ⟨bound, cost, digit⟩ := load_bits b a n
  let x : Fin (2^n) := ⟨_,bound⟩
  have eq : word n x = fun j => b (a+j.val) := by
    funext j
    rw [word_bit]
    exact digit _ j.isLt
  refine Prod.ext ?_ cost
  change x.val = ((word n).symm fun j => b (a+j.val)).val
  rw [← eq, Equiv.symm_apply_apply]

/-- XOR one selected column into the whole sibling word per iteration.
    The column is fetched even on a zero selector. `i` is a loop limit;
    the two calls below stop exactly at their respective bank sizes. -/
def foldCols (c : Fin m → Fin (2^k)) (x : ℕ) (start : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => start
  | i+1 =>
    let prev := foldCols c x start i
    let col := OrderedFiber.column c i
    (prev.1 ^^^ (if x.testBit i then col else 0), prev.2 + 1)

private theorem fold_spec (c : Fin m → Fin (2^k)) (x : ℕ) (s : ℕ × ℕ)
    (hs : s.1 < 2^k) (i : ℕ) (hi : i ≤ m) :
    let r := foldCols c x s i
    r.1 < 2^k ∧ r.2 = s.2+i ∧ ∀ j,
      (r.1.testBit j, r.2) = rowAcc (OrderedFiber.column c) j x (s.1.testBit j, s.2) i := by
  induction i with
  | zero => exact ⟨hs,rfl,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨small,count,bits⟩ := ih (by omega)
    have bound : OrderedFiber.column c i < 2^k := by
      rw [OrderedFiber.column, dite_eq_left (show i < m from hi)]
      exact Fin.isLt _
    rw [foldCols]
    dsimp only
    refine ⟨Nat.xor_lt_two_pow small (by split; exact bound; exact Nat.two_pow_pos _),
      congrArg Nat.succ count, fun j => ?_⟩
    rw [rowAcc, ← bits j, Nat.testBit_xor]
    cases x.testBit i <;> simp

def siblings (T : OrderedFiber.Table N) (old rank : ℕ) : ℕ × ℕ :=
  let a := foldCols T.label old (0,0) (labels N)
  foldCols T.rank rank a (groups N-labels N)

/-- One column scan per parent, not one per output. Individual bits still
    agree with the old row-by-row routine, including the high identity rows. -/
theorem siblings_spec (T : OrderedFiber.Table N) (old rank : ℕ) :
    let s := siblings T old rank
    s.1 < 2^groups N ∧ s.2 = labels N + (groups N-labels N) ∧
      ∀ j : Group N, (s.1.testBit j.val, s.2) = rowBit T j old rank := by
  obtain ⟨lo,cl,bl⟩ := fold_spec T.label old (0,0) (Nat.two_pow_pos _) _ le_rfl
  obtain ⟨hi,ch,bh⟩ := fold_spec T.rank rank _ lo _ le_rfl
  refine ⟨hi, by simp only [siblings, ch, cl, Nat.zero_add], fun j => ?_⟩
  rw [siblings, bh, bl, rowBit]
  simp

/-- Insert the group, the selected bit and the low field below the slot.
    This implements `pack` by three shifts and three additions. -/
def combine (u : ℕ) (j : Group N) (slot low : ℕ) (q : Bool) :=
  ((2 * ((slot <<< bits N) + j.val) + q.toNat) <<< u) + low

private theorem cat_lt {x y a b : ℕ} (hx : x < 2^a) (hy : y < 2^b) :
    2^b*x + y < 2^(b+a) := by
  have h := Nat.mul_le_mul_left (2^b) hx
  rw [Nat.mul_succ] at h
  rw [pow_add]; omega

theorem combine_spec (j : Group N) {slot low : ℕ} (hs : slot < 2^w) (hx : low < 2^u)
    (q : Bool) : combine u j slot low q = pack u w j slot low q ∧
      combine u j slot low q < 2^(u+1+bits N+w) := by
  have hq : q.toNat < 2^1 := by cases q <;> decide
  have hj : j.val < 2^bits N := j.isLt
  have bound : combine u j slot low q < 2^(u+1+bits N+w) := by
    rw [combine, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm slot,
      Nat.mul_comm _ (2^u), Nat.add_assoc, Nat.add_assoc u]
    exact cat_lt (cat_lt (cat_lt hs hj) hq) hx
  refine ⟨?_, bound⟩
  let x : Fin (2^(u+1+bits N+w)) := ⟨_,bound⟩
  change x.val = _
  unfold pack
  apply congrArg Fin.val
  symm
  apply (word _).symm_apply_eq.mpr
  funext i
  rw [word_bit]
  dsimp only [x, combine]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm slot, Nat.mul_comm _ (2^u),
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hq,
    Nat.testBit_two_pow_mul_add _ hj]
  by_cases a : i.val < u
  · simp [a]
  by_cases e : i.val = u
  · cases q <;> simp [e]
  simp only [ite_eq_right a, ite_eq_right e, ite_eq_right (by omega : ¬i.val-u < 1)]
  rw [Nat.sub_sub, Nat.sub_sub]
  split_ifs <;> first | rfl | omega

structure Shared where
  slot : ℕ
  pattern : ℕ
  reads : ℕ
  columns : ℕ

def prepareRow (T : OrderedFiber.Table N) (b : ℕ → Bool) (w : ℕ) (r : Parent N)
    (old : ℕ) : Shared :=
  let slot := load b r.slot w
  let rank := load b r.rank (groups N-labels N)
  let q := siblings T old rank.1
  ⟨slot.1,q.1,slot.2 + rank.2,q.2⟩

def child (b : ℕ → Bool) (u : ℕ) (r : Parent N) (s : Shared) (j : Group N) : ℕ × ℕ :=
  let x := load b r.low[j.val] u
  (combine u j s.slot x.1 (s.pattern.testBit j.val), x.2)

private theorem child_spec (T : OrderedFiber.Table N) (b : ℕ → Bool) (u w : ℕ) (r : Parent N)
    (old : ℕ) (j : Group N) :
    child b u r (prepareRow T b w r old) j = (fetch T b u w r old j, u) := by
  have slot := (load_bits b r.slot w).1
  have low := (load_bits b r.low[j.val] u).1
  rw [load_spec] at slot low
  have bit := congrArg Prod.fst ((siblings_spec T old
    (readField b r.rank (groups N-labels N))).2.2 j)
  dsimp only at bit
  simp only [child, prepareRow, load_spec, bit, (combine_spec j slot low _).1, fetch]

structure Result (n : ℕ) where
  value : Bool × Vector ℕ n
  reads : ℕ
  columns : ℕ
  writes : ℕ

/-- Two flat loops per layer. First cache the shared words indexed by
    parent. Then visit children in numerical order, with quotient and
    remainder by `groups N` (a power of two). `writes` counts literal
    word stores, including the seed. Sums just observe the loop bodies. -/
def consume (T : OrderedFiber.Table N) (b : ℕ → Bool) : {l : List ℕ} →
    Bank N l → Result (groups N ^ l.length)
  | [], .seed a =>
    let c := b a
    ⟨(c, Vector.ofFn fun _ => c.toNat),1,0,1⟩
  | t :: l, .layer u w rows old =>
    let prev := consume T b old
    let shared := Vector.ofFn fun i : Fin (groups N ^ l.length) =>
      prepareRow T b w rows[i.val] prev.value.2[i.val]
    let out := Vector.ofFn fun z : Fin (groups N ^ (t :: l).length) =>
      let ij := indices N t l z
      child b u rows[ij.1.val] shared[ij.1.val] ij.2
    ⟨(prev.value.1, out.map Prod.fst),
      prev.reads + (∑ i : Fin shared.size, shared[i.val].reads) +
        ∑ z : Fin out.size, out[z.val].2,
      prev.columns + ∑ i : Fin shared.size, shared[i.val].columns,
      prev.writes + out.size⟩

theorem consume_eq (T : OrderedFiber.Table N) (b : ℕ → Bool) (bank : Bank N l) :
    (consume T b bank).value = evaluate T b bank := by
  induction bank with
  | seed => rfl
  | layer u w rows old ih =>
    rw [consume, evaluate]
    dsimp only
    rw [ih]
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, child_spec]

/-- All slot and rank reads are shared. On the compiled layout the exact
    number of tape probes is the length of the index, not paths × depth. -/
theorem layout_counts (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : ℕ)
    (le : labels N ≤ groups N) (l : List ℕ) :
    let o := consume T b (layout N a l)
    o.reads = indexBits N l ∧ o.columns = lookups N l ∧ o.writes = 1 + lookups N l := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t l ih =>
    obtain ⟨reads,cols,writes⟩ := ih (a + block N t l)
    simp only [layout, consume, Vector.size, Vector.getElem_ofFn, reads, cols, writes,
      child, prepareRow, load_spec, (siblings_spec _ _ _).2.1, Nat.add_sub_of_le le,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, lookups, indexBits, radixBits,
      List.length_cons, pow_succ]
    constructor
    · ring
    · exact ⟨trivial, Nat.add_assoc _ _ _⟩

/-- Charge eight steps per bit probe (move, read, shift, add and control),
    sixteen per column (including indexed access, insertion of the implicit
    unit bit for `Systematic.full`, select and XOR), and 48 per literal.
    The latter cover 24 for the child including the shifts, address reads
    and store, 16 for parent setup and caching, and 8 for the layer. Each
    parent has at least one child. The initial literal covers seed setup. -/
def Result.steps (r : Result n) := 8*r.reads + 16*r.columns + 48*r.writes

/-- Widths checked at each layer, including the entire new literal. -/
def Widths (cap : ℕ) : {l : List ℕ} → Bank N l → Prop
  | [], .seed _ => 1 ≤ cap
  | _ :: _, .layer u w _ old =>
    Widths cap old ∧ groups N - labels N ≤ cap ∧ u+1+bits N+w ≤ cap

private theorem log_le (large : 16 ≤ depth N) : Nat.log 2 N ≤ labels N := by
  have nz : N ≠ 0 := by have := base_size large; omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_log_le_self 2 nz).trans
    ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N))

private theorem width_layout (large : 16 ≤ depth N) (a : ℕ) (fit : Fits N l) :
    Widths (2*groups N+1) (layout N a l) := by
  induction l generalizing a with
  | nil => rw [layout, Widths]; omega
  | cons t l ih =>
    rw [layout, Widths]
    refine ⟨ih _ fit.tail.1, by omega, ?_⟩
    have slot : weightBits (bits N) l ≤ 3*budget N+27 := by
      have h := fit.tail.1
      cases l with
      | nil => rw [weightBits]; omega
      | cons s l =>
        have := h.tail.2
        unfold Fits at h
        rw [weightBits]; omega
    have digit := fit.tail.2
    have bit : bits N < groups N := Nat.lt_two_pow_self
    have := log_le large
    obtain ⟨_,_,_⟩ := group_bound large
    unfold budget at slot digit
    omega

/-- In particular the extension by false is never needed. `load_bits`,
    `siblings_spec` and `combine_spec` bound the successive accumulators;
    the bound on 80 N covers tape pointers and the compiler's registers. -/
theorem compiled_safe (large : 16 ≤ depth N) :
    let bank := (compile N (plan N)).bank
    InTape (indexBits N (plan N)) bank ∧ Widths (2*groups N+1) bank ∧
      80*N < 2^(2*groups N+1) := by
  refine ⟨compile_safe large, ?_, ?_⟩
  · rw [(compile_spec large).2.2.1]
    exact width_layout large 0 (plan_spec large).2.2.2.2.2.1.le
  · have := log_le large
    obtain ⟨_,_,_⟩ := group_bound large
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have big := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log 2 N+1+7 ≤ 2*groups N+1 by omega)
    rw [pow_add] at big
    omega

/-- Arbitrary supplied compact directory and finite bit tape. All counts
    are independent of their contents. `W` is the number of output words. -/
theorem compiled_spec (large : 16 ≤ depth N) (d : Systematic.Bank N)
    (b : Fin (indexBits N (plan N)) → Bool) :
    let T := Systematic.full d (valid large).le
    let bank := (compile N (plan N)).bank
    let o := consume T (extend b) bank
    o.value = evaluate T (extend b) bank ∧
      o.reads = indexBits N (plan N) ∧ o.columns = lookups N (plan N) ∧
      o.writes = 1 + lookups N (plan N) ∧ o.steps ≤ 1024 * groups N ^ (plan N).length := by
  dsimp only
  refine ⟨consume_eq _ _ _, ?_⟩
  rw [(compile_spec large).2.2.1]
  obtain ⟨reads,cols,writes⟩ := layout_counts (Systematic.full d (valid large).le)
    (extend b) 0 (valid large).le (plan N)
  refine ⟨reads,cols,writes,?_⟩
  obtain ⟨_,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  have input : indexBits N (plan N) ≤ 80 * groups N ^ (plan N).length :=
    (a.indexBits_bounds large size).2
  have count := (lookup_bound large (l:=plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have pos : 0 < groups N ^ (plan N).length := Nat.pow_pos (Nat.two_pow_pos _)
  rw [Result.steps, reads, cols, writes]
  omega

/-- Store the color, then all literal bits low first, in occurrence order.
    One transfer per output bit; this is separate from the word stores above. -/
def serialize (d : ℕ) (value : Bool × Vector ℕ n) :=
  let blocks := value.2.map fun x => Vector.ofFn fun j : Fin d => x.testBit j.val
  (value.1, blocks, 1 + blocks.size*d)

private theorem serialize_spec (d : ℕ) (value : Bool × Vector ℕ n)
    (small : ∀ i : Fin n, value.2[i.val] < 2^d) :
    let out := serialize d value
    (out.1, out.2.1.map readBack) = value ∧ out.2.2 = 1+n*d := by
  refine ⟨Prod.ext rfl ?_, rfl⟩
  apply Vector.ext
  intro j hj
  let x : Reg d := ⟨_,small ⟨j,hj⟩⟩
  simp only [serialize, Vector.getElem_map, readBack, Vector.getElem_ofFn]
  change ((word d).symm fun i => x.val.testBit i.val).val = x.val
  rw [show (fun i : Fin d => x.val.testBit i.val) = word d x from
    funext fun i => (word_bit x i).symm, Equiv.symm_apply_apply]

/-- The directory and address banks here are built, not supplied. The input
    is already a random-access tape. Keep the compiler/consumer word charge,
    the sweep bit charge and the serialized bit transfers separate. -/
def fresh (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :=
  let init := build N
  let compiled := compile N (plan N)
  let core := consume (Systematic.full init.1 (valid large).le) (extend b) compiled.bank
  let out := serialize (Nat.log 2 N+1) core.value
  (out.1, out.2.1, compiled.steps + core.steps, init.2, out.2.2)

/-- `tape` specifies the input representation; no free conversion of a
    term-sized integer to an addressable array is assumed. The sweep bound
    is inherited from `decode` solely for its identical setup counter. -/
theorem fresh_spec (large : 16 ≤ depth N) (i : Fin (termCount N (plan N))) :
    let out := fresh large (tape N i)
    let W := groups N ^ (plan N).length
    let d := Nat.log 2 N + 1
    (out.1, out.2.1.map readBack) = generate large i ∧
      (out.1, out.2.1.map readBack) = ((emitTerm N large i).1, (emitTerm N large i).2.1) ∧
      out.2.2.1 ≤ 160*N + 1024*W ∧
      out.2.2.2.1 = setup (labels N) (groups N) ∧ out.2.2.2.2 = 1+W*d ∧
      out.2.2.2.1 + out.2.2.2.2 ≤ 2^31*N^8*d^2 := by
  obtain ⟨eq,_,_,_,cost⟩ := compiled_spec large (build N).1 (tape N i)
  have small (j : Fin (groups N ^ (plan N).length)) :
      (generate large i).2[j.val] < 2^(Nat.log 2 N + 1) := by
    obtain ⟨P,_,_,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
    obtain ⟨terms,places,h⟩ := a.indexed (valid large)
    have e := ((materialize_spec (valid large) (plan N) (unpack N (plan N) i)).2 j).trans
      ((h i).2 j)
    rw [generate_spec]
    exact (e.trans_lt (P.family.key (terms i).val (places j)).isLt).trans
      (Nat.lt_pow_succ_log_self (by decide) N)
  obtain ⟨correct,io⟩ := serialize_spec _ (generate large i) small
  have prep := congrArg Prod.snd (build_spec N)
  have total := (decode_spec large (tape N i)).2.2
  rw [decode_cost] at total
  dsimp only [fresh]
  rw [eq]
  refine ⟨correct, correct.trans (generate_spec large i),
    Nat.add_le_add (compile_spec large).2.2.2.1 cost, prep, io, ?_⟩
  rw [prep]
  dsimp only [serialize, Vector.size]
  omega

/-- Paper-style combined charge. Besides the actual bit transfers, reserve
    eight word steps per serialized bit for the nested loops, word fetch,
    bit selection and store. Pricing a word step at its width is a charge,
    not a gate implementation of indexed RAM, shifts or multiplication. -/
def charge (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :=
  let out := fresh large b
  out.2.2.2.1 + out.2.2.2.2 + (2*groups N+1)*(out.2.2.1 + 8*out.2.2.2.2)

/-- Every finite input tape, including leading zeroes. The plan and scalar
    parameters are supplied just as for `compile`. No cost for synthesizing
    those parameters, tape conversion, or simulating RAM on sequential
    storage is asserted. -/
theorem charge_bound (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    charge large b ≤ 2^32 * N^8 * (Nat.log 2 N + 1)^2 := by
  let i := bitIndex N (plan N) b
  have tape_eq : tape N i = b := (bitIndex N (plan N)).injective (tape_spec N i)
  obtain ⟨_,_,words,_,io,bitCost⟩ := fresh_spec large i
  rw [tape_eq] at words io bitCost
  obtain ⟨_,hk,hw⟩ := bit_scale large
  let d := Nat.log 2 N + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have wide : 2*groups N + 1 ≤ 4097*d := by unfold d; omega
  have pos : 1 ≤ N := (by decide : 1 ≤ 2^51).trans (base_size large)
  have nd := Nat.le_mul_of_pos_right N hd
  have wd := Nat.mul_le_mul_right d hw
  have steps : (fresh large b).2.2.1 + 8*(fresh large b).2.2.2.2 ≤ 1200*(N*d) := by
    rw [io]
    unfold d at *
    omega
  have cap : 1200*(N*d) ≤ 1200*(N^8*d) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) N))
  refine (Nat.add_le_add bitCost (Nat.mul_le_mul wide (steps.trans cap))).trans ?_
  change 2^31*N^8*d^2 + 4097*d*(1200*(N^8*d)) ≤ 2^32*N^8*d^2
  calc
    _ = (2^31 + 4097*1200)*N^8*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.Consumer

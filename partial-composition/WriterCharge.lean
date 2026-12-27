module
public import ReverseDecode

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace WriterCharge

variable {N : ℕ} {l : List ℕ}

/- The live state of the copying pass is a FlatWriter. `rev` observes
   the transfer instructions in execution order (latest first); neither
   it nor the clocks are stored, reversed or consulted by the machine.
   Tags are finite control. Only values go into the physical workspace. -/
structure Work where
  dest : FlatWriter
  rev : List Parser.Event
  steps : ℕ

def Work.tick (s : Work) (t : ℕ) : Work := {s with steps := s.steps+t}

/-- Source load, destination check, store and cursor increment. The
    store counter inside `put` counts successes, not attempts. -/
def Work.emit (s : Work) (f : Parser.Field) (x : ℕ) : Work :=
  ⟨s.dest.put x, (f,x)::s.rev, s.steps+4⟩

/-- Two loop-control operations per child. For each row also pay for
    its test, increment, row and low-vector descriptors, initialization
    of the child index and the final child test. -/
def low (s : Work) (x : ℕ) : Work := (s.tick 2).emit .low x

def parent (s : Work) (p : Parent N) : Work :=
  p.low.foldl low (((s.tick 6).emit .rank p.rank).emit .slot p.slot)

/-- Branch, link and row-vector fetch, row initialization and final test.
    At the seed just branch and transfer. No flat list or size oracle. -/
def fill : {l : List ℕ} → Bank N l → Work → Work
  | [], .seed x, s => (s.tick 1).emit .seed x
  | _::_, .layer u w ps old, s =>
    fill old (ps.foldl parent (((s.tick 5).emit .u u).emit .w w))

/-- Initialize the destination and cursor. -/
def copy (bank : Bank N l) (a : Array ℕ) (base : ℕ) := fill bank ⟨⟨a,base,0⟩,[],2⟩

private theorem low_eq (xs : List ℕ) (s : Work) :
    xs.foldl low s = ⟨xs.foldl FlatWriter.put s.dest,
      (xs.map (Parser.Field.low,·)).reverse ++ s.rev,s.steps+6*xs.length⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [low,Work.emit,Work.tick,List.foldl_cons,List.map_cons,List.reverse_cons,
      List.append_assoc,List.cons_append,List.nil_append,List.length_cons,Nat.mul_succ,Work.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

private theorem parent_eq (s : Work) (p : Parent N) :
    parent s p = ⟨s.dest.parent p,(Parser.rowEvents p).reverse ++ s.rev,
      s.steps+(14+6*groups N)⟩ := by
  rw [parent,← Vector.foldl_toList,low_eq]
  simp only [FlatWriter.parent,Vector.foldl_toList,Vector.length_toList,Work.emit,Work.tick,
    Parser.rowEvents,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
    Work.mk.injEq]
  exact ⟨trivial,trivial,by omega⟩

private theorem rows_eq (ps : List (Parent N)) (s : Work) :
    ps.foldl parent s = ⟨ps.foldl FlatWriter.parent s.dest,
      (ps.flatMap Parser.rowEvents).reverse ++ s.rev,s.steps+ps.length*(14+6*groups N)⟩ := by
  induction ps generalizing s with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,parent_eq,ih]
    simp only [List.foldl_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.length_cons,Nat.succ_mul,Work.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

/-- Specification clock only. The loops use physical vector sizes. -/
def ticks (k : ℕ) : List ℕ → ℕ
  | [] => 5
  | _::ls => 13 + k^ls.length*(14+6*k) + ticks k ls

private theorem fill_eq (bank : Bank N l) (s : Work) :
    fill bank s = ⟨FlatWriter.fill bank s.dest,(Parser.events bank).reverse ++ s.rev,
      s.steps+ticks (groups N) l⟩ := by
  induction bank generalizing s with
  | seed x => rfl
  | layer u w ps old ih =>
    rw [fill,← Vector.foldl_toList,rows_eq,ih]
    simp only [FlatWriter.fill,Vector.foldl_toList,Vector.length_toList,Work.emit,Work.tick,
      Parser.events,List.reverse_cons,List.reverse_append,List.append_assoc,List.cons_append,
      List.nil_append,ticks,Work.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

theorem copy_eq (bank : Bank N l) (a : Array ℕ) (base : ℕ) :
    copy bank a base = ⟨writeBank bank a base,(Parser.events bank).reverse,
      2+ticks (groups N) l⟩ := by
  rw [copy,fill_eq,List.append_nil]; rfl

theorem ticks_le (N : ℕ) (l : List ℕ) : 2+ticks (groups N) l ≤ 8*flatCount N l := by
  induction l with
  | nil => exact (by decide : 2+5 ≤ 8*1)
  | cons t l ih =>
    rw [ticks,flatCount,Nat.mul_add (groups N ^ l.length),Nat.mul_add (groups N ^ l.length),
      ← Nat.mul_assoc (groups N ^ l.length) 6,Nat.mul_comm (groups N ^ l.length) 6,
      Nat.mul_assoc 6]
    omega

/-- Total row-loop iterations, for the closed accounting identity only. -/
def parents (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | _::ls => k^ls.length + parents k ls

private theorem counts (N : ℕ) (l : List ℕ) :
    flatCount N l = 1+2*l.length+2*parents (groups N) l+lookups N l ∧
    2+ticks (groups N) l = 7+13*l.length+14*parents (groups N) l+6*lookups N l := by
  induction l with
  | nil => simp [flatCount,ticks,parents,lookups]
  | cons t l ih =>
    simp only [flatCount,ticks,parents,lookups,List.length_cons,pow_succ,
      Nat.mul_add (groups N ^ l.length),← Nat.mul_assoc (groups N ^ l.length) 6,
      Nat.mul_comm (groups N ^ l.length) 6,Nat.mul_assoc 6]
    constructor <;> omega

/-- Exact operation counts at an arbitrary offset in a supplied RAM.
    S, P and C count stages, parents and children respectively. -/
theorem copy_counts (bank : Bank N l) (a : Array ℕ) (base : ℕ)
    (room : base+flatCount N l ≤ a.size) :
    let s := copy bank a base
    let S := l.length
    let P := parents (groups N) l
    let C := lookups N l
    s.rev.reverse = Parser.events bank ∧ s.dest.writes = s.rev.length ∧
      s.dest.next = base+s.dest.writes ∧ s.dest.writes = 1+2*S+2*P+C ∧
      s.steps = 7+13*S+14*P+6*C ∧ s.steps ≤ 8*s.dest.writes := by
  obtain ⟨_,_,ptr,stores,_⟩ := writeBank_spec bank a base room
  obtain ⟨words,time⟩ := counts N l
  rw [copy_eq]
  dsimp only
  rw [List.reverse_reverse,stores,ptr,List.length_reverse,← List.length_map (f := Prod.snd),
    Parser.events_words,(flatCount_spec bank).1]
  exact ⟨rfl,rfl,rfl,words,time,ticks_le N l⟩

/-- Recover the *whole* padded reservation, not just the payload. Read
    one actual row-array size per layer. Charge branch, size load, three
    products, three additions, link advance and transfers (twelve units);
    terminal branch and addition at the seed. Tail call with a running
    exclusive end, so no reversed pass or stack of counts is needed. -/
def reserve (k : ℕ) : {l : List ℕ} → Bank N l → ℕ → ℕ → ℕ × ℕ
  | [], .seed _, n, t => (n+32,t+2)
  | _::_, .layer _ _ ps old, n, t =>
    let p := ps.toArray.size
    reserve k old (n+32+8*p+2*(p*k)) (t+12)

theorem reserve_eq (bank : Bank N l) (n t : ℕ) :
    reserve (groups N) bank n t = (n + bankWords bank,t + 12*l.length + 2) := by
  induction bank generalizing n t with
  | seed => simp [reserve,bankWords]
  | layer u w ps old ih =>
    rw [reserve,ih]
    simp only [Vector.size_toArray,Vector.size,bankWords,List.length_cons,Nat.mul_succ,Prod.mk.injEq]
    exact ⟨by omega,by omega⟩

/-- Every loop limit and each intermediate of the reservation scan fits
    under the final end. In particular, the products do not wrap before
    the address addition. Vector indices include the final exit test. -/
def Within (k limit : ℕ) : {l : List ℕ} → Bank N l → ℕ → Prop
  | [], .seed _, n => n+32 ≤ limit
  | _::_, .layer _ _ ps old, n =>
    let p := ps.toArray.size
    let next := n+32+8*p+2*(p*k)
    p ≤ limit ∧ k ≤ limit ∧ p*k ≤ limit ∧ next ≤ limit ∧ Within k limit old next

theorem within (bank : Bank N l) (n limit : ℕ) (room : n+bankWords bank ≤ limit) :
    Within (groups N) limit bank n := by
  induction bank generalizing n with
  | seed => exact room
  | @layer t l u w ps old ih =>
    have hp : 0 < groups N ^ l.length := Nat.pow_pos (Nat.two_pow_pos _)
    have h := Nat.le_mul_of_pos_left (groups N) hp
    simp only [Within,Vector.size_toArray,bankWords,Vector.size] at room ⊢
    exact ⟨by omega,by omega,by omega,by omega,ih _ (by omega)⟩

/-- Tail zeroing loop on a fresh reservation. Test, store, advance,
    decrement; one final test. A push consumes the next reserved slot. -/
def zero : ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | 0, a, t => (a,t+1)
  | n+1, a, t => zero n (a.push 0) (t+4)

private theorem zero_eq (n : ℕ) (a : Array ℕ) (t : ℕ) :
    zero n a t = ((a.toList ++ List.replicate n 0).toArray,t+4*n+1) := by
  induction n generalizing a t with
  | zero => simp [zero]
  | succ n ih =>
    rw [zero,ih,Array.toList_push,List.append_assoc,List.replicate_succ,Nat.mul_succ]
    exact Prod.ext rfl (by dsimp; omega)

def blank (n : ℕ) := zero n (Array.emptyWithCapacity n) 2

theorem blank_eq (n : ℕ) : blank n = (Array.replicate n 0,3+4*n) := by
  rw [blank,zero_eq]
  apply Prod.ext
  · apply Array.toList_inj.mp
    rw [List.toList_toArray,Array.toList_replicate]; rfl
  · dsimp; omega

/-- The copy starts only after reservation and clearing. The reservation
    counter starts with two transfers for the link and base. -/
def assemble (k base : ℕ) (bank : Bank N l) : Work :=
  let z := reserve k bank base 2
  let a := blank z.1
  (copy bank a.1 base).tick (z.2+a.2)

theorem assemble_eq (bank : Bank N l) (base : ℕ) :
    let n := base+bankWords bank
    assemble (groups N) base bank =
      ⟨writeBank bank (Array.replicate n 0) base,(Parser.events bank).reverse,
        2+ticks (groups N) l + (4+12*l.length+(3+4*n))⟩ := by
  dsimp only [assemble]
  rw [reserve_eq,blank_eq,copy_eq,Work.tick]
  exact congrArg (Work.mk _ _) (by dsimp; omega)

private theorem link_count (N : ℕ) (l : List ℕ) : 1+l.length ≤ flatCount N l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih => rw [List.length_cons,flatCount]; omega

/-- With records available, the entire cost beyond four operations per
    reserved cell is at most twenty operations per payload word. -/
theorem assemble_bound (bank : Bank N l) (base : ℕ) :
    (assemble (groups N) base bank).steps ≤ 4*(base+bankWords bank)+20*flatCount N l := by
  have links := link_count N l
  have time := ticks_le N l
  rw [assemble_eq]
  dsimp only
  omega

/-- Start from N. Pay separately for layout (even its synthesis pass),
    synthesis of the inputs to the address compiler and the actual run
    generating the linked stage records. No accounting fields are read
    except to accumulate the observed clocks. -/
def make (N : ℕ) : Work :=
  let z := Layout.setup N
  let r := synthesize N
  let p := r.value
  let s := run N p.size.seed p.stages
  (assemble p.header.k z.value.base s.bank).tick (z.steps+r.steps+s.steps)

theorem make_eq (large : 16 ≤ depth N) :
    let bank := (compile N (plan N)).bank
    let n := wordSlots N
    let s := run N (measure N (plan N)).seed (plan N)
    make N = ⟨writeBank bank (Array.replicate n 0) (bankBase N),
      (Parser.events bank).reverse,
      2+ticks (groups N) (plan N) + (4+12*(plan N).length+(3+4*n)) +
        ((Layout.setup N).steps+(synthesize N).steps+s.steps)⟩ := by
  dsimp only [make]
  rw [(Layout.setup_spec large).1,synthesize_eq large,← bankBase_eq large]
  simp only [compile,assemble_eq,Work.tick]

theorem make_bound (large : 16 ≤ depth N) : (make N).steps ≤ 2^13*N^8 := by
  have hs := (Layout.setup_spec large).2.1
  have hp := (synthesize_spec large).2.1
  have hr := (compile_spec large).2.2.2.1
  change (measure N (plan N)).steps + (run N (measure N (plan N)).seed (plan N)).steps ≤
    160*N at hr
  have nz : N ≠ 0 := by have := base_size large; omega
  have d := Nat.log_lt_self 2 nz
  have n := Nat.le_self_pow (by decide : 8 ≠ 0) N
  have size := (storage_spec large).1
  have f := (flatCount_spec (compile N (plan N)).bank).2
  have q := (lookup_bound large (l := plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have w := (bit_scale large).2.2
  have a := assemble_bound (compile N (plan N)).bank (bankBase N)
  rw [assemble_eq,bankBase_eq large] at a
  rw [make_eq large]
  dsimp only at a ⊢
  omega

/-- Address and alphabet checks for the generated workspace. Even the
    one-past counters fit; the equality of attempts and successful writes
    rules out any skipped transfer. Every stored word is at the position
    of its tagged transfer, not just somewhere in the reserved segment. -/
theorem make_spec (large : 16 ≤ depth N) :
    let p := (synthesize N).value
    let bank := (compile N (plan N)).bank
    let m := make N
    let a := m.dest.data
    let es := m.rev.reverse
    let base := bankBase N
    Within p.header.k a.size bank base ∧ a.size = wordSlots N ∧ a.size < 2^p.header.wordBits ∧
      es = Parser.events bank ∧ m.dest.writes = es.length ∧
      m.dest.writes = flatCount N (plan N) ∧ m.dest.next = base+m.dest.writes ∧
      m.dest.next ≤ a.size ∧
      (∀ i < es.length, base+i < a.size ∧ a[base+i]? = (es.map Prod.snd)[i]? ∧
        atWord a (base+i) < 2^p.header.wordBits) ∧
      (∀ x ∈ es.map Prod.snd, x < 2^p.header.wordBits) ∧ m.steps ≤ 2^13*N^8 := by
  let bank := (compile N (plan N)).bank
  let blankRam := Array.replicate (wordSlots N) 0
  have allocated : blankRam.size = wordSlots N := Array.size_replicate
  have room : bankBase N + flatCount N (plan N) ≤ blankRam.size := by
    rw [allocated,← bankBase_eq large,← (flatCount_spec bank).1]
    exact Nat.add_le_add_left (flatWords_fit bank) _
  have T := Systematic.full (build N).1 (valid large).le
  have fit : ∀ x ∈ flatWords bank, x < 2^(2*groups N+1) := by
    simpa using (compiled_flat_bank large T (fun _ => false)).2.2.1
  have len : (Parser.events bank).length = flatCount N (plan N) := by
    rw [← List.length_map (f := Prod.snd),Parser.events_words,(flatCount_spec bank).1]
  obtain ⟨_,size,ptr,count,fields,_⟩ := writeBank_spec bank blankRam (bankBase N) room
  have time := make_bound large
  rw [make_eq large] at time ⊢
  rw [synthesize_eq large]
  dsimp only
  rw [List.reverse_reverse,size,allocated,count,ptr,len,Parser.events_words]
  refine ⟨within bank _ _ (bankBase_eq large).le, rfl,(storage_spec large).2.1,
    rfl,rfl,rfl,rfl,room.trans_eq allocated,fun i hi => ?_,fit,time⟩
  obtain ⟨addr,field⟩ := fields i (by rw [count]; exact hi)
  have good : i < (flatWords bank).length := by rw [(flatCount_spec bank).1]; exact hi
  refine ⟨addr.trans_eq allocated,field,?_⟩
  rw [atWord,field,List.getElem?_eq_getElem good]
  exact fit _ (List.getElem_mem good)

/-- Extra port and consumer work on the actual converted index; a rejected
    index performs neither the handoff nor the reverse scan. -/
def continuation (large : 16 ≤ depth N) (xs : List Bool) (m : Work) : ℕ :=
  let p := (synthesize N).value
  match (convert p.tapeBits xs).value with
  | none => 0
  | some input =>
    let T := Systematic.full (build N).1 (valid large).le
    let o := ReverseDecode.fromPort T (read input) Prod.snd m.rev.reverse m.dest.data
      (Layout.setup N).value.base p.stages
    o.steps+o.value.out.steps

theorem continuation_le (large : 16 ≤ depth N) (xs : List Bool) :
    continuation large xs (make N) ≤ 1024*N := by
  obtain ⟨_,size,_,tags,_⟩ := make_spec large
  unfold continuation
  dsimp only
  split
  · exact Nat.zero_le _
  next input _ =>
    have words := congrArg (List.map Prod.snd) tags
    rw [Parser.events_words] at words
    exact (ReverseDecode.compiled_port large (Systematic.full (build N).1 (valid large).le)
      (read input) Prod.snd _ words _ size).2.2.2.2.2.2.2.trans
        (Nat.mul_le_mul_left _ (bit_scale large).2.2)

/-- Retain the full original charge (including its compiler and
    consumer), paying again for all writer work and the continuation.
    This is word-operation accounting, not a sequential simulation. -/
theorem combined_bound (large : 16 ≤ depth N) (xs : List Bool) :
    let w := (synthesize N).value.header.wordBits
    (fromBinary large xs).2 + w * (Parser.budgetSteps N +
      ((make N).steps + continuation large xs (make N))) ≤ 2^43*N^8*(Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  have old := (fromBinary_spec large xs).2.2.2.2.1
  have wide : (synthesize N).value.header.wordBits ≤ 4097*d := (fromBinary_spec large xs).2.2.2.1
  have n := Nat.le_self_pow (by decide : 8 ≠ 0) N
  have pos : N^8 ≤ N^8*d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have extra : (make N).steps + continuation large xs (make N) ≤ (2^13+1024)*(N^8*d) := by
    have := make_bound large
    have := continuation_le large xs
    omega
  dsimp only
  rw [Nat.mul_add]
  refine (Nat.add_le_add old (Nat.add_le_add (Parser.bit_bound large)
    (Nat.mul_le_mul wide extra))).trans ?_
  calc
    _ = (2^33+2^42+4097*(2^13+1024))*N^8*d^2 := by unfold d; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- From N, including allocation and generation. Pack only the actual
    physical cells. The parser emits exactly the observed writer tags
    and values, and the reverse consumer reuses the same RAM after packing.
    The remaining bit suffix includes the unused zero-filled reservation. -/
theorem generated_binary (large : 16 ≤ depth N) (xs tail : List Bool) :
    let p := (synthesize N).value
    let w := p.header.wordBits
    let m := make N
    let a := m.dest.data
    let es := m.rev.reverse
    let rest := flatBits w (List.replicate (a.size-m.dest.next) 0) ++ tail
    ∃ bits,
      Packing.Trace w (.read a.toList) (Packing.cost w a.size) bits ∧
      Layout.Run N (bits ++ tail) (Layout.budgetSteps N) (some (es.map Prod.snd,rest)) ∧
      Parser.Trace w p.header.k (.atPC (.init p.stages) (es.map Prod.snd))
        (Parser.cost p.header.k p.stages.length) (some (es,[])) ∧
      ReverseDecode.binary large xs es a = (fromBinary large xs).1.map (fun y => (y.1,y.2.toArray)) ∧
      (fromBinary large xs).2 + w * (Parser.budgetSteps N +
        (m.steps+continuation large xs m)) ≤ 2^43*N^8*(Nat.log 2 N+1)^2 := by
  intro p w m a es rest
  obtain ⟨_,size,_,tags,_,_,_,_,_,fit,_⟩ := make_spec large
  have words : es.map Prod.snd = flatWords (compile N (plan N)).bank := by
    rw [show es = _ from tags,Parser.events_words]
  let ram := Array.replicate (wordSlots N) 0
  obtain ⟨bits,pack,layout,_⟩ := Packing.written large
    (Systematic.full (build N).1 (valid large).le) (fun _ => false) ram Array.size_replicate tail
  refine ⟨bits,?_,?_,?_,?_,combined_bound large xs⟩
  · unfold a m
    rw [size,make_eq large]
    exact pack
  · rw [words]
    unfold rest a m
    rw [size,make_eq large]
    simpa only [ram,Array.toList_replicate,List.drop_replicate] using layout
  · rw [words] at fit ⊢
    unfold es p w
    rw [tags,synthesize_eq large]
    simpa only [List.append_nil] using (Parser.success (compile N (plan N)).bank [] fit).2
  · unfold es
    rw [tags]
    exact ReverseDecode.binary_eq large xs _ size

/-- Direct indexed result of the continuation on the trace above. In
    particular wrong lengths are rejected, not silently padded. -/
theorem binary_result (large : 16 ≤ depth N) (xs : List Bool) :
    let m := make N
    let o := ReverseDecode.binary large xs m.rev.reverse m.dest.data
    if h : xs.length = indexBits N (plan N) then
      let t := emitTerm N large (index N xs h)
      ∃ y, o = some y ∧ (y.1,y.2.map readBack) = (t.1,t.2.1.toArray) ∧
        y.2.size = groups N ^ (plan N).length ∧
        ∀ j : Fin y.2.size, y.2[j.val].size = Nat.log 2 N+1
    else o = none := by
  obtain ⟨_,_,_,_,out,_⟩ := generated_binary large xs []
  have correct := (fromBinary_spec large xs).1
  dsimp only
  rw [out]
  split
  next h =>
    rw [dite_eq_left h] at correct
    obtain ⟨y,hy,eq,size,width⟩ := correct
    rw [hy]
    refine ⟨_,rfl,?_,?_,?_⟩
    · simpa only [Vector.toArray_map] using eq
    · simpa only [Vector.size_toArray,Vector.size] using size
    · intro j
      exact width ⟨j.val,by simpa only [Vector.size_toArray,Vector.size] using j.isLt⟩
  next h =>
    rw [dite_eq_right h] at correct
    rw [correct.1]; rfl

end WriterCharge
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

module
public import DecoderParser

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace ReverseDecode

variable {N k p e t u w : ℕ} {l : List ℕ}

/- `e` is the first word of the part already consumed. Each iteration
   backs up over exactly one layer and scans its two columns of shared
   pointers before the child pointers. Nothing here requires a table of
   offsets, a vector of Parent records or an inverse serialization. -/
def span (k p : ℕ) := 2 + p*(k+2)
def header (k p e : ℕ) := e - span k p
def rowAddr (k z i : ℕ) := z + 2 + i*(k+2)

theorem address_bounds (hp : 0 < p) (room : span k p ≤ e) :
    let z := header k p e
    z + span k p = e ∧ z+1 < e ∧ k+2 ≤ e ∧ p*k ≤ e ∧
      ∀ i < p, let r := rowAddr k z i
               z+2 ≤ r ∧ r+1 < e ∧ r+2+k ≤ e ∧
               ∀ j < k, r+2+j < e ∧ i*k+j < p*k := by
  intro z
  have back : z + span k p = e := Nat.sub_add_cancel room
  have stride := Nat.le_mul_of_pos_left (k+2) hp
  have count := Nat.mul_le_mul_left p (show k ≤ k+2 by omega)
  unfold span at room back ⊢
  refine ⟨back, by omega, by omega, by omega, fun i hi => ?_⟩
  have endRow := Nat.mul_le_mul_right (k+2) hi
  have endKids := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at endRow endKids
  dsimp only [rowAddr]
  exact ⟨by omega, by omega, by omega, fun j hj => ⟨by omega, by omega⟩⟩

private theorem word (pre xs : List ℕ) (i : ℕ) :
    atWord (pre ++ xs).toArray (pre.length+i) = xs[i]?.getD 0 := by
  rw [atWord,List.getElem?_toArray,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

/-- Endpoint supplied as the exclusive end of the staged payload. -/
theorem seed_word (pre tail : List ℕ) (x : ℕ) :
    let a := (pre ++ x::tail).toArray
    let n := pre.length+1
    0 < n ∧ n ≤ a.size ∧ n-1 = pre.length ∧ atWord a (n-1) = x := by
  have h := word pre (x::tail) 0
  simp only [Nat.add_zero] at h
  exact ⟨by omega, by simp, rfl, h⟩

private theorem row_words (pre tail : List ℕ) (ps : List (Parent N)) (i : ℕ)
    (hi : i < ps.length) :
    let a := (pre ++ (ps.flatMap record ++ tail)).toArray
    let r := pre.length + i*(groups N+2)
    atWord a r = ps[i].rank ∧ atWord a (r+1) = ps[i].slot ∧
      ∀ j : Group N, atWord a (r+2+j.val) = ps[i].low[j.val] := by
  induction ps generalizing pre i with
  | nil => contradiction
  | cons q ps ih =>
    simp only [List.flatMap_cons,List.append_assoc (record q)]
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero,List.getElem_cons_zero]
      refine ⟨?_, ?_, fun j => ?_⟩
      · simpa [record] using word pre (record q ++ (ps.flatMap record ++ tail)) 0
      · rw [word]; simp [record]
      · rw [Nat.add_assoc,word]
        simp [record,Nat.add_comm 2 j.val,List.getElem?_append_left
          (show j.val < q.low.toList.length by simp)]
    | succ i =>
      have h := ih (pre ++ record q) i (by simpa using hi)
      rw [List.append_assoc,List.length_append,
        show (record q).length = groups N+2 by simp [record]] at h
      simp only [List.getElem_cons_succ,Nat.succ_mul,Nat.add_comm (i * _),← Nat.add_assoc]
      exact h

def blockWords (u w : ℕ) (ps : Vector (Parent N) p) := u :: w :: ps.toList.flatMap record

theorem block_length (ps : Vector (Parent N) p) :
    (blockWords u w ps).length = span (groups N) p := by
  have one (q : Parent N) : (record q).length = groups N+2 := by simp [record]
  simp only [blockWords,List.length_cons,List.length_flatMap,one,List.map_const',
    List.sum_replicate_nat,Vector.length_toList,span]
  omega

/-- The actual fields of a layer, at its backwards-computed addresses.
    The exclusive bound `e` also holds if the older suffix is empty. -/
theorem layer_words (pre tail : List ℕ) (ps : Vector (Parent N) p) :
    let a := (pre ++ (blockWords u w ps ++ tail)).toArray
    let e := (pre ++ blockWords u w ps).length
    let z := header (groups N) p e
    span (groups N) p ≤ e ∧ e ≤ a.size ∧ z = pre.length ∧
      atWord a z = u ∧ atWord a (z+1) = w ∧
      ∀ i : Fin p, let r := rowAddr (groups N) z i.val
                   atWord a r = ps[i.val].rank ∧ atWord a (r+1) = ps[i.val].slot ∧
                   ∀ j : Group N, atWord a (r+2+j.val) = ps[i.val].low[j.val] := by
  simp only [List.length_append, List.size_toArray,block_length,header,Nat.add_sub_cancel]
  refine ⟨by omega,by omega,trivial,?_,?_,fun i => ?_⟩
  · simpa [blockWords] using word pre (blockWords u w ps ++ tail) 0
  · rw [word]; simp [blockWords]
  · have h := row_words (pre ++ [u,w]) tail ps.toList i.val (by simp)
    simpa only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
      List.cons_append,List.nil_append,Vector.getElem_toList,blockWords,rowAddr] using h

/- A clock for the flat access layer only. The consumer's separate bit,
   column and literal counters are unchanged. `arith` charges one scalar
   operation; `probe` charges one bank read. Neither the clocks nor sums
   observing the vector loops are machine registers or extra passes. -/
structure Job (α : Type) where
  value : α
  probes : ℕ
  steps : ℕ

instance : Pure Job where
  pure x := ⟨x,0,0⟩

instance : Bind Job where
  bind x f :=
    let y := f x.value
    ⟨y.value,x.probes+y.probes,x.steps+y.steps⟩

private theorem bind_eq {α β : Type} (x : Job α) (f : α → Job β) :
    x >>= f = (⟨(f x.value).value,x.probes+(f x.value).probes,
      x.steps+(f x.value).steps⟩ : Job β) := rfl

private theorem pure_eq {α : Type} (x : α) : (pure x : Job α) = ⟨x,0,0⟩ := rfl

def arith (x : ℕ) : Job ℕ := ⟨x,0,1⟩
def probe (a : Array ℕ) (i : ℕ) : Job ℕ := ⟨atWord a i,1,1⟩

/-- Initialization and final test plus one test and increment per body.
    The data here are consumer temporaries or outputs, not bank copies. -/
def visit {α : Type} (n : ℕ) (body : Fin n → Job α) : Job (Vector α n) :=
  let v := Vector.ofFn body
  ⟨v.map Job.value, ∑ i : Fin n, v[i.val].probes,
    2 + ∑ i : Fin n, (v[i.val].steps+2)⟩

theorem visit_eq {α : Type} {n r c : ℕ} {f : Fin n → Job α} {g : Fin n → α}
    (h : ∀ i, f i = ⟨g i,r,c⟩) :
    visit n f = ⟨Vector.ofFn g,n*r,2+n*(c+2)⟩ := by
  simp only [visit,Vector.getElem_ofFn,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Job.mk.injEq]
  refine ⟨?_,trivial,trivial⟩
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map,Vector.getElem_ofFn,h]

structure Frame where
  e : ℕ
  p : ℕ
  out : Consumer.Result p

def start (b : ℕ → Bool) (a : Array ℕ) (n : ℕ) : Job Frame := do
  let e ← arith (n-1)
  let seed ← probe a e
  let c := b seed
  return ⟨e,1,⟨(c,Vector.ofFn fun _ => c.toNat),1,0,1⟩⟩

/-- Read only the two shared pointers here. No low-pointer vector is
    fetched or built. The body after the probes is `Consumer.prepareRow`
    specialized to these two scalar arguments. -/
def parent (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (base stride w : ℕ)
    (prev : Vector ℕ p) (i : Fin p) : Job Consumer.Shared := do
  let off ← arith (i.val*stride)
  let r ← arith (base+off)
  let rankPtr ← probe a r
  let next ← arith (r+1)
  let slotPtr ← probe a next
  let slot := Consumer.load b slotPtr w
  let rank := Consumer.load b rankPtr (groups N-labels N)
  let q := Consumer.siblings T prev[i.val] rank.1
  return ⟨slot.1,q.1,slot.2+rank.2,q.2⟩

def splitIndex (p k : ℕ) (x : Fin (p*k)) : Job (Fin p × Fin k) :=
  ⟨finProdFinEquiv.symm x,0,2⟩

def visitProduct {α : Type} (p k : ℕ) (body : Fin (p*k) → Job α) : Job (Vector α (p*k)) :=
  let n := arith (p*k)
  let r := visit n.value body
  {r with steps := n.steps+r.steps}

/-- Quotient and remainder by the group count locate the cache entry
    and child. The child loop makes exactly one bank read per output. -/
def kid (N : ℕ) (b : ℕ → Bool) (a : Array ℕ) (base stride u : ℕ)
    (shared : Vector Consumer.Shared p) (x : Fin (p * groups N)) : Job (ℕ × ℕ) := do
  let ij ← splitIndex p (groups N) x
  let off ← arith (ij.1.val*stride)
  let r ← arith (base+off)
  let lows ← arith (r+2)
  let addr ← arith (lows+ij.2.val)
  let ptr ← probe a addr
  let s := shared[ij.1.val]
  let low := Consumer.load b ptr u
  return (Consumer.combine u (N := N) ij.2 s.slot low.1 (s.pattern.testBit ij.2.val),low.2)

def advance (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (s : Frame) :
    Job Frame := do
  let d ← arith (groups N+2)
  let m ← arith (s.p*d)
  let size ← arith (2+m)
  let z ← arith (s.e-size)
  let u ← probe a z
  let next ← arith (z+1)
  let w ← probe a next
  let base ← arith (z+2)
  let tmp ← visit s.p (parent T b a base d w s.out.value.2)
  let out ← visitProduct s.p (groups N) (kid N b a base d u tmp)
  return ⟨z,s.p*groups N,⟨(s.out.value.1,out.map Prod.fst),
    s.out.reads + (∑ i : Fin tmp.size, tmp[i.val].reads) + ∑ j : Fin out.size, out[j.val].2,
    s.out.columns + ∑ i : Fin tmp.size, tmp[i.val].columns,
    s.out.writes + out.size⟩⟩

/-- One link test and move, regardless of the link's numerical label. -/
def tick (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (s : Job Frame) : Job Frame :=
  let y := advance T b a s.value
  ⟨y.value,s.probes+y.probes,s.steps+y.steps+2⟩

/-- `n` is the end pointer from staging, not an exponent or a suffix
    length. One initial parent assignment and a final link test. -/
def decode (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (n : ℕ)
    (links : List ℕ) : Job Frame :=
  links.foldl (fun s _ => tick T b a s) (let x := start b a n; {x with steps := x.steps+2})

theorem decode_cons (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (n : ℕ) :
    decode T b a n (t::l) = tick T b a (decode T b a n l) := by
  let f := fun (s : Job Frame) (_ : ℕ) => tick T b a s
  have comm (s : Job Frame) : l.foldl f (tick T b a s) = tick T b a (l.foldl f s) := by
    induction l generalizing s with
    | nil => rfl
    | cons _ _ ih => exact ih (tick T b a s)
  exact comm _

/-- Each stage costs nine setup operations, two loop initializations
    and exits, seven per shared entry and nine per child. -/
def stageSteps (k p : ℕ) := 13 + p*7 + (p*k)*9

private theorem advance_eq (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (pre tail : List ℕ) (ps : Vector (Parent N) (groups N ^ l.length)) (old : Bank N l) :
    let a := (pre ++ (blockWords u w ps ++ tail)).toArray
    let p := groups N ^ l.length
    let s := Frame.mk (pre ++ blockWords u w ps).length p (Consumer.consume T b old)
    advance T b a s =
      ⟨⟨pre.length,p*groups N,Consumer.consume T b (.layer (t := t) u w ps old)⟩,
        span (groups N) p,stageSteps (groups N) p⟩ := by
  intro a p s
  let z := header (groups N) p s.e
  obtain ⟨_,_,hz,hu,hw,hrow⟩ := layer_words (u := u) (w := w) pre tail ps
  change z = pre.length at hz
  change atWord a z = u at hu
  change atWord a (z+1) = w at hw
  let d := groups N+2
  let tmp := Vector.ofFn fun i : Fin p =>
    Consumer.prepareRow T b w ps[i.val] s.out.value.2[i.val]
  have share : visit p (parent T b a (z+2) d w s.out.value.2) =
      ⟨tmp,p*2,2+p*(5+2)⟩ := by
    apply visit_eq
    intro i
    let r := rowAddr (groups N) z i.val
    have hr : atWord a r = ps[i.val].rank := (hrow i).1
    have hs : atWord a (r+1) = ps[i.val].slot := (hrow i).2.1
    unfold r rowAddr at hr hs
    unfold d
    simp only [parent,bind_eq,pure_eq,arith,probe,hr,hs]
    rfl
  let children := Vector.ofFn fun x : Fin (p*groups N) =>
    let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
    Consumer.child b u ps[ij.1.val] tmp[ij.1.val] ij.2
  have kids : visit (p*groups N) (kid N b a (z+2) d u tmp) =
      ⟨children,p*groups N*1,2+p*groups N*(7+2)⟩ := by
    apply visit_eq
    intro x
    let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
    have hl : atWord a (rowAddr (groups N) z ij.1.val+2+ij.2.val) = ps[ij.1.val].low[ij.2.val] :=
      (hrow ij.1).2.2 ij.2
    unfold rowAddr ij at hl
    unfold d
    simp only [kid,bind_eq,pure_eq,arith,probe,splitIndex,hl]
    rfl
  unfold d at share kids
  unfold z header span at share kids hu hw hz
  rw [advance]
  dsimp only [s] at share kids hu hw hz ⊢
  simp only [bind_eq,pure_eq,arith,probe,hu,hw,share,visitProduct,kids]
  simp only [hz,Consumer.consume]
  rw [Job.mk.injEq]
  exact ⟨rfl,by rw [span,Nat.mul_add,Nat.mul_one]; omega,by unfold stageSteps; omega⟩

/-- A proof-only clock; the executable fold never computes powers. -/
def accessSteps (k : ℕ) : List ℕ → ℕ
  | [] => 4
  | _::l => accessSteps k l + stageSteps k (k^l.length) + 2

theorem access_le (N : ℕ) (l : List ℕ) : accessSteps (groups N) l ≤ 9*flatCount N l := by
  induction l with
  | nil => exact (by decide : 4 ≤ 9*1)
  | cons t l ih =>
    rw [accessSteps,stageSteps,flatCount,Nat.mul_add (groups N ^ l.length)]
    omega

theorem decode_length (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (n : ℕ)
    {xs ys : List ℕ} (h : xs.length = ys.length) :
    decode T b a n xs = decode T b a n ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => rw [decode_cons,decode_cons,ih (Nat.succ.inj h)]

/-- Every proper prefix of the link scan leaves a complete next block
    below the cursor. Together with `address_bounds` this certifies every
    probe and intermediate address, without assuming anything of the bits. -/
def Safe (T : OrderedFiber.Table N) (b : ℕ → Bool) (a : Array ℕ) (n : ℕ)
    (links : List ℕ) : Prop :=
  0 < n ∧ n ≤ a.size ∧ ∀ xs : List ℕ, xs.length < links.length →
    let s := (decode T b a n xs).value
    0 < s.p ∧ span (groups N) s.p ≤ s.e ∧ s.e < n

/-- Arbitrary placement. The endpoint and the stage links are the only
    shape inputs; the beginning of the segment is an output. -/
theorem decode_segment (T : OrderedFiber.Table N) (b : ℕ → Bool) (bank : Bank N l)
    (pre tail : List ℕ) :
    let a := (pre ++ (flatWords bank ++ tail)).toArray
    let n := pre.length + flatCount N l
    Safe T b a n l ∧ decode T b a n l =
      ⟨⟨pre.length,groups N ^ l.length,Consumer.consume T b bank⟩,flatCount N l,
        accessSteps (groups N) l⟩ := by
  induction bank generalizing pre with
  | seed x =>
    obtain ⟨pos,cap,_,hw⟩ := seed_word pre tail x
    refine ⟨⟨pos,cap,fun xs hx => by simp at hx⟩,?_⟩
    simp only [flatWords,List.cons_append,List.nil_append,decode,List.foldl_nil,flatCount,start,
      bind_eq,pure_eq,arith,probe,hw]
    rfl
  | @layer t l u w ps old ih =>
    let seg := blockWords u w ps
    let a := (pre ++ (seg ++ (flatWords old ++ tail))).toArray
    let n := (pre ++ seg).length + flatCount N l
    have he : pre.length + flatCount N (t::l) = n := by
      unfold n seg
      rw [List.length_append,block_length,flatCount,span,Nat.add_assoc pre.length]
    have ha : (pre ++ (flatWords (Bank.layer (t := t) u w ps old) ++ tail)).toArray = a := by
      unfold a seg
      simp only [flatWords,blockWords,List.cons_append,List.append_assoc]
    have h := ih (pre ++ seg)
    rw [List.append_assoc] at h
    obtain ⟨⟨pos,cap,good⟩,run⟩ := h
    dsimp only
    rw [ha,he]
    change decode T b a n l = _ at run
    refine ⟨⟨pos,cap,fun xs hx => ?_⟩,?_⟩
    · by_cases short : xs.length < l.length
      · exact good xs short
      rw [List.length_cons] at hx
      rw [decode_length T b a n (show xs.length = l.length by omega),run]
      have nz : 0 < flatCount N l := by cases l <;> rw [flatCount] <;> omega
      dsimp only [n,seg]
      rw [List.length_append,block_length]
      exact ⟨Nat.pow_pos (Nat.two_pow_pos _),by omega,by omega⟩
    · rw [decode_cons,run,tick]
      have step := advance_eq (t := t) (u := u) (w := w) T b pre (flatWords old ++ tail) ps old
      dsimp only at step ⊢
      unfold a seg
      rw [step,flatCount,accessSteps]
      rw [Nat.add_comm (flatCount N l)]
      rfl

theorem decode_flat (T : OrderedFiber.Table N) (b : ℕ → Bool) (bank : Bank N l) :
    let a := (flatWords bank).toArray
    Safe T b a a.size l ∧ decode T b a a.size l =
      ⟨⟨0,groups N ^ l.length,Consumer.consume T b bank⟩,flatCount N l,
        accessSteps (groups N) l⟩ := by
  simpa only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add,
    List.size_toArray,(flatCount_spec bank).1] using decode_segment T b bank [] []

/-- Start at the actual one-past cursor of a writer, not at the end
    of the reservation. No conversion to a flat array in this call. -/
theorem decode_written (T : OrderedFiber.Table N) (b : ℕ → Bool) (bank : Bank N l)
    (a : Array ℕ) (base : ℕ) (room : base + flatCount N l ≤ a.size) :
    let r := writeBank bank a base
    Safe T b r.data r.next l ∧ decode T b r.data r.next l =
      ⟨⟨base,groups N ^ l.length,Consumer.consume T b bank⟩,r.writes,
        accessSteps (groups N) l⟩ := by
  obtain ⟨data,_,ptr,stores,_⟩ := writeBank_spec bank a base room
  have pre : (a.toList.take base).length = base := List.length_take_of_le (by simp; omega)
  dsimp only
  rw [data,ptr,stores]
  simpa only [pre] using decode_segment T b bank (a.toList.take base)
    (a.toList.drop (base+flatCount N l))

/- For a sequential (possibly tagged) output port rather than a RAM
   view, count the handoff explicitly. `field` is the word projection,
   e.g. `Prod.snd`; its evaluation is included in a word transfer for
   such ports, not for an arbitrary computation. `probes` here counts
   port reads. Reserve a test, transfer, advance, destination check,
   store and increment per item. The two fixed units initialize the
   cursor and pay for the final test. The destination is supplied. -/
def buffer {α : Type} (field : α → ℕ) (xs : List α) (a : Array ℕ) (base : ℕ) :
    Job FlatWriter :=
  xs.foldl (fun s x => ⟨s.value.put (field x),s.probes+1,s.steps+6⟩) ⟨⟨a,base,0⟩,0,2⟩

private theorem buffer_eq {α : Type} (field : α → ℕ) (xs : List α)
    (a : Array ℕ) (base : ℕ) :
    buffer field xs a base =
      ⟨(xs.map field).foldl FlatWriter.put ⟨a,base,0⟩,xs.length,2+6*xs.length⟩ := by
  have h (s : Job FlatWriter) :
      xs.foldl (fun z x => ⟨z.value.put (field x),z.probes+1,z.steps+6⟩) s =
        ⟨(xs.map field).foldl FlatWriter.put s.value,s.probes+xs.length,s.steps+6*xs.length⟩ := by
    induction xs generalizing s with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      simp only [List.map_cons,List.foldl_cons,List.length_cons,Nat.mul_succ,Job.mk.injEq]
      exact ⟨trivial,by omega,by omega⟩
  simpa only [buffer,Nat.zero_add] using h ⟨⟨a,base,0⟩,0,2⟩

theorem buffer_bank {α : Type} (field : α → ℕ) (xs : List α) (bank : Bank N l)
    (words : xs.map field = flatWords bank) (a : Array ℕ) (base : ℕ) :
    buffer field xs a base =
      ⟨writeBank bank a base,flatCount N l,2+6*flatCount N l⟩ := by
  have len := congrArg List.length words
  rw [List.length_map,(flatCount_spec bank).1] at len
  have fill (s : FlatWriter) :
      (flatWords bank).foldl FlatWriter.put s = FlatWriter.fill bank s := by
    clear len words
    induction bank generalizing s with
    | seed => rfl
    | layer u w rows old ih =>
      simp only [FlatWriter.fill,flatWords,List.foldl_cons,List.foldl_append,ih,List.foldl_flatMap,
        record,Vector.foldl_toList]
      rfl
  rw [buffer_eq,words,len,fill]
  rfl

/-- No RAM view assumed for the stream. The only use of `Bank` is on
    the specification side of `buffered`; the decoder sees the final
    cursor and actual memory written by the sequential handoff. -/
def fromPort {α : Type} (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (field : α → ℕ) (xs : List α) (a : Array ℕ) (base : ℕ) (links : List ℕ) : Job Frame := do
  let r ← buffer field xs a base
  decode T b r.data r.next links

theorem buffered {α : Type} (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (field : α → ℕ) (xs : List α) (bank : Bank N l) (words : xs.map field = flatWords bank)
    (a : Array ℕ) (base : ℕ) (room : base + flatCount N l ≤ a.size) :
    let r := (buffer field xs a base).value
    let f := flatCount N l
    Safe T b r.data r.next l ∧ r.writes = f ∧
    fromPort T b field xs a base l =
      ⟨⟨base,groups N ^ l.length,Consumer.consume T b bank⟩,f+f,
        2+6*f+accessSteps (groups N) l⟩ ∧
    (fromPort T b field xs a base l).steps ≤ 2+15*f := by
  obtain ⟨safe,run⟩ := decode_written T b bank a base room
  have count := (writeBank_spec bank a base room).2.2.2.1
  simp only [fromPort,bind_eq,buffer_bank field xs bank words,run,count]
  exact ⟨safe,trivial,trivial,by have := access_le N l; omega⟩

/-- Staged words (`id`) or tagged fields (`Prod.snd`) may be written
    straight into the reserved area. For the compiled payload the handoff,
    flat access and existing consumer charge together still fit the original
    1024 units per final literal. This excludes production of the stream,
    allocation of the workspace, and serialization of the result. -/
theorem compiled_port {α : Type} (large : 16 ≤ depth N) (T : OrderedFiber.Table N)
    (b : ℕ → Bool) (field : α → ℕ) (xs : List α)
    (words : xs.map field = flatWords (compile N (plan N)).bank)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let bank := (compile N (plan N)).bank
    let z := (Layout.setup N).value
    let links := (synthesize N).value.stages
    let r := (buffer field xs a z.base).value
    let o := fromPort T b field xs a z.base links
    let W := groups N ^ (plan N).length
    Safe T b r.data r.next links ∧ r.next < 2^z.width ∧ r.writes = z.words ∧
      o = ⟨⟨z.base,W,Consumer.consume T b bank⟩,z.words+z.words,
        2+6*z.words+accessSteps (groups N) links⟩ ∧
      o.value.out.reads = indexBits N (plan N) ∧
      o.value.out.columns = lookups N (plan N) ∧
      o.value.out.writes = 1 + lookups N (plan N) ∧
      o.steps + o.value.out.steps ≤ 1024*W := by
  let bank := (compile N (plan N)).bank
  have h := Layout.setup_spec large
  have room := h.2.2.2.2
  rw [h.1,← allocated] at room
  change bankBase N + flatCount N (plan N) ≤ a.size at room
  obtain ⟨safe,stores,run,cost⟩ := buffered T b field xs bank words a (bankBase N) room
  have bound : (buffer field xs a (bankBase N)).value.next < 2^(2*groups N+1) := by
    have cap : a.size < 2^(2*groups N+1) := by rw [allocated]; exact (storage_spec large).2.1
    rw [buffer_bank field xs bank words]
    exact (writeBank_spec bank a (bankBase N) room).2.2.1.trans_lt (room.trans_lt cap)
  have counts := Consumer.layout_counts T b 0 (valid large).le (plan N)
  rw [← (compile_spec large).2.2.1] at counts
  obtain ⟨reads,cols,writes⟩ := counts
  dsimp only
  rw [h.1,synthesize_eq large]
  dsimp only
  refine ⟨safe,bound,stores,run,?_⟩
  rw [run] at cost ⊢
  dsimp only at cost ⊢
  refine ⟨reads,cols,writes,?_⟩
  obtain ⟨_,_,size,_,_,_,_,_,⟨acc⟩,_⟩ := linear_degree large
  have input : indexBits N (plan N) ≤ 80 * groups N ^ (plan N).length :=
    (acc.indexBits_bounds large size).2
  have count := (lookup_bound large (l := plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have fit := (flatCount_spec bank).2
  have pos : 0 < groups N ^ (plan N).length := Nat.pow_pos (Nat.two_pow_pos _)
  unfold bank
  rw [Consumer.Result.steps,reads,cols,writes]
  omega

/-- Consume the actual tagged port only after exact-length index conversion.
    Forget the dependent vector length, but compare all serialized bits. -/
def binary (large : 16 ≤ depth N) (xs : List Bool) (es : List Parser.Event) (a : Array ℕ) :=
  let p := (synthesize N).value
  (convert p.tapeBits xs).value.map fun input =>
    let T := Systematic.full (build N).1 (valid large).le
    let o := fromPort T (read input) Prod.snd es a (Layout.setup N).value.base p.stages
    let y := Consumer.serialize p.header.outBits o.value.out.value
    (y.1,y.2.1.toArray)

theorem binary_eq (large : 16 ≤ depth N) (xs : List Bool) (a : Array ℕ)
    (allocated : a.size = wordSlots N) :
    binary large xs (Parser.events (compile N (plan N)).bank) a =
      (fromBinary large xs).1.map (fun y => (y.1,y.2.toArray)) := by
  let T := Systematic.full (build N).1 (valid large).le
  unfold binary fromBinary
  dsimp only
  cases hc : (convert (synthesize N).value.tapeBits xs).value with
  | none => rfl
  | some input =>
    have run := (compiled_port large T (read input) Prod.snd _
      (Parser.events_words (compile N (plan N)).bank) a allocated).2.2.2.1
    dsimp only [Option.map,fromSize]
    unfold T at run
    rw [run]
    have stage : (synthesize N).value.stages = plan N := by rw [synthesize_eq large]
    have seed : (synthesize N).value.size.seed = (measure N (plan N)).seed := by rw [synthesize_eq large]
    simp only [seed, compile]
    exact congrArg (fun l =>
      let q := Addresses.run N (measure N (plan N)).seed l
      let o := Consumer.consume T (read input) q.bank
      let y := Consumer.serialize (synthesize N).value.header.outBits o.value
      some (y.1,y.2.1.toArray)) stage.symm

/-- The intermediate words and fields are not assumed to have been
    supplied. They come from the packing, layout and parser traces.
    Reuse the original allocated array as the port's destination. -/
theorem written_binary (large : 16 ≤ depth N) (xs tail : List Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let p := (synthesize N).value
    let w := p.header.wordBits
    let bank := (compile N (plan N)).bank
    let r := writeBank bank a (bankBase N)
    ∃ bits words es,
      Packing.Trace w (.read r.data.toList) (Packing.cost w (wordSlots N)) bits ∧
      Layout.Run N (bits ++ tail) (Layout.budgetSteps N)
        (some (words,flatBits w (a.toList.drop r.next) ++ tail)) ∧
      Parser.Trace w p.header.k (.atPC (.init p.stages) words)
        (Parser.cost p.header.k p.stages.length) (some (es,[])) ∧
      es.map Prod.snd = flatWords bank ∧
      binary large xs es a = (fromBinary large xs).1.map (fun y => (y.1,y.2.toArray)) := by
  obtain ⟨bits,words,pack,layout,parse,_⟩ := Parser.written large
    (Systematic.full (build N).1 (valid large).le) (fun _ => false) a allocated tail
  exact ⟨bits,words,_,pack,layout,parse,Parser.events_words _,binary_eq large xs a allocated⟩

/-- Conservative sum: keep even the original `fromBinary` charge (including
    its consumer) while adding the port, parser and consumer again. -/
theorem combined_bound (large : 16 ≤ depth N) (T : OrderedFiber.Table N)
    (b : ℕ → Bool) (xs : List Bool) (es : List Parser.Event)
    (words : es.map Prod.snd = flatWords (compile N (plan N)).bank)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let p := (synthesize N).value
    let o := fromPort T b Prod.snd es a (Layout.setup N).value.base p.stages
    (fromBinary large xs).2 + p.header.wordBits *
      (Parser.budgetSteps N + (o.steps + o.value.out.steps)) ≤
      2^43 * N^8 * (Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  let w := (synthesize N).value.header.wordBits
  let o := fromPort T b Prod.snd es a (Layout.setup N).value.base (synthesize N).value.stages
  have old := (fromBinary_spec large xs).2.2.2.2.1
  have wide : w ≤ 4097*d := (fromBinary_spec large xs).2.2.2.1
  have W := (bit_scale large).2.2
  have extra : o.steps + o.value.out.steps ≤ 1024*N :=
    (compiled_port large T b Prod.snd es words a allocated).2.2.2.2.2.2.2.trans
      (Nat.mul_le_mul_left _ W)
  have n : N ≤ N^8 := Nat.le_self_pow (by decide : 8 ≠ 0) N
  have pos : 0 < d := Nat.succ_pos _
  have gap : 1024*N ≤ 1024*(N^8*d) :=
    Nat.mul_le_mul_left _ (n.trans (Nat.le_mul_of_pos_right _ pos))
  dsimp only
  rw [Nat.mul_add]
  exact (Nat.add_le_add old (Nat.add_le_add (Parser.bit_bound large)
    (Nat.mul_le_mul wide (extra.trans gap)))).trans (by
      change 2^33*N^8*d^2 + (2^42*N^8*d^2 + 4097*d*(1024*(N^8*d))) ≤ 2^43*N^8*d^2
      calc
        _ = (2^33+2^42+4097*1024)*N^8*d^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end ReverseDecode
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

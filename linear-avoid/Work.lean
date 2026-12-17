module

public import ShortOrder

/-! Local work on a word RAM. Words hold one key or one label; a stack is a
linked list of cells. A visit is one straight-line block of register operations
(copy, field split/join, shift, mask, test, oracle call, push/pop or branch).
Packed bit strings paired with their length use shifts for cons, take and drop.
Every iteration over cells, turns or expansion steps is charged separately.
The executable timing interpreter returns the answer as well as the visits. -/
@[expose] public section
namespace LinearAvoid.Short.Work
open Path
variable {n : ℕ}

structure Run (α : Type) where
  out : α
  visits : ℕ

/-- Register widths, including the head, the counter and the tag. -/
theorem widths (n : ℕ) : n ≤ width n ∧ width n ≤ 2*n ∧ counter n ≤ width n ∧
    width n ≤ size n ∧ size n ≤ 6*n+2 := by
  have le := narrow n
  have c : counter n ≤ width n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  unfold size
  have h : width n = levels n + n := rfl
  omega

/-- The three encoding blocks make the header, the payload and their concatenation. -/
def pack : Key n (Bits n) → Run (Raw n)
  | .push d x b bs => ⟨writeKey d x b bs.length false (pad (width n) bs),3⟩
  | .merge d p t x b => ⟨writeKey d x b t true (headField p),3⟩

theorem pack_ok (k : Key n (Bits n)) : (pack k).out = encode k ∧ (pack k).visits = 3 := by
  cases k <;> exact ⟨rfl,rfl⟩

/-- Two field splits, level check, tag dispatch, payload read, validity
and bitwise round-trip comparison. Even a rejected counter is read as a field. -/
def unpack (w : Raw n) : Run (Option (Key n (Bits n))) :=
  match parse w with
  | none => ⟨none,3⟩
  | some k =>
    let u := pack k
    ⟨if Valid (width n) k ∧ u.out = w then some k else none,7+u.visits⟩

theorem unpack_ok (w : Raw n) : (unpack w).out = decode w ∧ (unpack w).visits ≤ 10 := by
  unfold unpack decode
  cases parse w with
  | none => simp
  | some k => simp [(pack_ok k).1,(pack_ok k).2]

variable (hn : 0 < n) (g : Oracle (Bits n))

def expand : ℕ → Bits n → List Bool → Run (Bits n × List Bool)
  | 0,x,v => ⟨(x,v),1⟩
  | t+1,x,v =>
    let y := g x
    let u := expand t y.1 (y.2::v)
    ⟨u.out,u.visits+1⟩

theorem expand_ok (t : ℕ) (x : Bits n) (v : List Bool) :
    expand g t x v = ⟨grow g t x v,t+1⟩ := by
  induction t generalizing x v with
  | zero => rfl
  | succ t ih => rw [expand,ih]; rfl

theorem payload (t : ℕ) (x : Bits n) (v : List Bool) :
    (expand g t x v).out.2.length = t+v.length := by
  induction t generalizing x v with
  | zero => simp [expand]
  | succ t ih => simp only [expand,ih,List.length_cons]; omega

def children (x : Bits n) : Run (Bits n × Bits n) :=
  let u := expand g n x []
  ⟨(pad n u.out.2,u.out.1),u.visits+1⟩

include hn in
theorem children_ok (x : Bits n) : children g x = ⟨branch (model hn g) x,n+2⟩ := by
  rw [children,expand_ok]; rfl

def march (x : Bits n) : ℕ → Run (Bits n × Stack (Bits n))
  | 0 => ⟨(x,[]),1⟩
  | i+1 =>
    let u := march x i
    let v := children g u.out.1
    let step := if (model hn g).bit x i then (v.out.2,(i,v.out.1)::u.out.2) else (v.out.1,u.out.2)
    ⟨step,u.visits+v.visits+1⟩

theorem march_ok (x : Bits n) (i : ℕ) :
    march hn g x i = ⟨(trace (model hn g) x i,stack (model hn g) i (special x)),i*(n+3)+1⟩ := by
  rw [← special_correct]
  induction i with
  | zero => simp [march,specialWalk]
  | succ i ih =>
    rw [march,ih,children_ok hn,specialWalk]
    simp only [Run.mk.injEq,true_and]
    ring

def splitLink (x : Bits n) : Run (Bits n × Head n (Bits n)) :=
  let u := expand g (width n) x []
  ⟨(u.out.1,(heads n).read u.out.2),u.visits+1⟩

include hn in
theorem split_ok (x : Bits n) : splitLink g x = ⟨splitHead (model hn g) x,width n+2⟩ := by
  rw [splitLink,expand_ok]; rfl

def readStack : ℕ → Head n (Bits n) → Run (Stack (Bits n))
  | 0,_ => ⟨[],1⟩
  | i+1,p =>
    if p.1.val = n then
      let u := march hn g p.2 (i+1)
      ⟨u.out.2,u.visits+1⟩
    else if p.1.val = i then
      let u := splitLink g p.2
      let v := readStack i u.out.2
      ⟨(i,u.out.1)::v.out,u.visits+v.visits+1⟩
    else
      let v := readStack i p
      ⟨v.out,v.visits+1⟩

theorem stack_ok (d : ℕ) (p : Head n (Bits n)) :
    (readStack hn g d p).out = stack (model hn g) d p ∧
    (readStack hn g d p).visits ≤ d*(2*n+4)+1 := by
  induction d generalizing p with
  | zero => simp [readStack,stack]
  | succ d ih =>
    rw [readStack]
    split
    · rename_i eq
      rw [march_ok]
      have he : special p.2 = p := Prod.ext (Fin.ext eq.symm) rfl
      simp only [he,true_and]
      nlinarith
    · rename_i ne
      rw [stack,pop,ite_eq_right ne]
      split
      · rw [split_ok hn]
        simp only [(ih _).1,true_and]
        have := (ih (splitHead (model hn g) p.2).2).2
        nlinarith [narrow n]
      · simp only [(ih _).1,true_and]
        nlinarith [(ih p).2]

/-- Set a bit per turn, instead of searching the list once for each bit. -/
def mask (n : ℕ) : List ℕ → Run (Bits n)
  | [] => ⟨fun _ => false,1⟩
  | d::s =>
    let v := mask n s
    ⟨fun i => decide (i.val = d) || v.out i,v.visits+1⟩

theorem mask_ok (a : List ℕ) : mask n a = ⟨fun i => decide (i.val ∈ a),a.length+1⟩ := by
  induction a with
  | nil => simp [mask]
  | cons d s ih => simp [mask,ih]

def demand (a : List ℕ) : Run (Bits n) :=
  let x := mask n a
  let z := march hn g x.out n
  ⟨(model hn g).flip z.out.1,x.visits+z.visits+1⟩

theorem demand_ok (a : List ℕ) : demand hn g a =
    ⟨target (model hn g) a,a.length+n*(n+3)+3⟩ := by
  rw [demand,mask_ok,march_ok]
  rw [Run.mk.injEq]
  exact ⟨rfl,by dsimp; omega⟩

/-- Inspection of a single slot, including special-head expansion. -/
def inspect (d : Fin n) (p : Head n (Bits n)) : Run (Option (Bits n × Head n (Bits n))) :=
  if p.1.val = n then
    if (model hn g).bit p.2 d.val then
      let u := march hn g p.2 d.val
      let v := children g u.out.1
      ⟨some (v.out.1,p),u.visits+v.visits+1⟩
    else ⟨none,1⟩
  else if p.1.val = d.val then
    let z := splitLink g p.2
    ⟨some z.out,z.visits+1⟩
  else ⟨none,1⟩

theorem inspect_ok (d : Fin n) (p : Head n (Bits n)) :
    (inspect hn g d p).out = pop (model hn g) d.val p ∧
    (inspect hn g d p).visits ≤ (n+2)^2 := by
  unfold inspect pop
  split_ifs <;> simp only [march_ok,children_ok hn,split_ok hn,true_and] <;>
    nlinarith [narrow n,d.isLt]

def climb : ℕ → Stack (Bits n) → Cut (Bits n) → Run (Cut (Bits n))
  | 0,_,c => ⟨c,1⟩
  | d+1,[],c => let u := climb d [] (.left c); ⟨u.out,u.visits+1⟩
  | d+1,(i,y)::s,c =>
    let u := if i = d then climb d s (.right y c) else climb d ((i,y)::s) (.left c)
    ⟨u.out,u.visits+1⟩

theorem climb_ok (d : ℕ) (s : Stack (Bits n)) (c : Cut (Bits n)) :
    climb d s c = ⟨nest d s c,d+1⟩ := by
  induction d generalizing s c with
  | zero => rfl
  | succ d ih =>
    cases s <;> simp [climb,nest,ih]
    split <;> simp

def prepare : Key n (Bits n) → Run (Cut (Bits n) × ℕ)
  | .push d x b bs =>
    let z := expand g (width n-(bs.length+1)) x (b::bs)
    let u := readStack hn g d.val ((heads n).read z.out.2)
    let c := climb (d.val+1) u.out (.whole z.out.1)
    ⟨(c.out,bs.length+1),z.visits+u.visits+c.visits+1⟩
  | .merge d p t x b =>
    let a := inspect hn g d p
    let v := a.out.getD (p.2,p)
    let z := expand g t x (b::(List.ofFn v.1).drop (t+1))
    let u := readStack hn g d.val v.2
    let c := climb (d.val+1) ((d.val,pad n z.out.2)::u.out) (.whole z.out.1)
    ⟨(c.out,n-t),a.visits+z.visits+u.visits+c.visits+1⟩

theorem prepare_ok (k : Key n (Bits n)) (ok : Valid (width n) k) :
    (prepare hn g k).out = compress (model hn g) k ∧ (prepare hn g k).visits ≤ 5*(n+2)^2 := by
  cases k with
  | push d x b bs =>
    simp only [prepare,expand_ok,climb_ok,compress,scan_correct]
    constructor
    · rw [(stack_ok ..).1]; rfl
    · have h := (stack_ok hn g d.val ((heads n).read (grow g (width n-(bs.length+1)) x (b::bs)).2)).2
      nlinarith [narrow n,d.isLt,Nat.sub_le (width n) (bs.length+1)]
  | merge d p t x b =>
    change t < n at ok
    simp only [prepare,expand_ok,climb_ok,compress,scan_correct,(inspect_ok hn g d p).1]
    constructor
    · rw [(stack_ok ..).1]; rfl
    · have h := (stack_ok hn g d.val ((pop (model hn g) d.val p).getD (p.2,p)).2).2
      nlinarith [(inspect_ok hn g d p).2,d.isLt]

def peek : Cut (Bits n) → Run (View (Bits n))
  | .whole x =>
    let v := children g x
    ⟨.fork v.out.1 (.whole v.out.2) (some x),v.visits+1⟩
  | .left p => ⟨.single p,1⟩
  | .right x p => ⟨.fork x p none,1⟩

include hn in
theorem peek_ok (p : Cut (Bits n)) :
    (peek g p).out = view (model hn g) p ∧ (peek g p).visits ≤ n+3 := by
  cases p <;> simp [peek,view,children_ok hn]

def first (a : List ℕ) : ℕ → Cut (Bits n) → Run Bool
  | 0,.whole x =>
    let v := demand hn g a
    ⟨decide (x = v.out),v.visits+1⟩
  | 0,_ => ⟨false,1⟩
  | h+1,p =>
    let v := peek g p
    let z := first a h (match v.out with | .single u => u | .fork x _ _ => .whole x)
    ⟨z.out,z.visits+v.visits+1⟩

theorem first_ok (a : List ℕ) (h : ℕ) (p : Cut (Bits n)) :
    (first hn g a h p).out = blue (model hn g) h a p ∧
    (first hn g a h p).visits ≤ a.length+n*(n+3)+4+h*(n+4) := by
  induction h generalizing p with
  | zero =>
    cases p <;> simp [first,blue,demand_ok]
  | succ h ih =>
    rw [first]
    let q := match (peek g p).out with | .single u => u | .fork x _ _ => Cut.whole x
    constructor
    · simp only [(peek_ok hn g p).1]
      cases p <;> simp only [view,blue,(ih _).1]
    · have z := (ih q).2
      change (first hn g a h q).visits + (peek g p).visits + 1 ≤ _
      rw [Nat.succ_mul h]
      have := (peek_ok hn g p).2
      omega

def delay (a : List ℕ) (h : ℕ) (p : Cut (Bits n)) (rev : Bool) : Tie := fun _ =>
  let z := first hn g a h p
  (if rev then !z.out else z.out,z.visits+1)

def routeStep (a : List ℕ) (h : ℕ) (u : Tie) : View (Bits n) → View (Bits n) → State (Bits n)
  | .single p,.single q => ⟨a,p,q,u⟩
  | .single p,.fork y q _ => ⟨a,p,.whole y,delay hn g ((n-(h+1))::a) h q true⟩
  | .fork x p _,.single q => ⟨a,.whole x,q,delay hn g ((n-(h+1))::a) h p false⟩
  | .fork x p l,.fork y q r =>
    if x = y then ⟨(n-(h+1))::a,p,q,fun _ =>
      let v := parents (model hn g) l r u ()
      (v.1,v.2+1)⟩
    else ⟨a,.whole x,.whole y,fun _ => (false,1)⟩

def descend : ℕ → State (Bits n) → Run Bool
  | 0,⟨a,.whole x,.whole y,u⟩ =>
    if x = y then let z := u (); ⟨z.1,z.2+1⟩
    else
      let v := demand hn g a
      ⟨decide ([if x = v.out then 0 else 2,num x] < [if y = v.out then 0 else 2,num y]),v.visits+1⟩
  | 0,_ => ⟨false,1⟩
  | h+1,⟨a,p,q,u⟩ =>
    let x := peek g p
    let y := peek g q
    let z := descend h (routeStep hn g a h u x.out y.out)
    ⟨z.out,z.visits+x.visits+y.visits+1⟩

theorem descend_ok (h : ℕ) (a : List ℕ) (p q : Cut (Bits n)) (u v : Tie)
    (e : (u ()).1 = (v ()).1) :
    (descend hn g h ⟨a,p,q,u⟩).out = (walk (model hn g) h ⟨a,p,q,v⟩).1 := by
  induction h generalizing a p q u v with
  | zero =>
    cases p <;> cases q <;> simp only [descend,walk]
    split
    · exact e
    · rw [demand_ok]; rfl
  | succ h ih =>
    rw [descend,walk]
    simp only [(peek_ok hn g _).1]
    cases view (model hn g) p <;> cases view (model hn g) q <;> simp only [routeStep,move]
    · exact ih _ _ _ _ _ e
    · apply ih; simp [delay,(first_ok hn g _ _ _).1]
    · apply ih; simp [delay,(first_ok hn g _ _ _).1]
    · split
      · apply ih
        rename_i x r l y s t _
        cases l <;> cases t <;> simp [parents,e]
        split <;> simp [e]
      · exact ih _ _ _ _ _ rfl

def tieLimit (n h : ℕ) := 4*(n+2)^2+(n-h)

theorem next_size (a : List ℕ) (h : ℕ) (u : Tie) (p q : View (Bits n))
    (len : a.length+(h+1) ≤ n) (t : (u ()).2 ≤ tieLimit n (h+1)) :
    let z := routeStep hn g a h u p q
    z.addr.length+h ≤ n ∧ (z.tie ()).2 ≤ tieLimit n h := by
  have right (p : Cut (Bits n)) (b : Bool) :
      (delay hn g ((n-(h+1))::a) h p b ()).2 ≤ tieLimit n h := by
    have z := (first_ok hn g ((n-(h+1))::a) h p).2
    simp only [delay,tieLimit,List.length_cons] at z ⊢
    nlinarith [show h ≤ n by omega,show a.length ≤ n by omega]
  have plus : (u ()).2+1 ≤ tieLimit n h := by unfold tieLimit at *; omega
  have one : 1 ≤ tieLimit n h := by unfold tieLimit; nlinarith
  cases p <;> cases q <;> simp only [routeStep]
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,right ..⟩
  · exact ⟨by omega,right ..⟩
  · split
    · rename_i x r l y s t' _
      refine ⟨by simp; omega,?_⟩
      cases l <;> cases t' <;> simp only [parents] <;> first | exact one | exact plus | split <;> assumption
    · exact ⟨by dsimp; omega,one⟩

theorem descend_time (h : ℕ) (s : State (Bits n)) (len : s.addr.length+h ≤ n)
    (tie : (s.tie ()).2 ≤ tieLimit n h) :
    (descend hn g h s).visits ≤ 5*(n+2)^2+h*(2*n+7) := by
  induction h generalizing s with
  | zero =>
    obtain ⟨a,p,q,u⟩ := s
    simp only [tieLimit,Nat.sub_zero] at tie
    simp only [Nat.add_zero] at len
    cases p <;> cases q <;> simp only [descend] <;> try nlinarith
    split
    · nlinarith
    · rw [demand_ok]; dsimp; nlinarith
  | succ h ih =>
    obtain ⟨a,p,q,u⟩ := s
    obtain ⟨l,t⟩ := next_size hn g a h u (peek g p).out (peek g q).out len tie
    have z := ih _ l t
    rw [descend,Nat.succ_mul h]
    have := (peek_ok hn g p).2
    have := (peek_ok hn g q).2
    dsimp only
    omega

def compareValid (k l : Key n (Bits n)) : Run Bool :=
  let x := prepare hn g k
  let y := prepare hn g l
  let z := descend hn g n ⟨[],x.out.1,y.out.1,fun _ => (decide (x.out.2 < y.out.2),1)⟩
  ⟨z.out,x.visits+y.visits+z.visits+1⟩

theorem compare_ok (k l : Key n (Bits n)) (hk : Valid (width n) k) (hl : Valid (width n) l) :
    (compareValid hn g k l).out = earlier (model hn g) k l ∧
    (compareValid hn g k l).visits ≤ 18*(n+2)^2 := by
  obtain ⟨x,a⟩ := prepare_ok hn g k hk
  obtain ⟨y,b⟩ := prepare_ok hn g l hl
  simp only [compareValid,x,y]
  constructor
  · unfold earlier; apply descend_ok; rfl
  · have h := descend_time hn g n
      ⟨[],(compress (model hn g) k).1,(compress (model hn g) l).1,
        fun _ => (decide ((compress (model hn g) k).2 < (compress (model hn g) l).2),1)⟩
      (by simp) (by simp [tieLimit]; nlinarith)
    nlinarith

def comparator (v w : Raw n) : Run Bool :=
  let x := unpack v
  let y := unpack w
  let b := x.visits+y.visits+1
  match x.out,y.out with
  | none,none => ⟨decide (num v < num w),b⟩
  | none,some _ => ⟨false,b⟩
  | some _,none => ⟨true,b⟩
  | some k,some l =>
    let r := compareValid hn g k l
    let s := compareValid hn g l k
    ⟨r.out || (!s.out && decide (num v < num w)),b+r.visits+s.visits⟩

theorem comparator_time (v w : Raw n) :
    (comparator hn g v w).out = before hn g v w ∧
    (comparator hn g v w).visits ≤ 42*(n+2)^2 := by
  obtain ⟨x,a⟩ := unpack_ok v
  obtain ⟨y,b⟩ := unpack_ok w
  simp only [comparator,before,x,y]
  cases hv : decode v <;> cases hw : decode w <;> simp only [true_and] <;> try nlinarith
  obtain ⟨s,c⟩ := compare_ok hn g _ _ (sound hv).1 (sound hw).1
  obtain ⟨t,d⟩ := compare_ok hn g _ _ (sound hw).1 (sound hv).1
  rw [s,t]
  exact ⟨rfl,by nlinarith⟩

def build (d : Fin n) (p : Head n (Bits n)) (x : Bits n) : Run (Key n (Bits n)) :=
  let z := inspect hn g d p
  let key := match z.out with
    | none => Key.push d x (((heads n).pack p).headD false) ((heads n).pack p).tail
    | some v => Key.merge d p 0 x ((List.ofFn v.1).headD false)
  ⟨key,z.visits+2⟩

theorem build_ok (d : Fin n) (p : Head n (Bits n)) (x : Bits n) :
    (build hn g d p x).out = ready (model hn g) d p x ∧
    (build hn g d p x).visits ≤ (n+2)^2+2 := by
  obtain ⟨eq,h⟩ := inspect_ok hn g d p
  simp only [build,eq]
  refine ⟨?_,Nat.add_le_add_right h _⟩
  unfold ready
  cases pop (model hn g) d.val p <;> rfl

theorem stack_depth (d : ℕ) (s : Stack (Bits n)) (ok : Ordered d s) : s.length ≤ d := by
  induction s generalizing d with
  | nil => exact Nat.zero_le _
  | cons u s ih =>
    obtain ⟨i,y⟩ := u
    exact Nat.succ_le_of_lt ((ih i ok.2).trans_lt ok.1)

def atLeaf (p : Head n (Bits n)) : Run (Key n (Bits n)) :=
  let s := readStack hn g n p
  let a := marks s.out
  let z := demand hn g a
  let k := build hn g (lastLevel hn) p z.out
  ⟨k.out,s.visits+a.length+z.visits+k.visits+1⟩

theorem leaf_ok (p : Head n (Bits n)) :
    (atLeaf hn g p).out = leaf (model hn g) p ∧ (atLeaf hn g p).visits ≤ 6*(n+2)^2 := by
  obtain ⟨eq,t⟩ := stack_ok hn g n p
  simp only [atLeaf,eq,demand_ok]
  let a := marks (stack (model hn g) n p)
  have al : a.length ≤ n := by
    unfold a marks
    rw [List.length_map]
    exact stack_depth _ _ (stack_ordered ..)
  obtain ⟨u,h⟩ := build_ok hn g (lastLevel hn) p (target (model hn g) a)
  refine ⟨u,?_⟩
  unfold a at al h
  nlinarith

def close (p : Head n (Bits n)) (x : Bits n) : Fin n → Run (Key n (Bits n))
  | ⟨0,_⟩ => atLeaf hn g (special x)
  | ⟨a+1,h⟩ =>
    let u := inspect hn g ⟨a+1,h⟩ p
    let k := build hn g ⟨a,by omega⟩ (u.out.getD (p.2,p)).2 x
    ⟨k.out,u.visits+k.visits+1⟩

theorem close_ok (p : Head n (Bits n)) (x : Bits n) (d : Fin n) :
    (close hn g p x d).out = finish (model hn g) d p x ∧
    (close hn g p x d).visits ≤ 6*(n+2)^2 := by
  obtain ⟨a,h⟩ := d
  cases a with
  | zero => exact leaf_ok hn g _
  | succ a =>
    obtain ⟨eq,c⟩ := inspect_ok hn g ⟨a+1,h⟩ p
    simp only [close,eq]
    obtain ⟨u,t⟩ := build_ok hn g ⟨a,by omega⟩ (slot (model hn g) ⟨a+1,h⟩ p).2 x
    unfold slot at t
    exact ⟨u,by nlinarith⟩

def step (z : Bits n) : Key n (Bits n) → Run (Key n (Bits n))
  | .push d _ _ [] => atLeaf hn g (d.castSucc,z)
  | .push d _ _ (c::cs) => ⟨.push d z c cs,1⟩
  | .merge d p t _ _ =>
    if t+1 = n then close hn g p z d
    else
      let v := inspect hn g d p
      let y := (v.out.getD (p.2,p)).1
      ⟨.merge d p (t+1) z (((List.ofFn y).drop (t+1)).headD false),v.visits+2⟩

theorem step_ok (z : Bits n) (k : Key n (Bits n)) :
    (step hn g z k).out = improve (model hn g) k z ∧ (step hn g z k).visits ≤ 6*(n+2)^2 := by
  cases k with
  | push d x b bs =>
    cases bs with
    | nil => exact leaf_ok hn g _
    | cons => exact ⟨rfl,by simp only [step]; nlinarith⟩
  | merge d p t x b =>
    rw [step,improve]
    split
    · exact close_ok hn g p z d
    · obtain ⟨eq,h⟩ := inspect_ok hn g d p
      simp only [eq]
      exact ⟨rfl,by nlinarith⟩

def earlierKey (w : Raw n) (z : Bits n) : Run (Raw n) :=
  let u := unpack w
  match u.out with
  | none => ⟨w,u.visits+1⟩
  | some k =>
    let y := step hn g z k
    let r := pack y.out
    ⟨r.out,u.visits+y.visits+r.visits+1⟩

theorem predecessor_time (w : Raw n) (z : Bits n) :
    (earlierKey hn g w z).out = predecessor hn g w z ∧
    (earlierKey hn g w z).visits ≤ 10*(n+2)^2 := by
  obtain ⟨h,t⟩ := unpack_ok w
  simp only [earlierKey,predecessor,h]
  cases decode w with
  | none => exact ⟨rfl,by dsimp; nlinarith⟩
  | some k =>
    obtain ⟨eq,c⟩ := step_ok hn g z k
    simp only [(pack_ok _).1,(pack_ok _).2,eq,true_and]
    nlinarith

#print axioms predecessor_time
#print axioms widths
#print axioms pack_ok
#print axioms unpack_ok
#print axioms comparator_time
end LinearAvoid.Short.Work

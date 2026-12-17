module

public import BinaryKeys
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A postorder prefix is a path with a label at each right turn. The comparison
walk follows only one pair of paths. The continuation is lazy: a first omitted
leaf is inspected at most once, not once per possible crossing. -/
@[expose] public section
namespace LinearAvoid.Path

inductive Cut (X : Type) where
  | whole (x : X)
  | left (p : Cut X)
  | right (x : X) (p : Cut X)

variable {n L : ℕ} {X : Type} (m : Model n L X)

open Cut

def Fits : ℕ → Cut X → Prop
  | _, .whole _ => True
  | h+1, .left p | h+1, .right _ p => Fits h p
  | 0, _ => False

def Ordered : ℕ → Stack X → Prop
  | _, [] => True
  | d, (i,_)::s => i < d ∧ Ordered i s

theorem stack_ordered (d : ℕ) (p : Head n X) : Ordered d (stack m d p) := by
  induction d generalizing p with
  | zero => trivial
  | succ d ih =>
    rw [stack]; split
    · have h := ih p
      cases e : stack m d p with
      | nil => trivial
      | cons y ys =>
        rw [e] at h
        exact ⟨Nat.lt_succ_of_lt h.1,h.2⟩
    · exact ⟨Nat.lt_succ_self _,ih _⟩

def nest : ℕ → Stack X → Cut X → Cut X
  | 0, _, u => u
  | d+1, [], u => nest d [] (.left u)
  | d+1, (i,x)::s, u => if i = d then nest d s (.right x u)
      else nest d ((i,x)::s) (.left u)

variable [DecidableEq X]

def word : ℕ → List ℕ → Cut X → List ℕ
  | h, a, .whole x => tree m h a x
  | h+1, a, .left p => word h a p
  | h+1, a, .right x p => tree m h a x ++ word h ((n-(h+1))::a) p
  | 0, _, _ => []

theorem nest_word (d : ℕ) (s : Stack X) (hd : d ≤ n) (ord : Ordered d s)
    (u : Cut X) (ok : Fits (n-d) u) :
    Fits n (nest d s u) ∧ word m n [] (nest d s u) = past m s ++ word m (n-d) (marks s) u := by
  induction d generalizing s u with
  | zero =>
    cases s with
    | nil => simpa [nest,marks,past] using ok
    | cons p s => simp [Ordered] at ord
  | succ d ih =>
    have h : n-d = n-(d+1)+1 := by omega
    cases s with
    | nil =>
      rw [nest]
      simpa only [h,word] using ih [] (by omega) trivial (.left u) (by rw [h]; exact ok)
    | cons p s =>
      obtain ⟨i,y⟩ := p
      obtain ⟨lt,ord⟩ := ord
      rw [nest]; split
      · subst i
        simpa only [h,word,marks,List.map_cons,show n-(n-(d+1)+1) = d by omega,
          past,List.append_assoc] using ih s (by omega) ord (.right y u) (by rw [h]; exact ok)
      · simpa only [h,word] using ih ((i,y)::s) (by omega) ⟨by omega,ord⟩ (.left u)
          (by rw [h]; exact ok)

private theorem cancel (a l r : List ℕ) : a ++ l < a ++ r ↔ l < r := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem ignore_tail {x y : List ℕ} (ne : x ≠ y) (eq : x.length = y.length)
    (l r : List ℕ) : x ++ l < y ++ r ↔ x < y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at eq
    | cons b y =>
      by_cases e : a = b
      · subst b
        simp [ih (show x ≠ y from fun e => ne (congrArg (List.cons a) e)) (by simpa using eq)]
      · simp [List.cons_lt_cons_iff,e]

private theorem distinct (inj : Function.Injective m.index) (a : List ℕ) (h : ℕ)
    {x y : X} (ne : x ≠ y) (l r : List ℕ) :
    tree m h a x ++ l < tree m h a y ++ r ↔ tree m h a x < tree m h a y := by
  apply ignore_tail
  · intro eq
    have e := congrArg List.getLast? eq
    cases h <;> simp [tree] at e <;> exact ne (inj e)
  · clear ne; induction h generalizing a x y with
    | zero => simp [tree]
    | succ h ih =>
      simp only [tree,List.length_append]
      rw [ih a (x := (branch m x).1) (y := (branch m y).1),
        ih _ (x := (branch m x).2) (y := (branch m y).2)]
      rfl

/-- A fork has a left sibling, a continuation on the right and possibly
its own parent token. Without a fork the entire prefix is in the left child. -/
inductive View (X : Type) where
  | single (p : Cut X)
  | fork (x : X) (p : Cut X) (parent : Option X)

def view : Cut X → View X
  | .whole x => let b := branch m x; .fork b.1 (.whole b.2) (some x)
  | .left p => .single p
  | .right x p => .fork x p none

def post : Option X → List ℕ
  | none => []
  | some x => [0,m.index x]

def unfoldWord (h : ℕ) (a : List ℕ) : View X → List ℕ
  | .single p => word m h a p
  | .fork x p o => tree m h a x ++ word m h ((n-(h+1))::a) p ++ post m o

theorem view_word (h : ℕ) (a : List ℕ) (p : Cut X) :
    word m (h+1) a p = unfoldWord m h a (view m p) := by
  cases p <;> simp [word,unfoldWord,view,tree,post]

def marked (t : List ℕ) := ∃ j, t = [1,j]

def EndOK (t : List ℕ) : Cut X → Prop
  | .whole _ => True
  | _ => marked t

def Accept (h : ℕ) (t : List ℕ) : View X → Prop
  | .single p => Fits h p ∧ marked t
  | .fork _ p o => Fits h p ∧ (o = none → marked t) ∧ EndOK (post m o ++ t) p

omit [DecidableEq X] in
theorem view_ok {h : ℕ} {p : Cut X} {t : List ℕ} (ok : Fits (h+1) p) (endOk : EndOK t p) :
    Accept m h t (view m p) := by
  cases p with
  | whole x => simp [view,Accept,Fits,EndOK]
  | left p => exact ⟨ok,endOk⟩
  | right x p =>
    refine ⟨ok,fun _ => endOk,?_⟩
    cases p <;> simp [EndOK,post] at * <;> assumption

/-- The first token of a nonempty cut is a leaf. -/
def blue : ℕ → List ℕ → Cut X → Bool
  | 0, a, .whole x => decide (x = target m a)
  | 0, _, _ => false
  | h+1, a, .whole x => blue h a (.whole (branch m x).1)
  | h+1, a, .left p => blue h a p
  | h+1, a, .right x _ => blue h a (.whole x)

private theorem head_color (h : ℕ) (a : List ℕ) (p : Cut X) (ok : Fits h p) :
    ∃ tail, word m h a p = (if blue m h a p then 0 else 2)::tail := by
  induction h generalizing p with
  | zero =>
    cases p <;> simp [Fits] at ok
    simp [word,tree,blue]
  | succ h ih =>
    cases p with
    | whole x =>
      obtain ⟨u,hu⟩ := ih (.whole (branch m x).1) (by simp [Fits])
      rw [word] at hu
      cases e : blue m h a (.whole (branch m x).1) <;> simp [word,tree,blue,hu,e]
    | left p => exact ih p ok
    | right x p =>
      obtain ⟨u,hu⟩ := ih (.whole x) (by simp [Fits])
      rw [word] at hu
      cases e : blue m h a (.whole x) <;> simp [word,blue,hu,e]

abbrev Tie := Unit → Bool × ℕ

structure State (X : Type) where
  addr : List ℕ
  p : Cut X
  q : Cut X
  tie : Tie

def parents (l r : Option X) (tie : Tie) : Tie := fun u =>
  match l,r with
  | none,none => tie u
  | some _,none => (true,0)
  | none,some _ => (false,0)
  | some x,some y => if x = y then tie u else (decide (m.index x < m.index y),0)

/-- The last component meters calls to `g`. A descent expands at most two
roots; on a tied prefix the deferred computation follows one omitted leaf. -/
def move (h : ℕ) (a : List ℕ) (tie : Tie) : View X → View X → State X
  | .single p,.single q => ⟨a,p,q,tie⟩
  | .single p,.fork y q _ => ⟨a,p,.whole y,fun _ =>
      (!blue m h ((n-(h+1))::a) q,(n+h)*n)⟩
  | .fork x p _,.single q => ⟨a,.whole x,q,fun _ =>
      (blue m h ((n-(h+1))::a) p,(n+h)*n)⟩
  | .fork x p l,.fork y q r =>
    if x = y then ⟨(n-(h+1))::a,p,q,parents m l r tie⟩
    else ⟨a,.whole x,.whole y,fun _ => (false,0)⟩

def walk : ℕ → State X → Bool × ℕ
  | 0, ⟨a,.whole x,.whole y,tie⟩ =>
    if x = y then tie () else
      let u := target m a
      (decide ([if x = u then 0 else 2,m.index x] < [if y = u then 0 else 2,m.index y]),n*n)
  | 0, _ => (false,0)
  | h+1, ⟨a,p,q,tie⟩ =>
    let z := walk h (move m h a tie (view m p) (view m q))
    (z.1,z.2+2*n)

private theorem parent_lt (inj : Function.Injective m.index) (l r : Option X) (tie : Tie)
    {s t : List ℕ} (sl : l = none → marked s) (tr : r = none → marked t)
    (base : (tie ()).1 = true ↔ s < t) :
    ((parents m l r tie) ()).1 = true ↔ post m l ++ s < post m r ++ t := by
  cases l with
  | none =>
    cases r with
    | none => exact base
    | some _ =>
      obtain ⟨_,rfl⟩ := sl rfl
      simp [parents,post,List.cons_lt_cons_iff]
  | some x =>
    cases r with
    | none =>
      obtain ⟨_,rfl⟩ := tr rfl
      simp [parents,post,List.cons_lt_cons_iff]
    | some y =>
      by_cases h : x = y
      · subst y; simpa [parents,post,List.cons_lt_cons_iff] using base
      · simp [parents,post,h,inj.ne h,List.cons_lt_cons_iff]

private def Correct (h : ℕ) (v : State X) (b : Prop) := ∃ s t : List ℕ,
    Fits h v.p ∧ Fits h v.q ∧ EndOK s v.p ∧ EndOK t v.q ∧
    ((v.tie ()).1 = true ↔ s < t) ∧
    (word m h v.addr v.p ++ s < word m h v.addr v.q ++ t ↔ b)

private theorem move_ok (inj : Function.Injective m.index) (h : ℕ) (a : List ℕ)
    (p q : View X) (s t : List ℕ) (hp : Accept m h s p) (hq : Accept m h t q)
    (tie : Tie) (base : (tie ()).1 = true ↔ s < t) :
    Correct m h (move m h a tie p q) (unfoldWord m h a p ++ s < unfoldWord m h a q ++ t) := by
  cases p with
  | single p =>
    obtain ⟨ok,⟨j,rfl⟩⟩ := hp
    have w : EndOK [1,j] p := by cases p <;> simp [EndOK,marked]
    cases q with
    | single q =>
      obtain ⟨ok',u⟩ := hq
      exact ⟨_,_,ok,ok',w,by cases q <;> simp [move,EndOK,u],base,Iff.rfl⟩
    | fork y q r =>
      let b := (n-(h+1))::a
      refine ⟨[1,j],word m h b q ++ post m r ++ t,ok,by simp [move,Fits],w,trivial,?_,?_⟩
      · obtain ⟨tail,e⟩ := head_color m h b q hq.1
        rw [e]
        change (!blue m h b q) = true ↔ _
        cases blue m h b q <;> simp [List.cons_lt_cons_iff]
      · simp only [move,word,unfoldWord,b,List.append_assoc]
  | fork x p l =>
    cases q with
    | single q =>
      obtain ⟨ok,⟨j,rfl⟩⟩ := hq
      have w : EndOK [1,j] q := by cases q <;> simp [EndOK,marked]
      let b := (n-(h+1))::a
      refine ⟨word m h b p ++ post m l ++ s,[1,j],by simp [move,Fits],ok,trivial,w,?_,?_⟩
      · obtain ⟨tail,e⟩ := head_color m h b p hp.1
        rw [e]
        change blue m h b p = true ↔ _
        cases blue m h b p <;> simp [List.cons_lt_cons_iff]
      · simp only [move,word,unfoldWord,b,List.append_assoc]
    | fork y q r =>
      rw [move]
      split
      · subst y
        refine ⟨post m l ++ s,post m r ++ t,hp.1,hq.1,hp.2.2,hq.2.2,
          parent_lt m inj l r tie hp.2.1 hq.2.1 base,?_⟩
        simp only [unfoldWord,List.append_assoc,cancel]
      · rename_i ne
        refine ⟨[],[],by simp [Fits],by simp [Fits],trivial,trivial,by simp,?_⟩
        simp only [word,unfoldWord,List.append_nil,List.append_assoc]
        exact (distinct m inj a h ne _ _).symm

private theorem valid (inj : Function.Injective m.index) (h : ℕ) (v : State X)
    (b : Prop) (ok : Correct m h v b) : (walk m h v).1 = true ↔ b := by
  induction h generalizing v b with
  | zero =>
    obtain ⟨a,p,q,tie⟩ := v
    obtain ⟨s,t,hp,hq,sp,tq,base,H⟩ := ok
    clear sp tq
    cases p <;> cases q <;> simp only [Fits] at hp hq
    rename_i x y
    rw [← H]
    by_cases eq : x = y
    · subst y; simpa [walk,cancel] using base
    · simp only [walk,ite_eq_right eq,decide_eq_true_eq,word,distinct m inj a 0 eq]
      rfl
  | succ h ih =>
    obtain ⟨a,p,q,tie⟩ := v
    obtain ⟨s,t,hp,hq,sp,tq,base,H⟩ := ok
    simp only [view_word] at H
    exact (ih _ _ (move_ok m inj h a _ _ s t (view_ok m hp sp) (view_ok m hq tq) tie base)).trans H

private theorem cost (h : ℕ) (v : State X) (hh : h ≤ n)
    (cheap : (v.tie ()).2 ≤ 2*n*n) : (walk m h v).2 ≤ 2*n*n + h*(2*n) := by
  induction h generalizing v with
  | zero =>
    obtain ⟨a,p,q,tie⟩ := v
    cases p <;> cases q <;> simp [walk] at cheap ⊢
    split
    · exact cheap
    · rw [mul_assoc]; omega
  | succ h ih =>
    obtain ⟨a,p,q,tie⟩ := v
    have bound (p q : View X) : ((move m h a tie p q).tie ()).2 ≤ 2*n*n := by
      have small : (n+h)*n ≤ 2*n*n := Nat.mul_le_mul_right _ (by omega)
      change (tie ()).2 ≤ _ at cheap
      cases p <;> cases q <;> simp only [move]
      · exact cheap
      · exact small
      · exact small
      split
      · rename_i l _ _ r _
        cases l <;> cases r <;> simp [parents,cheap]
        split <;> simp [cheap]
      · exact Nat.zero_le _
    have z := ih _ (by omega) (bound (view m p) (view m q))
    rw [walk,Nat.succ_mul h]
    omega

theorem compare_cuts (inj : Function.Injective m.index)
    (p q : Cut X) (hp : Fits n p) (hq : Fits n q) (i j : ℕ) :
    let v : State X := ⟨[],p,q,fun _ => (decide (i < j),0)⟩
    ((walk m n v).1 = true ↔ score (word m n [] p) i < score (word m n [] q) j) ∧
      (walk m n v).2 ≤ 4*n*n := by
  intro v
  refine ⟨valid m inj _ _ _ ⟨[1,i],[1,j],hp,hq,?_,?_,?_,Iff.rfl⟩,?_⟩
  · cases p <;> simp [v,EndOK,marked]
  · cases q <;> simp [v,EndOK,marked]
  · simp [v,List.cons_lt_cons_iff]
  · exact (cost m n v le_rfl (Nat.zero_le _)).trans_eq (by ring)

/-- Build all the needed special-head siblings in one forward walk. -/
def specialWalk (x : X) : ℕ → X × Stack X
  | 0 => (x,[])
  | i+1 =>
    let y := specialWalk x i
    let p := branch m y.1
    if m.bit x i then (p.2,(i,p.1)::y.2) else (p.1,y.2)

omit [DecidableEq X] in
theorem special_correct (x : X) (i : ℕ) :
    specialWalk m x i = (trace m x i,stack m i (special x)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [specialWalk,ih,trace,stack]
    cases e : m.bit x i <;> simp [pop,special,e]

def scan : ℕ → Head n X → Stack X
  | 0, _ => []
  | i+1, p =>
    if p.1.val = n then (specialWalk m p.2 (i+1)).2
    else if p.1.val = i then
      let y := splitHead m p.2
      (i,y.1)::scan i y.2
    else scan i p

omit [DecidableEq X] in
theorem scan_correct (i : ℕ) (p : Head n X) : scan m i p = stack m i p := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    rw [scan]
    split
    · rename_i eq
      have he : special p.2 = p := Prod.ext (Fin.ext eq.symm) rfl
      rw [special_correct,he]
    · rename_i ne
      rw [stack,pop,ite_eq_right ne]
      split <;> simp [ih]

/-- Compact score; no explicit subtree or history is materialized. -/
def compress : Key n X → Cut X × ℕ
  | .push d x b bs =>
    let z := grow m.g (L-(bs.length+1)) x (b::bs)
    (nest (d.val+1) (scan m d.val (m.head.read z.2)) (.whole z.1),bs.length+1)
  | .merge d p t x b =>
    let v := slot m d p
    let z := grow m.g t x (b::(m.word.pack v.1).drop (t+1))
    (nest (d.val+1) ((d.val,m.word.read z.2)::scan m d.val v.2) (.whole z.1),n-t)

theorem compress_correct (k : Key n X) :
    Fits n (compress m k).1 ∧
    score (word m n [] (compress m k).1) (compress m k).2 = value m k := by
  have rep (d : Fin n) (s : Stack X) (o : Ordered (d.val+1) s) (x : X) (i : ℕ) :
      Fits n (nest (d.val+1) s (.whole x)) ∧
      score (word m n [] (nest (d.val+1) s (.whole x))) i =
        score (history m (d.val+1) s x) i := by
    obtain ⟨ok,eq⟩ := nest_word m _ _ d.isLt o (.whole x) (by simp [Fits])
    exact ⟨ok,by rw [eq,word]; rfl⟩
  cases k with
  | push d x b bs =>
    have ord (p : Head n X) : Ordered (d.val+1) (stack m d.val p) := by
      have h := stack_ordered m d.val p
      cases e : stack m d.val p with
      | nil => trivial
      | cons y ys => rw [e] at h; exact ⟨Nat.lt_succ_of_lt h.1,h.2⟩
    simp only [compress,scan_correct,value,pushWord]
    exact rep d _ (ord _) _ _
  | merge d p t x b =>
    simp only [compress,scan_correct,value,mergeWord]
    apply rep
    exact ⟨Nat.lt_succ_self _,stack_ordered m _ _⟩

def earlier (k u : Key n X) : Bool :=
  let p := compress m k
  let q := compress m u
  (walk m n ⟨[],p.1,q.1,fun _ => (decide (p.2 < q.2),0)⟩).1

theorem earlier_iff (inj : Function.Injective m.index) (k u : Key n X) :
    earlier m k u = true ↔ value m k < value m u := by
  obtain ⟨hp,p⟩ := compress_correct m k
  obtain ⟨hq,q⟩ := compress_correct m u
  rw [← p,← q]
  exact (compare_cuts m inj _ _ hp hq _ _).1

#print axioms earlier_iff
#print axioms compare_cuts
#print axioms nest_word
end LinearAvoid.Path

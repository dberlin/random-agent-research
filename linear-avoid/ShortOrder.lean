module

public import Queries
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Nat.Log

/-! All bitstrings, with fixed answer field and canonicality checked by re-encoding.
The comparator uses the path algorithm, never the exponentially long score. -/
@[expose] public section
namespace LinearAvoid.Short
open Path
variable {n s t : ℕ}

def digits (s x : ℕ) : Bits s := fun i => x.testBit i.val

def num (x : Bits s) := (BitVec.ofBoolListLE (List.ofFn x)).toNat

theorem digits_num (x : Bits s) : digits s (num x) = x := by
  funext i
  simp only [digits,num,BitVec.testBit_toNat,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp

theorem num_inj : Function.Injective (@num s) := Function.LeftInverse.injective digits_num

theorem num_digits {x : ℕ} (h : x < 2^s) : num (digits s x) = x := by
  let u := BitVec.ofBoolListLE (List.ofFn (digits s x))
  have eq : u = BitVec.ofNat _ x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [u,BitVec.getLsbD_ofBoolListLE,BitVec.getLsbD_ofNat,List.getD_eq_getElem?_getD]
    simp [hi,digits]
  change u.toNat = x
  rw [eq,BitVec.toNat_ofNat,List.length_ofFn,Nat.mod_eq_of_lt h]

def front (x : Bits (s+t)) : Bits s := fun i => x (Fin.castAdd t i)
def back (x : Bits (s+t)) : Bits t := fun i => x (Fin.natAdd s i)

@[simp] theorem left_part (x : Bits s) (y : Bits t) : front (Fin.append x y) = x :=
  funext (Fin.append_left x y)
@[simp] theorem right_part (x : Bits s) (y : Bits t) : back (Fin.append x y) = y :=
  funext (Fin.append_right x y)

def levels (n : ℕ) := Nat.clog 2 (n+1)
def width (n : ℕ) := levels n + n
def counter (n : ℕ) := Nat.clog 2 (width n)
def size (n : ℕ) := n+((levels n+(counter n+(width n+1)))+1)
abbrev Raw (n : ℕ) := Bits (size n)

theorem key_width (n : ℕ) : size n = 2*n + 2*Nat.clog 2 (n+1) + Nat.clog 2 (n+Nat.clog 2 (n+1)) + 2 := by
  unfold size counter width levels
  rw [Nat.add_comm n (Nat.clog _ _)]; omega

theorem level_range (n : ℕ) : n+1 ≤ 2^levels n := Nat.le_pow_clog (by decide) _
theorem count_range (n : ℕ) : width n ≤ 2^counter n := Nat.le_pow_clog (by decide) _
theorem narrow (n : ℕ) : width n ≤ 2*n := by
  have le : levels n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  unfold width; omega

def number (n : ℕ) (x : ℕ) : Fin (n+1) := if h : x < n+1 then ⟨x,h⟩ else 0

def headField (p : Head n (Bits n)) : Bits (width n) := Fin.append (digits (levels n) p.1.val) p.2
def parseHead (x : Bits (width n)) : Head n (Bits n) :=
  (number n (num (front (s := levels n) x)),back (s := levels n) x)

@[simp] theorem parse_head (p : Head n (Bits n)) : parseHead (headField p) = p := by
  simp [parseHead,headField,number,num_digits (p.1.isLt.trans_le (level_range n)),p.1.isLt]

@[simp] theorem pad_list (x : Bits n) : pad n (List.ofFn x) = x := by
  funext i; simp [pad]

def plain (n : ℕ) : Codec (Bits n) n where
  pack := List.ofFn
  read := pad n
  size _ := List.length_ofFn
  round := pad_list

def heads (n : ℕ) : Codec (Head n (Bits n)) (width n) where
  pack p := List.ofFn (headField p)
  read bs := parseHead (pad (width n) bs)
  size _ := List.length_ofFn
  round p := by rw [pad_list,parse_head]

def model (hn : 0 < n) (g : Oracle (Bits n)) : Model n (width n) (Bits n) where
  pos := hn
  wide := by unfold width; omega
  word := plain n
  head := heads n
  index := num
  bit x i := if h : i < n then x ⟨i,h⟩ else false
  address a i := decide (i.val ∈ a)
  flip x i := !(x i)
  changes x := by
    intro e; have h := congrFun e ⟨0,hn⟩
    cases u : x ⟨0,hn⟩ <;> simp [u] at h
  g := g

theorem inverse (hn : 0 < n) (g : Oracle (Bits n)) (x : Bits n) :
    (model hn g).address (route (model hn g) x n) = x := by
  funext i
  change decide (i.val ∈ route (model hn g) x n) = x i
  rw [Bool.eq_iff_iff,decide_eq_true_iff,route_mem]
  simp [model,i.isLt]

def writeKey (d : Fin n) (x : Bits n) (b : Bool) (i : ℕ) (tag : Bool) (p : Bits (width n)) : Raw n :=
  Fin.append x (Fin.cons b (Fin.append (digits (levels n) d.val)
    (Fin.append (digits (counter n) i) (Fin.cons tag p))))

def encode : Key n (Bits n) → Raw n
  | .push d x b bs => writeKey d x b bs.length false (pad (width n) bs)
  | .merge d p t x b => writeKey d x b t true (headField p)

def answer (w : Raw n) : Bits n × Bool :=
  (front (s := n) w,back (s := n) w 0)

theorem answer_encode (k : Key n (Bits n)) : answer (encode k) = output k := by
  cases k <;> simp [encode,writeKey,answer,output]

def parse (w : Raw n) : Option (Key n (Bits n)) :=
  let x := answer w
  let v := Fin.tail (back (s := n) w)
  let d := num (front (s := levels n) v)
  let u := back (s := levels n) v
  let i := num (front (s := counter n) u)
  let a := back (s := counter n) u
  if hd : d < n then
    if a 0 then some (.merge ⟨d,hd⟩ (parseHead (Fin.tail a)) i x.1 x.2)
    else some (.push ⟨d,hd⟩ x.1 x.2 ((List.ofFn (Fin.tail a)).take i))
  else none

theorem parse_encode (k : Key n (Bits n)) (hk : Valid (width n) k) : parse (encode k) = some k := by
  cases k with
  | push d x b bs =>
    change bs.length < width n at hk
    simp [parse,encode,writeKey,answer,num_digits (d.isLt.trans (level_range n)),
      num_digits (hk.trans_le (count_range n)),d.isLt,unpad bs hk.le]
  | merge d p i x b =>
    change i < n at hk
    have hi : i < 2^counter n := (hk.trans_le (Nat.le_add_left _ _)).trans_le (count_range n)
    simp [parse,encode,writeKey,answer,num_digits (d.isLt.trans (level_range n)),
      num_digits hi,d.isLt]

instance (k : Key n (Bits n)) : Decidable (Valid (width n) k) := by cases k <;> unfold Valid <;> infer_instance

def decode (w : Raw n) : Option (Key n (Bits n)) :=
  match parse w with
  | none => none
  | some k => if Valid (width n) k ∧ encode k = w then some k else none

@[simp] theorem round (k : Key n (Bits n)) (hk : Valid (width n) k) : decode (encode k) = some k := by
  simp [decode,parse_encode k hk,hk]

theorem sound {w : Raw n} {k : Key n (Bits n)} (h : decode w = some k) :
    Valid (width n) k ∧ encode k = w := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

def before (hn : 0 < n) (g : Oracle (Bits n)) (v w : Raw n) : Bool :=
  match decode v, decode w with
  | none,none => decide (num v < num w)
  | some _,none => true
  | none,some _ => false
  | some k,some u => earlier (model hn g) k u ||
      (!earlier (model hn g) u k && decide (num v < num w))

def scoreKey (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n) : Lex (List ℕ × ℕ) :=
  toLex (match decode w with
    | some k => 0 :: value (model hn g) k
    | none => [1],num w)

theorem before_iff (hn : 0 < n) (g : Oracle (Bits n)) (v w : Raw n) :
    before hn g v w = true ↔ scoreKey hn g v < scoreKey hn g w := by
  have inj : Function.Injective (model hn g).index := num_inj
  unfold before scoreKey
  cases decode v <;> cases decode w <;>
    simp [Prod.Lex.lt_iff,List.cons_lt_cons_iff,← Bool.not_eq_true,earlier_iff _ inj]
  rename_i k u
  rcases lt_trichotomy (value (model hn g) k) (value (model hn g) u) with lt|eq|gt
  · simp [lt]
  · simp [eq]
  · simp [gt.not_ge,gt.ne',gt.not_gt]

theorem strict (hn : 0 < n) (g : Oracle (Bits n)) :
    IsStrictTotalOrder (Raw n) (fun v w => before hn g v w = true) := by
  have inj : Function.Injective (scoreKey hn g) := fun _ _ e =>
    num_inj (congrArg (fun z => (ofLex z).2) e)
  exact {
    irrefl := fun x => by simp [before_iff]
    trans := fun x y z a b => (before_iff _ _ _ _).mpr
      (lt_trans ((before_iff _ _ _ _).mp a) ((before_iff _ _ _ _).mp b))
    trichotomous := fun x y a b => inj (le_antisymm
      (le_of_not_gt (fun h => b ((before_iff _ _ _ _).mpr h)))
      (le_of_not_gt (fun h => a ((before_iff _ _ _ _).mpr h)))) }

theorem comparison (hn : 0 < n) (v w : Raw n) :
    Reads (36*n*n) (fun g => before hn g v w) := by
  let m := model hn (fun x => (x,false))
  unfold before
  cases p : decode v <;> cases q : decode w <;> try exact Reads.const _
  rename_i k u
  have h := read_earlier m k u (sound p).1 (sound q).1
  have h' := read_earlier m u k (sound q).1 (sound p).1
  have cost : budget n (width n) + budget n (width n) ≤ 36*n*n := by
    unfold budget prep
    nlinarith [narrow n,Nat.mul_le_mul_left n (narrow n)]
  exact (Reads.seq (fun a g => a || (!earlier (model hn g) u k && decide (num v < num w)))
    h (fun a => h'.map (fun b => a || (!b && decide (num v < num w))))).weaken cost

def usable (v : Raw n) := (decode v).isSome = true

theorem initial (hn : 0 < n) (g : Oracle (Bits n)) :
    (∃ w : Raw n, usable w) ∧
    ∀ v w, before hn g v w = true → usable w → usable v := by
  constructor
  · let k := Key.push (⟨0,hn⟩ : Fin n) (fun _ => false : Bits n) false []
    have hv : Valid (width n) k := (model hn g).wide
    exact ⟨encode k,by simp [usable,round k hv]⟩
  intro v w
  unfold before usable
  cases decode v <;> cases decode w <;> simp

def predecessor (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n) (z : Bits n) : Raw n :=
  match decode w with
  | none => w
  | some k => encode (improve (model hn g) k z)

theorem injection (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n) (ok : usable w) :
    Set.InjOn (predecessor hn g w) {z | g z = answer w} ∧
    ∀ z, g z = answer w → usable (predecessor hn g w z) ∧
      before hn g (predecessor hn g w z) w = true := by
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨valid,rfl⟩ := sound hk
  obtain ⟨inj,h⟩ := descent (model hn g) (inverse hn g) k valid
  have e (x : Bits n) (hx : g x = answer (encode k)) :
      decode (predecessor hn g (encode k) x) = some (improve (model hn g) k x) := by
    rw [answer_encode] at hx
    simp only [predecessor,hk,round _ (h x hx).1]
  constructor
  · intro x hx y hy he
    exact inj (Option.some.inj ((e x hx).symm.trans ((congrArg decode he).trans (e y hy))))
  intro z hz
  have eq := e z hz
  rw [answer_encode] at hz
  refine ⟨by simp [usable,eq],?_⟩
  apply (before_iff _ _ _ _).mpr
  simp only [scoreKey,eq,hk,Prod.Lex.lt_iff,ofLex_toLex]
  exact Or.inl (by simpa using (h z hz).2)

open Finset

def preceding (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n) :=
  univ.filter fun v => before hn g v w = true

theorem multiplicity (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n) (ok : usable w) :
    (univ.filter fun z => g z = answer w).card ≤ (preceding hn g w).card := by
  obtain ⟨inj,early⟩ := injection hn g w ok
  apply card_le_card_of_injOn (predecessor hn g w)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(early z (mem_filter.mp hz).2).2⟩
  · exact fun x hx y hy => inj (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem least_avoids (hn : 0 < n) (g : Oracle (Bits n)) (w : Raw n)
    (least : ∀ v, before hn g v w ≠ true) : answer w ∉ Set.range g := by
  obtain ⟨v,hv⟩ := (initial hn g).1
  have ok : usable w := by
    by_contra bad
    apply least v
    unfold usable at hv bad
    unfold before
    cases ev : decode v <;> cases ew : decode w <;> simp_all
  rintro ⟨z,hz⟩
  exact least _ ((injection hn g w ok).2 z hz).2

theorem solution (hn : 0 < n) (g : Oracle (Bits n)) :
    ∃ w : Raw n, (∀ v, before hn g v w ≠ true) ∧ answer w ∉ Set.range g := by
  obtain ⟨w,hw⟩ := Finite.exists_min (scoreKey hn g)
  have least : ∀ v, before hn g v w ≠ true := fun v h =>
    (hw v).not_gt ((before_iff _ _ _ _).mp h)
  exact ⟨w,least,least_avoids hn g w least⟩

#print axioms injection
#print axioms initial
#print axioms multiplicity
#print axioms least_avoids
#print axioms solution
#print axioms key_width
#print axioms strict
#print axioms comparison
end LinearAvoid.Short

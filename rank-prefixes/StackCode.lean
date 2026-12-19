module

public import RankPrefixes
public import Work

/-! Prefix (rather than postfix) stack programs. A call parses one expression,
returning the unconsumed stream and the stack of named results. The compiler
memoizes by gate number, so a second use costs only a reference. -/
@[expose] public section
namespace RankPrefixes.Code
open LinearAvoid LinearAvoid.Short
variable {m s r q : ℕ}

abbrev Table (m : ℕ) := Bits (2^m)

/-- Wires 0,...,m-1 are inputs. Every other wire has two arbitrary earlier
predecessors and an arbitrary two-bit truth function. Fanout is unrestricted;
repeated arguments, unused gates and any output wire are permitted. -/
def HasCircuit (m s : ℕ) (T : Table m) :=
  ∃ (wire : ℕ → Table m) (out : ℕ), out < m+s ∧ wire out = T ∧
    (∀ j < m, ∀ i : Fin (2^m), wire j i = i.val.testBit j) ∧
    ∀ j, m ≤ j → j < m+s → ∃ l < j, ∃ r < j, ∃ f : Bool → Bool → Bool,
      ∀ i, wire j i = f (wire l i) (wire r i)

structure Result where
  val : Bool
  stack : List Bool
  rest : List Bool
  visits : ℕ

def gate (a b c d u v : Bool) := if u then (if v then d else c) else (if v then b else a)

theorem gate_eq (f : Bool → Bool → Bool) (u v : Bool) :
    gate (f false false) (f false true) (f true false) (f true true) u v = f u v := by
  cases u <;> cases v <;> rfl

def run (q : ℕ) : ℕ → List Bool → List Bool → Result
  | 0, _, st => ⟨false,st,[],1⟩
  | _+1, false::bs, st =>
    let j := num (pad q (bs.take q))
    ⟨st.getD j false,st,bs.drop q,1⟩
  | t+1, true::a::b::c::d::bs, st =>
    let u := run q t bs st
    let v := run q t u.rest u.stack
    let w := gate a b c d u.val v.val
    ⟨w,w::v.stack,v.rest,u.visits+v.visits+1⟩
  | _+1, _, st => ⟨false,st,[],1⟩

/-- Includes bogus instructions, out-of-range references, and early exhaustion. -/
theorem linear (q t : ℕ) (bs st : List Bool) :
    let z := run q t bs st
    z.visits + 2*z.rest.length ≤ 2*bs.length+1 ∧ z.stack.length ≤ st.length+z.visits := by
  induction t generalizing bs st with
  | zero => simp [run]
  | succ t ih =>
    match bs with
    | false::v => simp [run]; omega
    | true::a::b::c::d::v =>
      have u := ih v st
      have w := ih (run q t v st).rest (run q t v st).stack
      rw [run]
      simp only [List.length_cons] at u w ⊢; omega
    | [] | [true] | [true,_] | [true,_,_] | [true,_,_,_] => simp [run]

def values (wire : ℕ → Table m) (i : Fin (2^m)) (st : List ℕ) := st.map (fun j => wire j i)

def length (q r : ℕ) := 2*r+1+4*r+(r+1)*q

def Store (m s : ℕ) (st : List ℕ) := st.Nodup ∧
    (∀ j ∈ st, j < m+s) ∧ ∀ j < m, j ∈ st

private theorem capacity {st : List ℕ} (ok : Store m s st) : st.length ≤ m+s := by
  rw [← List.toFinset_card_of_nodup ok.1,← Finset.card_range (m+s)]
  exact Finset.card_le_card fun _ h => Finset.mem_range.mpr (ok.2.1 _ (List.mem_toFinset.mp h))

private theorem reference (j : ℕ) (st : List ℕ) (hj : j ∈ st) (small : st.length ≤ 2^q)
    (wire : ℕ → Table m) (i : Fin (2^m)) (tail : List Bool) (fuel : ℕ) :
    run q (fuel+1) (false :: List.ofFn (digits q (st.idxOf j)) ++ tail) (values wire i st) =
      ⟨wire j i,values wire i st,tail,1⟩ := by
  have bound : st.idxOf j < 2^q := (List.idxOf_lt_length_iff.mpr hj).trans_le small
  let bs := List.ofFn (digits q (st.idxOf j))
  have h : bs.length = q := List.length_ofFn
  have e : (bs ++ tail).take q = bs := by rw [← h]; exact List.take_left
  have d : (bs ++ tail).drop q = tail := by rw [← h]; exact List.drop_left
  change run q _ (false :: (bs ++ tail)) _ = _
  rw [run,e,d]
  simp [bs,pad_list,num_digits bound,values,List.getD_eq_getElem?_getD,List.getElem?_idxOf hj]

/-- Emission appends only strictly new gates. The old indices may shift,
but values are never recomputed or overwritten. -/
private theorem emit (wire : ℕ → Table m)
    (laws : ∀ j, m ≤ j → j < m+s → ∃ l < j, ∃ r < j, ∃ f : Bool → Bool → Bool,
      ∀ i, wire j i = f (wire l i) (wire r i)) (room : m+s ≤ 2^q)
    (j : ℕ) (hj : j < m+s) (st : List ℕ) (ok : Store m s st) :
    ∃ (r : ℕ) (bs : List Bool) (next : List ℕ),
      Store m s next ∧ (∀ a ∈ next, a ∈ st ∨ a ≤ j) ∧ next.length = st.length+r ∧
      bs.length = length q r ∧ ∀ (i : Fin (2^m)) (tail : List Bool) (fuel : ℕ), j < fuel →
      run q fuel (bs ++ tail) (values wire i st) = ⟨wire j i,values wire i next,tail,2*r+1⟩ := by
  induction j using Nat.strong_induction_on generalizing st with
  | ind j ih =>
    by_cases mem : j ∈ st
    · refine ⟨0,false::List.ofFn (digits q (st.idxOf j)),st,ok,fun a h => Or.inl h,rfl,
        by simp [length,Nat.add_comm],?_⟩
      intro i tail fuel lt
      cases fuel with
      | zero => omega
      | succ f => exact reference j st mem ((capacity ok).trans room) wire i tail f
    have low : m ≤ j := le_of_not_gt fun lt => mem (ok.2.2 j lt)
    obtain ⟨a,ha,b,hb,f,eq⟩ := laws j low hj
    obtain ⟨u,x,p,pp,ep,lp,lx,hx⟩ := ih a ha (by omega) st ok
    obtain ⟨v,y,t,pt,et,lt,ly,hy⟩ := ih b hb (by omega) p pp
    have fresh : j ∉ t := by
      intro h
      rcases et j h with e|e
      · exact mem ((ep j e).resolve_right ha.not_ge)
      · omega
    let code := true::f false false::f false true::f true false::f true true::(x++y)
    refine ⟨u+v+1,code,j::t,⟨List.nodup_cons.mpr ⟨fresh,pt.1⟩,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact hj
      · exact pt.2.1 _ h
    · intro i hi; exact List.mem_cons.mpr (Or.inr (pt.2.2 _ hi))
    · intro i hi
      rcases List.mem_cons.mp hi with e|h
      · exact Or.inr e.le
      rcases et _ h with e|e
      · exact (ep _ e).imp_right fun l => l.trans ha.le
      · exact Or.inr (e.trans hb.le)
    · rw [List.length_cons,lt,lp]; omega
    · simp only [code,List.length_cons,List.length_append,lx,ly,length]; ring
    intro i tail fuel hf
    cases fuel with
    | zero => omega
    | succ t' =>
      simp only [code,List.cons_append,List.append_assoc,run,hx i (y++tail) t' (by omega),
        hy i tail t' (by omega),gate_eq,← eq i]
      rw [show 2*(u+v+1)+1 = (2*u+1)+(2*v+1)+1 by omega]; rfl

def evaluate (m : ℕ) (key : Bits (2^m-1)) (i : Fin (2^m)) : Result :=
  run (m-7) (2^m) (List.ofFn key) ((List.range m).map fun j => i.val.testBit j)

def generator (m : ℕ) (key : Bits (2^m-1)) : Table m := fun i => (evaluate m key i).val

theorem evaluation_time (m : ℕ) (key : Bits (2^m-1)) (i : Fin (2^m)) :
    (evaluate m key i).visits ≤ 2*2^m+1 ∧ (evaluate m key i).stack.length ≤ m+2*2^m+1 := by
  have h := linear (m-7) (2^m) (List.ofFn key) ((List.range m).map fun j => i.val.testBit j)
  simp only [List.length_ofFn,List.length_range,List.length_map] at h
  unfold evaluate; omega

theorem coverage (hm : 256 ≤ m) (T : Table m) (small : HasCircuit m (2^m/m) T) :
    ∃ key, generator m key = T := by
  let s := 2^m/m
  obtain ⟨wire,out,ho,eq,inp,laws⟩ := small
  obtain ⟨room,budget⟩ := coding_budget m hm
  have st : Store m s (List.range m) := ⟨List.nodup_range,
    fun _ h => (List.mem_range.mp h).trans_le (Nat.le_add_right _ _),fun _ => List.mem_range.mpr⟩
  obtain ⟨r,bs,next,ok,_,ln,lb,sim⟩ := emit wire laws room out ho _ st
  have cap := capacity ok
  rw [ln,List.length_range] at cap
  have le : r ≤ 2^m/m := by omega
  have len : bs.length ≤ 2^m-1 := by
    rw [lb,length]
    exact (Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))).trans budget
  let key := pad (2^m-1) bs
  refine ⟨key,?_⟩
  have pre : List.ofFn key = bs ++ (List.ofFn key).drop bs.length := by
    conv => rhs; lhs; rw [← unpad bs len]
    exact (List.take_append_drop ..).symm
  have lt : out < 2^m := ho.trans_le (room.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  funext i
  have start : (List.range m).map (fun j => i.val.testBit j) = values wire i (List.range m) := by
    apply List.map_congr_left
    intro j h
    exact (inp j (List.mem_range.mp h) i).symm
  rw [generator,evaluate,pre,start,sim _ _ _ lt,eq]

#print axioms coverage
#print axioms evaluation_time
end RankPrefixes.Code

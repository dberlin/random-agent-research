module
public import SweepPass

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
variable {α : Type} {m : ℕ}

/-- Stable deal, one pair at a time. This is a specification of the two
    streams, not a table of destinations to be computed or stored. -/
inductive Deal : List α → List α → List α → Prop where
  | nil : Deal [] [] []
  | pair {xs ys zs} (x y : α) (more : Deal xs ys zs) :
      Deal (x::y::xs) (x::ys) (y::zs)

theorem Deal.append {xs ys zs xs' ys' zs' : List α} (d : Deal xs ys zs)
    (e : Deal xs' ys' zs') : Deal (xs ++ xs') (ys ++ ys') (zs ++ zs') := by
  induction d with
  | nil => exact e
  | pair x y _ ih => exact .pair x y ih

theorem Deal.size {xs ys zs : List α} (d : Deal xs ys zs) :
    ys.length + zs.length = xs.length := by
  induction d with
  | nil => rfl
  | pair _ _ _ ih => simp only [List.length_cons]; omega

def merge (swap : Bool) (ys zs : List α) := if swap then zs ++ ys else ys ++ zs

/-- Control bits are in the order consumed by the machine. -/
inductive Rounds : List Bool → List α → List α → Prop where
  | done (xs) : Rounds [] xs xs
  | pass {b bs xs ys zs out} (deal : Deal xs ys zs)
      (rest : Rounds bs (merge b ys zs) out) : Rounds (b::bs) xs out

private def blocks (n : ℕ) (fs : List (ℕ → α)) :=
  fs.flatMap fun f => (List.range n).map f

private def split (b : Bool) (fs : List (ℕ → α)) :=
  fs.map fun f j => f (2*j + b.toNat)

private theorem deal_range (n : ℕ) (f : ℕ → α) :
    Deal ((List.range (2*n)).map f) ((List.range n).map fun j => f (2*j))
      ((List.range n).map fun j => f (2*j+1)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [Nat.mul_succ,List.range_succ,List.range_succ,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
      List.nil_append]
    exact ih.append (.pair _ _ .nil)

private theorem deal_blocks (n : ℕ) (fs : List (ℕ → α)) :
    Deal (blocks (2*n) fs) (blocks n (split false fs)) (blocks n (split true fs)) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih => exact (deal_range n f).append ih

private theorem pairs (n : ℕ) (f : ℕ → List α) :
    (List.range (2*n)).flatMap f =
      (List.range n).flatMap fun j => f (2*j) ++ f (2*j+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,List.range_succ,List.range_succ,List.range_succ]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,ih,
      List.append_assoc]

private theorem xor_digit (j c : ℕ) (b : Bool) :
    (2*j + b.toNat) ^^^ c = 2*(j ^^^ (c/2)) + (b ^^ c.testBit 0).toNat := by
  have div (x : ℕ) (a : Bool) : (2*x + a.toNat)/2 = x := by
    cases a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have bit (x : ℕ) (a : Bool) : (2*x + a.toNat).testBit 0 = a := by
    rw [Nat.testBit_zero]; cases a <;> simp
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => rw [Nat.testBit_xor,bit,bit]
  | succ k => rw [Nat.testBit_xor,Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
      div,div,Nat.testBit_xor]

def mask (m c : ℕ) := List.ofFn fun j : Fin m => c.testBit j.val

/-- After the first deal there are twice as many blocks, each half as
    long. All blocks therefore start on the same parity until the last
    pass. The induction leaves the block selector as the minor index. -/
private theorem translate_blocks (m c : ℕ) (hc : c < 2^m) (fs : List (ℕ → α)) :
    Rounds (mask m c) (blocks (2^m) fs)
      ((List.range (2^m)).flatMap fun j => fs.map fun f => f (j ^^^ c)) := by
  induction m generalizing c fs with
  | zero =>
    have : c = 0 := by simpa using hc
    subst c
    have one : blocks 1 fs = fs.map fun f => f 0 := by
      induction fs with
      | nil => rfl
      | cons f fs ih => exact congrArg (f 0 :: ·) ih
    simp only [pow_zero,one,show List.range 1 = [0] by rfl,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Nat.xor_zero]
    exact .done _
  | succ m ih =>
    let b := c.testBit 0
    have hm : mask (m+1) c = b :: mask m (c/2) := by
      simp [mask,List.ofFn_succ,b,Nat.testBit_succ]
    have he : 2^(m+1) = 2*2^m := by rw [pow_succ,Nat.mul_comm]
    rw [hm,he,pairs]
    refine .pass (deal_blocks _ _) ?_
    have eq : merge b (blocks (2^m) (split false fs)) (blocks (2^m) (split true fs)) =
        blocks (2^m) (split b fs ++ split (!b) fs) := by
      cases b <;> simp [merge,blocks]
    rw [eq]
    have h := ih (c/2) (by rw [he] at hc; omega) (split b fs ++ split (!b) fs)
    convert h using 1
    apply congrArg (List.flatMap · (List.range (2^m)))
    funext j
    have e0 := xor_digit j c false
    have e1 := xor_digit j c true
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Bool.false_xor,Bool.true_xor] at e0 e1
    simp only [split,List.map_append,List.map_map,Function.comp_def,e0,e1,b]

/-- All masks, including the empty one, materialize the translated row.
    Only the statement of the input/output ordering indexes the source. -/
theorem xor_order (c : Fin (2^m)) (f : ℕ → α) :
    Rounds (mask m c.val) ((List.range (2^m)).map f)
      ((List.range (2^m)).map fun j => f (j ^^^ c.val)) := by
  have h := translate_blocks m c.val c.isLt [f]
  have singles (xs : List ℕ) :
      (xs.flatMap fun j => [f (j ^^^ c.val)]) = xs.map fun j => f (j ^^^ c.val) := by
    induction xs with
    | nil => rfl
    | cons j xs ih => exact congrArg (f (j ^^^ c.val) :: ·) ih
  simpa only [blocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,
    List.map_nil,singles] using h

def complement (i : Fin (2^m)) : Fin (2^m) :=
  ⟨i.val ^^^ (2^m - 1),Nat.xor_lt_two_pow i.isLt (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos)⟩

theorem join_order (i : Fin (2^m)) (a : Fin (2^m) → α) :
    Rounds (mask m (complement i).val) (List.ofFn a) (List.ofFn fun j => a (join i j)) := by
  let f (j : ℕ) := if h : j < 2^m then a ⟨j,h⟩ else a i
  have src : (List.range (2^m)).map f = List.ofFn a := by
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj' : j < 2^m := by simpa using hj
      simp [f,hj']
  have dst : ((List.range (2^m)).map fun j => f (j ^^^ (complement i).val)) =
      List.ofFn fun j => a (join i j) := by
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj' : j < 2^m := by simpa using hj
      have eq : j ^^^ (complement i).val = (join i ⟨j,hj'⟩).val := by
        simp only [complement,join,← Nat.xor_assoc,Nat.xor_comm j i.val]
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,eq]
      exact dite_eq_left (join i ⟨j,hj'⟩).isLt
  rw [← src,← dst]
  exact xor_order (complement i) f

#check xor_order
#print axioms xor_order
#check join_order
#print axioms join_order
end PartialComposition.Secret.Linear.Sweep.SequentialSweep

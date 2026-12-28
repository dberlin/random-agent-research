module
public import SequentialChoiceRoute
public import SequentialChoiceReadStack

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
open BitTime LocalRead
variable {N n : ℕ}

abbrev Shape := List (Lane × ℕ)

def span (sh : Shape) : ℕ := (sh.map Prod.snd).sum

def wire (sh : Shape) := sh.flatMap fun p => List.replicate p.2 (Wire.bit p.1) ++ [.mark p.1]

def slice (b : ℕ → Bool) (a n : ℕ) := List.ofFn fun i : Fin n => b (a+i.val)

def parse (b : ℕ → Bool) : ℕ → Shape → List Field
  | _, [] => []
  | a, (tag,n)::sh => (tag,slice b a n) :: parse b (a+n) sh

theorem slice_add (b : ℕ → Bool) (a n m : ℕ) :
    slice b a (n+m) = slice b a n ++ slice b (a+n) m := by
  apply List.ext_getElem
  · simp [slice]
  · intro i _ _
    by_cases h : i < n
    · rw [List.getElem_append_left (by simpa [slice] using h)]
      simp [slice]
    · rw [List.getElem_append_right (by simp only [slice,List.length_ofFn]; omega)]
      simp only [slice,List.getElem_ofFn,List.length_ofFn]
      congr 1
      omega

private theorem slice_field (b : ℕ → Bool) (a n : ℕ) :
    slice b a n = mask n (readField b a n) := by
  let f := fun i : Fin n => b (a+i.val)
  unfold slice mask
  apply congrArg List.ofFn
  funext i
  exact (congrFun ((word n).apply_symm_apply f) i).symm.trans (word_bit _ _)

theorem parse_spec (b : ℕ → Bool) (a : ℕ) (sh : Shape) :
    cmds (parse b a sh) = wire sh ∧ raw (parse b a sh) = slice b a (span sh) ∧
    (parse b a sh).length = sh.length := by
  induction sh generalizing a with
  | nil => simp [parse,cmds,wire,raw,slice,span]
  | cons p sh ih =>
    obtain ⟨t,n⟩ := p
    obtain ⟨cmd,src,len⟩ := ih (a+n)
    rw [parse,show span ((t,n)::sh) = n+span sh from rfl,slice_add]
    unfold cmds wire at cmd ⊢
    unfold raw at src ⊢
    simp only [List.flatMap_cons,List.length_cons,cmd,src,len,show (slice b a n).length = n from List.length_ofFn,and_self]

def shape (N u w : ℕ) : Shape :=
  List.replicate (groups N) (.low,u) ++ [(.rank,groups N-labels N),(.slot,w)]

def layerShape (N u w : ℕ) : ℕ → Shape
  | 0 => []
  | n+1 => shape N u w ++ layerShape N u w n

private theorem span_add (x y : Shape) : span (x ++ y) = span x + span y := by
  simp [span]

private theorem span_low (n u : ℕ) : span (List.replicate n (.low,u)) = u*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Nat.mul_succ,Nat.add_comm]
    exact congrArg (u+·) ih

private theorem span_one (N t : ℕ) (l : List ℕ) :
    span (shape N (2*t+23) (weightBits (bits N) l)) = radixBits N t l := by
  rw [shape,span_add,span_low]
  simp [span,radixBits]
  omega

theorem layer_span (N t : ℕ) (l : List ℕ) :
    span (layerShape N (2*t+23) (weightBits (bits N) l) (groups N^l.length)) = block N t l := by
  have size (n : ℕ) : span (layerShape N (2*t+23) (weightBits (bits N) l) n) = radixBits N t l*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [layerShape,span_add,span_one,ih,Nat.mul_succ,Nat.add_comm]
  exact size _

theorem layer_fields (N u w n : ℕ) : (layerShape N u w n).length = n*(groups N+2) := by
  induction n with
  | zero => simp [layerShape]
  | succ n ih =>
    rw [layerShape,List.length_append,ih,Nat.succ_mul,Nat.add_comm (n*(groups N+2))]
    simp [shape]

private theorem parse_add (b : ℕ → Bool) (a : ℕ) (sh rest : Shape) (f : Fields) :
    distribute (parse b a (sh ++ rest)) f =
      distribute (parse b a sh) (distribute (parse b (a+span sh) rest) f) := by
  induction sh generalizing a with
  | nil => rfl
  | cons p sh ih =>
    obtain ⟨t,n⟩ := p
    rw [List.cons_append,parse,parse,show span ((t,n)::sh) = n+span sh from rfl,← Nat.add_assoc]
    exact congrArg (place (t,slice b a n)) (ih (a+n))

private theorem parse_low (b : ℕ → Bool) (a u n : ℕ) (f : Fields) :
    distribute (parse b a (List.replicate n (.low,u))) f =
      ⟨f.ranks,f.slots,row u (List.ofFn fun i : Fin n => readField b (a+u*i.val) u) ++ f.lows⟩ := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,parse,List.ofFn_succ]
    have addr (i : Fin n) : a+u*i.succ.val = a+u+u*i.val := by
      rw [Fin.val_succ,Nat.mul_succ]; omega
    simp only [addr,Fin.val_zero,Nat.mul_zero,Nat.add_zero,slice_field]
    have cons (p : Field) (ps : List Field) : distribute (p::ps) f = place p (distribute ps f) := rfl
    rw [cons,ih]
    simp only [place,row,List.flatMap_cons,List.append_assoc]

private theorem parse_one (b : ℕ → Bool) (a N u w : ℕ) (f : Fields) :
    let r := Addresses.addresses N u a
    distribute (parse b a (shape N u w)) f =
      (parentFields N u w (readField b r.rank (groups N-labels N)) (readField b r.slot w)
        (fun j => readField b r.low[j.val] u)).add f := by
  rw [shape,parse_add,span_low,parse_low]
  simp only [parse,distribute,List.foldr_cons,List.foldr_nil,place,slice_field,parentFields,
    Fields.add,Addresses.addresses,Vector.getElem_ofFn]

theorem parse_layer (b : ℕ → Bool) (a N t : ℕ) (l : List ℕ) (n : ℕ) (f : Fields) :
    let u := 2*t+23
    let w := weightBits (bits N) l
    let r := fun i : Fin n => Addresses.addresses N u (a+radixBits N t l*i.val)
    distribute (parse b a (layerShape N u w n)) f = replies b u w r f := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [layerShape,parse_add,span_one,ih,parse_one]
    have addr (i : Fin n) : a+radixBits N t l*i.succ.val = a+radixBits N t l+radixBits N t l*i.val := by
      rw [Fin.val_succ,Nat.mul_succ]; omega
    simp only [replies,List.ofFn_succ,addr,Fin.val_zero,Nat.mul_zero,Nat.add_zero,List.foldr_cons]

#check slice_add
#print axioms slice_add
#check parse_spec
#print axioms parse_spec
#check layer_span
#print axioms layer_span
#check layer_fields
#print axioms layer_fields
#check parse_layer
#print axioms parse_layer
end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
